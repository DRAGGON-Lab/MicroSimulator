#!/usr/bin/env python3
"""Runs a command on an NVIDIA GPU, against the source of this worktree, as a C3 job.

    scripts/gpu.py nvidia-smi
    scripts/gpu.py --keep build/report scripts/run_cuda_conformance.sh build/report
    scripts/gpu.py --hardware h100-80gb --time 2:00:00 bash -c 'cmake --preset cuda-debug && ...'

The job sees the worktree as it is, uncommitted changes included. Its output and exit status are
those of the command, and what it keeps arrives under build/gpu/<job>/artifacts/. The options come
before the command. docs/development/gpu-jobs.md describes accounts, cost, and the job itself.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import uuid
from pathlib import Path, PurePosixPath
from types import FrameType
from typing import Any

LAUNCHER = Path(__file__).resolve().parent / "gpu_job.sh"
PROJECT = "microsimulator"
IMAGE = "nvidia/cuda:12.8.1-devel-ubuntu24.04"
HARDWARE = "l40s-d-16x96"
# Installs in the job what the image lacks, without the privileges that apt needs.
MICROMAMBA = (
    "https://github.com/mamba-org/micromamba-releases/releases/download/2.10.0-1/"
    "micromamba-linux-64.tar.bz2"
)
MICROMAMBA_SHA256 = "ac4e93e4e20c41525042e7c789efc6a3a615a954dfed52afebe83ddafe4199ad"
CACHE = Path.home() / ".cache" / "microsimulator"
ENDED = {"SUCCEEDED", "FAILED", "CANCELED", "TIMED_OUT"}
STOPS = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)


def fail(message: str) -> None:
    sys.exit(f"scripts/gpu.py: {message}")


def git(root: Path, *arguments: str, env: dict[str, str] | None = None) -> str:
    command = ["git", "-C", str(root), *arguments]
    return subprocess.run(
        command, check=True, stdout=subprocess.PIPE, text=True, env=env
    ).stdout.strip()


def snapshot(root: Path) -> str:
    """A commit that holds the worktree as it is, ignored files aside.

    A clean worktree is its own HEAD. Otherwise the commit is a child of HEAD that no branch
    names, built through a copy of the index so that what is staged stays as it was.
    """
    head = git(root, "rev-parse", "HEAD")
    if not git(root, "status", "--porcelain"):
        return head
    with tempfile.TemporaryDirectory() as directory:
        index = Path(directory) / "index"
        shutil.copy(root / git(root, "rev-parse", "--git-path", "index"), index)
        env = {**os.environ, "GIT_INDEX_FILE": str(index)}
        git(root, "add", "--all", env=env)
        tree = git(root, "write-tree", env=env)
    return git(root, "commit-tree", tree, "-p", head, "-m", f"Uncommitted changes to {head}")


def bundle(root: Path, commit: str, target: Path) -> None:
    """Writes the commit and its history to a file that git can clone."""
    # A bundle holds references, so the commit has one while the bundle is written.
    reference = f"refs/gpu/{uuid.uuid4().hex}"
    git(root, "update-ref", reference, commit)
    try:
        git(root, "bundle", "create", "--quiet", str(target), reference)
    finally:
        git(root, "update-ref", "-d", reference)


def micromamba() -> Path:
    """The archive of the installer, downloaded the first time."""
    archive = CACHE / f"micromamba-{MICROMAMBA_SHA256[:12]}.tar.bz2"
    if not archive.exists():
        CACHE.mkdir(parents=True, exist_ok=True)
        download = CACHE / uuid.uuid4().hex
        command = ["curl", "--fail", "--silent", "--show-error", "--location", MICROMAMBA]
        subprocess.run([*command, "--output", str(download)], check=True)
        if hashlib.sha256(download.read_bytes()).hexdigest() != MICROMAMBA_SHA256:
            download.unlink()
            fail(f"{MICROMAMBA} is not the file expected")
        download.rename(archive)
    return archive


def kept_path(text: str) -> str:
    path = PurePosixPath(text)
    if path.is_absolute() or ".." in path.parts or not path.parts:
        raise argparse.ArgumentTypeError(f"{text} is not a path inside the worktree")
    return str(path)


def write_job(directory: Path, root: Path, options: argparse.Namespace) -> str:
    """Writes the folder that C3 uploads, and returns the commit it carries."""
    commit = snapshot(root)
    bundle(root, commit, directory / "source.bundle")
    shutil.copy(micromamba(), directory / "micromamba.tar.bz2")
    shutil.copy(LAUNCHER, directory / "run.sh")
    (directory / "commit").write_text(f"{commit}\n")
    (directory / "command.sh").write_text(f"{shlex.join(options.command)}\n")
    (directory / "keep").write_text("".join(f"{path}\n" for path in options.keep))
    # C3 reads YAML, which every JSON document is.
    job = {
        "project": PROJECT,
        "script": "run.sh",
        "job_name": options.name or Path(options.command[0]).name,
        "hardware": options.hardware,
        "time": options.time,
        "docker": {"image": IMAGE, "requires_accelerator": "cuda"},
    }
    (directory / ".c3").write_text(json.dumps(job, indent=2) + "\n")
    return commit


def c3(*arguments: str, cwd: Path | None = None) -> Any:
    """Runs a C3 command that answers in JSON."""
    result = subprocess.run(
        ["c3", *arguments],
        cwd=cwd,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        # Out of reach of a terminal's Ctrl-C, which this program answers for both.
        start_new_session=True,
    )
    if result.returncode:
        fail(f"c3 {' '.join(arguments[:2])}: {(result.stderr or result.stdout).strip()}")
    return json.loads(result.stdout)


def delete_workspace(name: str) -> None:
    """Deletes the files of an ended job, its checkout of the source among them."""
    after: list[str] = []
    while resources := c3("data", "resource", "ls", PROJECT, *after)["resources"]:
        for resource in resources:
            if resource["name"] == name:
                revision = str(resource["revision"])
                c3("data", "resource", "delete", resource["id"], revision, "--yes")
                return
        after = [resources[-1]["id"]]


def delete_upload(manifest: str) -> None:
    """Deletes C3's record of the upload that a job was started from."""
    version = f"/datasets/{PROJECT}/workspace/@{manifest[:12]}"
    command = ["c3", "data", "rm", "--force", version]
    subprocess.run(command, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)


def ending(job: str) -> dict[str, Any]:
    """Waits for a job to end, and returns how it did."""
    state: dict[str, Any] = c3("job", "show", job, "--json")
    while state["status"] not in ENDED:
        time.sleep(3)
        state = c3("job", "show", job, "--json")
    return state


def collect(job: str, results: Path) -> None:
    """Copies what the job kept, and exactly what its command printed, to `results`."""
    results.mkdir(parents=True, exist_ok=True)
    c3("job", "pull", job, "--json", cwd=results.parent)
    with (results / "output.log").open("w") as log:
        subprocess.run(["c3", "job", "logs", job], stdin=subprocess.DEVNULL, stdout=log)


def run(options: argparse.Namespace) -> int:
    root = Path(git(Path.cwd(), "rev-parse", "--show-toplevel"))
    # A name of its own for each job lets jobs of one worktree run side by side.
    workspace = f"job-{uuid.uuid4().hex}"

    # Whatever ends this program ends the job, which is billed while it runs. C3
    # may already have a job whose id is still on its way, so an interrupt waits
    # for the id.
    job = ""
    interrupted = False

    def interrupt(_signal: int, _frame: FrameType | None) -> None:
        nonlocal interrupted
        interrupted = True
        if job:
            raise KeyboardInterrupt
        print("stopping the job once C3 has it", file=sys.stderr, flush=True)

    with tempfile.TemporaryDirectory() as directory:
        commit = write_job(Path(directory), root, options)
        print(f"sending {commit[:12]}", file=sys.stderr, flush=True)
        for number in STOPS:
            signal.signal(number, interrupt)
        started = c3("job", "start", "--json", "--workspace", workspace, cwd=Path(directory))
    try:
        job = started["id"]
        if interrupted:
            raise KeyboardInterrupt
        print(
            f"{job} on {options.hardware}\n{started['dashboard_url']}", file=sys.stderr, flush=True
        )
        if options.detach:
            print(f"c3 job logs {job} -f\nc3 job pull {job}\nc3 job stop {job}", file=sys.stderr)
            print(job)
            return 0
        subprocess.run(["c3", "job", "logs", job, "-f"], stdin=subprocess.DEVNULL)
        state = ending(job)
    except KeyboardInterrupt:
        for number in STOPS:
            signal.signal(number, signal.SIG_IGN)
        print(f"stopping {job}", file=sys.stderr, flush=True)
        subprocess.run(["c3", "job", "stop", job], stdin=subprocess.DEVNULL)
        state = ending(job)
        delete_workspace(workspace)
        delete_upload(state["workspace_manifest"])
        return 130
    results = root / "build" / "gpu" / job
    collect(job, results)
    delete_workspace(workspace)
    delete_upload(state["workspace_manifest"])
    print(f"{state['status'].lower()}; results in {results}", file=sys.stderr)
    if state["status"] == "SUCCEEDED":
        return 0
    if state.get("exit_code"):
        return int(state["exit_code"])
    print((state.get("failure") or {}).get("message", ""), file=sys.stderr)
    return 1


def parse(arguments: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--hardware", default=HARDWARE, help=f"from `c3 list --all` ({HARDWARE})")
    parser.add_argument("--time", default="1:00:00", help="longest the job may run (1:00:00)")
    parser.add_argument("--name", help="what C3 calls the job (the command)")
    parser.add_argument(
        "--keep",
        action="append",
        default=[],
        type=kept_path,
        metavar="PATH",
        help="a file or directory of the worktree to bring back; may be repeated",
    )
    parser.add_argument("--detach", action="store_true", help="print the job's id and return")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    options = parser.parse_args(arguments)
    if options.command[:1] == ["--"]:
        del options.command[0]
    if not options.command:
        parser.error("no command, as in `scripts/gpu.py nvidia-smi`")
    return options


def main() -> None:
    if shutil.which("c3") is None:
        fail("the c3 command is not installed; see docs/development/gpu-jobs.md")
    try:
        sys.exit(run(parse()))
    except subprocess.CalledProcessError as error:
        fail(f"{shlex.join(error.cmd[:4])} failed with status {error.returncode}")
    except KeyboardInterrupt:
        sys.exit(130)


if __name__ == "__main__":
    main()
