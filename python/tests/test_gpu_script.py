"""What `scripts/gpu.py` sends with the job it submits."""

from __future__ import annotations

import importlib.util
import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

import pytest

SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "gpu.py"


def _load() -> Any:
    spec = importlib.util.spec_from_file_location("gpu_script", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


gpu = _load()


def _git(root: Path, *arguments: str) -> str:
    return subprocess.run(
        ["git", "-C", str(root), *arguments], check=True, capture_output=True, text=True
    ).stdout.strip()


@pytest.fixture
def repository(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    for role in ("AUTHOR", "COMMITTER"):
        monkeypatch.setenv(f"GIT_{role}_NAME", "Test")
        monkeypatch.setenv(f"GIT_{role}_EMAIL", "test@example.com")
    _git(tmp_path, "init", "--quiet")
    (tmp_path / ".gitignore").write_text("build/\n")
    (tmp_path / "kept").write_text("committed\n")
    (tmp_path / "removed").write_text("committed\n")
    _git(tmp_path, "add", "--all")
    _git(tmp_path, "commit", "--quiet", "--no-verify", "--message", "First")
    return tmp_path


def test_a_clean_worktree_is_sent_as_its_own_commit(repository: Path) -> None:
    assert gpu.snapshot(repository) == _git(repository, "rev-parse", "HEAD")


def test_uncommitted_work_is_sent_and_left_as_it_was(repository: Path) -> None:
    head = _git(repository, "rev-parse", "HEAD")
    (repository / "kept").write_text("staged\n")
    _git(repository, "add", "kept")
    (repository / "kept").write_text("edited\n")
    (repository / "removed").unlink()
    (repository / "untracked").write_text("new\n")
    (repository / "build").mkdir()
    (repository / "build" / "output").write_text("ignored\n")
    before = _git(repository, "status", "--porcelain")

    commit = gpu.snapshot(repository)

    files = _git(repository, "ls-tree", "-r", "--name-only", commit).splitlines()
    assert files == [".gitignore", "kept", "untracked"]
    assert _git(repository, "show", f"{commit}:kept") == "edited"
    assert _git(repository, "rev-parse", f"{commit}^") == head
    assert _git(repository, "rev-parse", "HEAD") == head
    assert _git(repository, "status", "--porcelain") == before
    assert _git(repository, "show", ":kept") == "staged"


def test_a_job_carries_its_source_and_its_command(
    repository: Path, tmp_path_factory: pytest.TempPathFactory, monkeypatch: pytest.MonkeyPatch
) -> None:
    folder, checkout = tmp_path_factory.mktemp("job"), tmp_path_factory.mktemp("checkout")
    archive = folder / "archive"
    archive.write_bytes(b"")
    monkeypatch.setattr(gpu, "micromamba", lambda: archive)
    (repository / "kept").write_text("edited\n")
    options = gpu.parse(["--time", "10:00", "--keep", "build/a", "echo", "two words", "$HOME"])

    commit = gpu.write_job(folder, repository, options)

    _git(checkout, "init", "--quiet")
    _git(checkout, "fetch", "--quiet", str(folder / "source.bundle"), "refs/gpu/*:refs/gpu/*")
    assert _git(checkout, "show", f"{commit}:kept") == "edited"
    assert _git(repository, "for-each-ref", "refs/gpu") == ""
    assert (folder / "commit").read_text().strip() == commit
    assert (folder / "keep").read_text() == "build/a\n"
    printed = subprocess.run(
        ["bash", str(folder / "command.sh")], check=True, capture_output=True, text=True
    ).stdout
    assert printed == "two words $HOME\n"
    job = json.loads((folder / ".c3").read_text())
    assert (job["script"], job["time"], job["hardware"]) == ("run.sh", "10:00", gpu.HARDWARE)


@pytest.mark.parametrize("path", ["/etc", "../other", "."])
def test_only_paths_of_the_worktree_are_kept(path: str) -> None:
    with pytest.raises(SystemExit):
        gpu.parse(["--keep", path, "true"])


# Stands in for C3: notes each command, and takes a moment to submit a job.
C3 = """#!{python}
import json, pathlib, sys, time
here = pathlib.Path(__file__).parent
arguments = sys.argv[1:]
with (here / "calls").open("a") as calls:
    calls.write(" ".join(arguments) + "\\n")
if arguments[:2] == ["job", "start"]:
    (here / "workspace").write_text(arguments[arguments.index("--workspace") + 1])
    time.sleep(1)
    print(json.dumps({{"id": "job_1", "dashboard_url": "https://example.com"}}))
elif arguments[:2] == ["job", "show"]:
    stopped = "job stop job_1" in (here / "calls").read_text()
    status = "CANCELED" if stopped else "SUCCEEDED"
    print(json.dumps({{"status": status, "workspace_manifest": "0123456789abcdef"}}))
elif arguments[:3] == ["data", "resource", "ls"]:
    name = (here / "workspace").read_text()
    print(json.dumps({{"resources": [{{"id": "rs_1", "name": name, "revision": 2}}]}}))
else:
    print("{{}}")
"""


def _start(repository: Path, home: Path) -> subprocess.Popen[str]:
    (home / "c3").write_text(C3.format(python=sys.executable))
    (home / "c3").chmod(0o755)
    cache = home / ".cache" / "microsimulator"
    cache.mkdir(parents=True)
    (cache / f"micromamba-{gpu.MICROMAMBA_SHA256[:12]}.tar.bz2").write_bytes(b"")
    path = f"{home}{os.pathsep}{os.environ['PATH']}"
    return subprocess.Popen(
        [sys.executable, str(SCRIPT), "true"],
        cwd=repository,
        env={**os.environ, "HOME": str(home), "PATH": path},
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
    )


CLEANUP = [
    "data resource delete rs_1 2 --yes",
    "data rm --force /datasets/microsimulator/workspace/@0123456789ab",
]


def test_a_job_that_ends_leaves_nothing_behind(
    repository: Path, tmp_path_factory: pytest.TempPathFactory
) -> None:
    home = tmp_path_factory.mktemp("home")
    process = _start(repository, home)
    _, errors = process.communicate(timeout=60)
    calls = (home / "calls").read_text().splitlines()
    assert process.returncode == 0, errors
    assert set(CLEANUP) <= set(calls)
    assert "job stop job_1" not in calls


@pytest.mark.parametrize("number", [signal.SIGINT, signal.SIGTERM])
def test_an_interrupt_while_submitting_stops_the_job(
    repository: Path, tmp_path_factory: pytest.TempPathFactory, number: signal.Signals
) -> None:
    home = tmp_path_factory.mktemp("home")
    process = _start(repository, home)
    deadline = time.monotonic() + 30
    while not (home / "workspace").exists() and time.monotonic() < deadline:
        time.sleep(0.02)
    # A terminal signals every process of the group, the running c3 included.
    os.killpg(process.pid, number)
    _, errors = process.communicate(timeout=60)
    calls = (home / "calls").read_text().splitlines()
    assert process.returncode == 130, errors
    assert "job stop job_1" in calls
    assert set(CLEANUP) <= set(calls)
