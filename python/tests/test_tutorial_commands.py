"""Execute the published CLI examples through real shells, without rewriting them."""

from __future__ import annotations

import hashlib
import json
import math
import os
import platform
import re
import shlex
import shutil
import signal
import subprocess
import sys
from collections.abc import Iterator
from contextlib import suppress
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, cast

import pytest
from microsimulator import load_checkpoint_bundle
from microsimulator.cli import _parser  # pyright: ignore[reportPrivateUsage]

ROOT = Path(__file__).resolve().parents[2]
GUIDE = ROOT / "docs/tutorials/commands.md"
BLOCKS = dict(
    re.findall(
        r"<!-- tutorial-command: ([\w-]+) -->\s*```\w+\n(.*?)\n```",
        GUIDE.read_text(encoding="utf-8"),
        re.DOTALL,
    )
)
SHELLS = ("pwsh",) if sys.platform == "win32" else ("sh", "bash", "zsh", "pwsh")


def _same_time(actual: float, expected: float) -> bool:
    # dt is stored in native float32; retain pytest.approx's intended tolerance.
    return math.isclose(actual, expected, rel_tol=1e-6, abs_tol=1e-8)


def _kill_tree(pid: int) -> None:
    # Only called for a subprocess created by this test. Killing just its shell
    # leaves uv holding the inherited stdout pipe.
    if sys.platform == "win32":
        subprocess.run(
            ["taskkill", "/PID", str(pid), "/T", "/F"],
            capture_output=True,
            check=False,
            timeout=10,
        )
    else:
        with suppress(ProcessLookupError):
            os.killpg(pid, signal.SIGKILL)


def _run_script(
    arguments: list[str],
    environment: dict[str, str],
    cwd: Path,
) -> subprocess.CompletedProcess[str]:
    with subprocess.Popen(
        arguments,
        cwd=cwd,
        env=environment,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=sys.platform != "win32",
    ) as process:
        try:
            stdout, stderr = process.communicate(timeout=120)
        except subprocess.TimeoutExpired as error:
            _kill_tree(process.pid)
            stdout, stderr = process.communicate(timeout=10)
            raise AssertionError(f"command timed out: {stdout} {stderr}") from error
        return subprocess.CompletedProcess(arguments, process.returncode, stdout, stderr)


@dataclass
class CommandShell:
    name: str
    executable: str
    cwd: Path
    records: list[dict[str, Any]] = field(default_factory=lambda: list[dict[str, Any]]())

    def prepare(self, command: str) -> tuple[list[str], dict[str, str]]:
        environment = dict(os.environ)
        environment.pop("VIRTUAL_ENV", None)
        environment["UV_PROJECT_ENVIRONMENT"] = sys.prefix
        environment["PYTHONUNBUFFERED"] = "1"
        environment["UV_OFFLINE"] = "1"
        if self.name == "pwsh":
            script = self.cwd / "command.ps1"
            script.write_text(
                "$ErrorActionPreference = 'Stop'\n"
                "$global:LASTEXITCODE = 0\n"
                + BLOCKS["powershell-mode"]
                + "\n"
                + command
                + "\nexit $LASTEXITCODE\n",
                encoding="utf-8",
            )
            arguments = [self.executable, "-NoLogo", "-NoProfile", "-File", str(script)]
        else:
            script = self.cwd / "command.sh"
            script.write_text("set -e\n" + command + "\n", encoding="utf-8")
            arguments = [self.executable, str(script)]
        return arguments, environment

    def run(self, identifier: str, *, success: bool = True) -> subprocess.CompletedProcess[str]:
        command = BLOCKS[identifier]
        arguments, environment = self.prepare(command)
        print(f"Executing {self.name}: {identifier}", flush=True)
        result = _run_script(arguments, environment, self.cwd)
        self.records.append(
            {
                "id": identifier,
                "command": command,
                "exit_code": result.returncode,
                "stdout": result.stdout,
                "stderr": result.stderr,
            }
        )
        assert (result.returncode == 0) is success, result.stdout + result.stderr
        return result


@pytest.fixture(params=SHELLS)
def shell(request: pytest.FixtureRequest, tmp_path: Path) -> Iterator[CommandShell]:
    name = cast(str, request.param)
    executable = shutil.which(name)
    if executable is None:
        pytest.skip(f"{name} is not installed; no {name} coverage claimed")
    cwd = tmp_path / "repository with spaces"
    cwd.mkdir()
    shutil.copytree(ROOT / "examples", cwd / "examples")
    (cwd / "pyproject.toml").write_text(
        '[project]\nname="tutorial-command-test"\nversion="0.0.0"\n'
        'requires-python=">=3.12,<3.13"\n',
        encoding="utf-8",
    )
    instance = CommandShell(name, executable, cwd)
    version_args = (
        ["-NoLogo", "-NoProfile", "-Command", "$PSVersionTable.PSVersion.ToString()"]
        if name == "pwsh"
        else ["--version"]
        if name != "sh"
        else ["-c", "echo POSIX-sh"]
    )
    version = subprocess.run(
        [executable, *version_args], capture_output=True, text=True, timeout=60, check=True
    ).stdout.strip()
    if name == "pwsh":
        assert tuple(int(part) for part in version.split(".")[:2]) >= (7, 3)
    try:
        yield instance
    finally:
        if destination := os.environ.get("MICROSIMULATOR_COMMAND_REPORT"):
            directory = Path(destination)
            directory.mkdir(parents=True, exist_ok=True)
            node = cast(Any, request).node  # pytest's request.node is untyped.
            (directory / f"{node.name}.json").write_text(
                json.dumps(
                    {
                        "platform": platform.platform(),
                        "python": sys.version,
                        "shell": name,
                        "shell_version": version,
                        "cwd_contains_spaces": True,
                        "commands": instance.records,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )


def _document(path: Path) -> dict[str, Any]:
    # Authenticate checkpoints as well as inspecting their human-readable fields.
    load_checkpoint_bundle(path)
    return cast(dict[str, Any], json.loads(path.read_text(encoding="utf-8")))


def test_documented_headless_commands(shell: CommandShell) -> None:
    shell.run("devices")
    devices = cast(list[dict[str, Any]], json.loads(shell.run("devices-json").stdout))
    assert {record["backend"] for record in devices} == {"cpu", "metal", "cuda"}
    for record in devices:
        backend = record["backend"]
        result = shell.run(f"trap-{backend}", success=record["available"])
        output = shell.cwd / f"results/tutorial runs/trap-{backend}.json"
        if not record["available"]:
            assert f"backend {backend} device 0 is unavailable" in result.stderr
            assert not output.exists()
            continue
        document = _document(output)
        assert document["source_backend"]["kind"] == backend
        assert document["provenance"]["model"]["seed"] == 42
        assert document["provenance"]["model"]["parameters"] == {}
        assert document["provenance"]["run"]["completed_steps"] == 100
        assert _same_time(document["simulation"]["time"], 2.0)
        assert len(list(output.parent.glob(f"trap-{backend}.step-*.json"))) == 5
    shell.run("resume-trap")
    assert _same_time(
        _document(shell.cwd / "results/tutorial runs/trap-cpu-resumed.json")["simulation"]["time"],
        4.0,
    )

    suffix = "powershell" if shell.name == "pwsh" else "posix"
    shell.run(f"copy-{suffix}")
    shell.run(f"basics-{suffix}")
    shell.run("resume-basics")
    initial = _document(shell.cwd / "results/tutorial runs/basics.json")
    resumed = _document(shell.cwd / "results/tutorial runs/basics-resumed.json")
    provenance = initial["provenance"]["model"]
    assert provenance["seed"] == 42
    assert provenance["parameters"] == {"scenario": "basics"}
    assert (
        provenance["sha256"]
        == hashlib.sha256(
            (shell.cwd / "results/tutorial models/biophysics.py").read_bytes()
        ).hexdigest()
    )
    assert _same_time(initial["simulation"]["time"], 0.2)
    assert _same_time(resumed["simulation"]["time"], 0.4)
    # The resumed run records the checkpoint it continued, which holds the model.
    assert (
        resumed["provenance"]["resume"]["sha256"]
        == hashlib.sha256(
            (shell.cwd / "results/tutorial runs/basics.json").read_bytes()
        ).hexdigest()
    )
    assert resumed["controller"]["definition"] == initial["controller"]["definition"]
    assert (initial["controller"]["completed_steps"], resumed["controller"]["completed_steps"]) == (
        10,
        20,
    )

    # Independently establish the claimed continuation semantics, using the same
    # installed CLI for a 20-step uninterrupted run.
    subprocess.run(
        [
            sys.executable,
            "-m",
            "microsimulator",
            "run",
            "--model",
            str(shell.cwd / "results/tutorial models/biophysics.py"),
            "--parameter",
            'scenario="basics"',
            "--seed",
            "42",
            "--steps",
            "20",
            "--dt",
            "0.02",
            "--output",
            str(shell.cwd / "uninterrupted.json"),
        ],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    uninterrupted = _document(shell.cwd / "uninterrupted.json")
    assert resumed["simulation"] == uninterrupted["simulation"]
    assert resumed["controller"] == uninterrupted["controller"]

    # The documented guard rejects a parameter or a model file beside a
    # checkpoint, and neither failed resume creates an output.
    for extra, message in (
        (" --parameter 'scenario=1'", "--parameter is only valid with --model"),
        (
            ' --model "results/tutorial models/biophysics.py"',
            "a checkpoint holds its whole model; pass --resume without --model",
        ),
    ):
        command = BLOCKS["resume-basics"].replace("basics-resumed.json", "rejected.json") + extra
        arguments, environment = shell.prepare(command)
        rejected = subprocess.run(
            arguments,
            env=environment,
            cwd=shell.cwd,
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        assert rejected.returncode != 0
        assert message in rejected.stderr
        assert not (shell.cwd / "results/tutorial runs/rejected.json").exists()

    # Resuming executes no model file: the checkpoint continues after the file
    # that built it has changed.
    model = shell.cwd / "results/tutorial models/biophysics.py"
    model.write_text("raise RuntimeError('model executed on resume')\n", encoding="utf-8")
    (shell.cwd / "results/tutorial runs/basics-resumed.json").unlink()
    again = shell.run("resume-basics")
    assert "model executed on resume" not in again.stderr
    assert (
        _document(shell.cwd / "results/tutorial runs/basics-resumed.json")["simulation"]
        == uninterrupted["simulation"]
    )


def test_tutorial_flags_paths_and_links() -> None:
    documents = [
        *sorted((ROOT / "docs/tutorials").glob("*.md")),
        ROOT / "environments/metal/README.md",
        ROOT / "environments/cuda/README.md",
        ROOT / "desktop/README.md",
        ROOT / "docs/development/tutorial-command-validation.md",
    ]
    parser = _parser()
    checked = 0
    for path in documents:
        text = path.read_text(encoding="utf-8")
        for target in re.findall(r"\[[^\]]+\]\(([^)]+)\)", text):
            if re.match(r"[a-z]+://", target):
                continue
            filename, _, anchor = target.partition("#")
            destination = (path.parent / filename).resolve() if filename else path
            assert destination.exists(), (path, target)
            if anchor and destination.suffix == ".md":
                headings = re.findall(
                    r"^#+\s+(.+)$", destination.read_text(encoding="utf-8"), re.MULTILINE
                )
                anchors = {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings}
                assert anchor in anchors, (path, target)
        before = checked
        for language, block in re.findall(r"```(console|sh)\n(.*?)\n```", text, re.DOTALL):
            del language
            for line in block.replace("\\\n", " ").splitlines():
                parts = shlex.split(line)
                if "microsimulator" not in parts or "--help" in parts:
                    continue
                # Exclude prose or output; only parse literal CLI invocations.
                if parts[:2] != ["uv", "run"]:
                    continue
                arguments = parser.parse_args(parts[parts.index("microsimulator") + 1 :])
                if (model := getattr(arguments, "model", None)) is not None:
                    model = cast(Path, model)
                    if model != Path("results/tutorial models/biophysics.py"):
                        assert (ROOT / model).is_file(), (path, model)
                    assert getattr(arguments, "resume", None) is None, (path, line)
                checked += 1
        # A tutorial that shows commands points to the guide on running them.
        if checked > before and path.parent == ROOT / "docs/tutorials" and path != GUIDE:
            assert "commands.md#" in text, path
    assert checked >= 20


def test_failed_command_cleanup_drains_descendant_pipes() -> None:
    # Killing a command's whole process tree releases the pipes its descendants hold.
    code = (
        "import subprocess, sys, time; "
        "subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)']); "
        "print('ready', flush=True); time.sleep(60)"
    )
    with subprocess.Popen(
        [sys.executable, "-c", code],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=sys.platform != "win32",
    ) as process:
        try:
            assert process.stdout is not None
            assert process.stdout.readline().strip() == "ready"
        finally:
            _kill_tree(process.pid)
        process.communicate(timeout=10)
        assert process.returncode is not None
