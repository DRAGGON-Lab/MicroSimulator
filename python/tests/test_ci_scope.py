"""Which checks of the CI workflow a change runs, as `scripts/ci_scope.py` decides."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "ci_scope.py"
ENGINE = {"python", "native", "metal", "cuda_compile", "rust", "node", "desktop"}
EVERY = ENGINE | {"metal_python", "lean", "typescript", "website"}


def _jobs(paths: list[str], *options: str) -> set[str]:
    """The jobs that a change to `paths` runs."""

    output = subprocess.run(
        [sys.executable, str(SCRIPT), *options],
        input="\n".join(paths),
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    runs = dict(line.split("=") for line in output.splitlines())
    assert set(runs) == EVERY
    return {job for job, run in runs.items() if run == "true"}


@pytest.mark.parametrize(
    ("path", "jobs"),
    [
        ("website/app/routes/download.tsx", {"website"}),
        ("docs/engine/flow.md", {"python", "website"}),
        ("lean/MicroSimulator/Transport.lean", {"lean"}),
        ("cpp/cuda/cuda_flow.cu", {"native", "cuda_compile"}),
        ("cpp/metal/metal_flow.mm", {"native", "metal", "metal_python"}),
        ("cpp/core/links.cpp", ENGINE),
        ("README.md", set[str]()),
        ("scripts/ci_scope.py", EVERY),
        ("a_new_directory/file", EVERY),
    ],
)
def test_a_change_runs_the_checks_that_read_it(path: str, jobs: set[str]) -> None:
    assert _jobs([path]) == jobs


def test_the_python_suite_on_metal_runs_for_the_engine_after_a_merge() -> None:
    assert _jobs(["cpp/core/links.cpp"], "--merged") == ENGINE | {"metal_python"}
    assert _jobs(["website/app/routes/download.tsx"], "--merged") == {"website"}


def test_several_paths_run_the_checks_of_each() -> None:
    assert _jobs(["lean/README.md", "website/README.md"]) == {"lean", "website"}
