#!/usr/bin/env python3
"""Decides which jobs of the CI workflow a change can affect.

`READS` lists, for each job, the paths that it builds or reads. A job runs when a changed path is
under one of them. Two kinds of change run every job: one to what decides the scope, and one to a
path that no job lists and `UNREAD` does not name, so that a new directory is tested until someone
says what reads it.

    git diff --name-only --no-renames <base> <head> | python3 scripts/ci_scope.py

prints `<job>=true` or `<job>=false` for each job, in the form of a GitHub Actions output.
`--all` prints `true` for every job, and `--check` checks the table against the repository.
"""

import argparse
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

# A path that ends in a slash is a directory. A path after "!" is left out of those before it.
ENGINE = ["CMakeLists.txt", "cmake/", "cpp/", "!cpp/python/", "!cpp/node/"]
HOST_ENGINE = [*ENGINE, "!cpp/cuda/", "!cpp/metal/"]
WORKSPACE = ["package.json", "pnpm-lock.yaml", "pnpm-workspace.yaml"]
CARGO = ["Cargo.lock", "Cargo.toml", "rust-toolchain.toml", "rustfmt.toml", "rust/"]
NATIVE_TESTS = [
    ".gitattributes",
    "CMakePresets.json",
    "desktop/tests/fixtures/",
    "docs/assets/devices/",
    "examples/",
    "lean/MicroSimulatorTest/verdicts.txt",
    "python/tests/fixtures/",
    "spec/",
    "tests/",
]

READS = {
    "python": [
        *HOST_ENGINE,
        "cpp/python/",
        ".python-version",
        "desktop/README.md",
        "desktop/tests/fixtures/",
        "docs/",
        "environments/",
        "examples/",
        "pyproject.toml",
        "python/",
        "scripts/",
        "spec/",
        "tests/source/",
        "uv.lock",
    ],
    # The layering check reads the whole engine.
    "native": [*ENGINE, *NATIVE_TESTS],
    "metal": [*ENGINE, "!cpp/cuda/", *NATIVE_TESTS, "scripts/run_metal_conformance.sh"],
    # The Python suite on Metal is slow on a hosted runner, so it runs for the Metal backend, the
    # kernel code it shares with the others, and the bindings. `AFTER_MERGE` adds the rest.
    "metal_python": [
        "cpp/metal/",
        "cpp/python/",
        "cpp/shared/",
        "scripts/run_metal_application_conformance.sh",
    ],
    "cuda_compile": [
        *ENGINE,
        "!cpp/metal/",
        "scripts/run_cuda_compile_check.sh",
        "spec/",
        "tests/",
    ],
    "lean": ["lean/", "spec/v1alpha1/examples/", "tests/examples/", "tests/well_posedness/"],
    "rust": [*HOST_ENGINE, *CARGO, "spec/", "tests/source/"],
    "node": [*HOST_ENGINE, "cpp/node/", *WORKSPACE, "node/", "spec/", "typescript/"],
    "typescript": [
        *WORKSPACE,
        "examples/microfluidic_trap_adhesion.py",
        "node/",
        "spec/",
        "tests/source/",
        "tests/well_posedness/cell-adhesion.model.json",
        "typescript/",
    ],
    # The app holds the engine, through the Rust package.
    "desktop": [
        *HOST_ENGINE,
        *CARGO,
        *WORKSPACE,
        "desktop/",
        "tests/well_posedness/cell-adhesion.model.json",
        "node/",
        "spec/",
        "typescript/",
        "ui/",
    ],
    "website": [*WORKSPACE, "docs/", "ui/", "website/"],
}

# What a job reads besides on a push to master.
AFTER_MERGE = {"metal_python": READS["python"]}

# The workflow that each job calls, which is read by that job.
WORKFLOWS = {
    "python": "python-checks.yml",
    "native": "native-tests.yml",
    "metal": "metal-conformance.yml",
    "metal_python": "metal-conformance.yml",
    "cuda_compile": "cuda-compile.yml",
    "lean": "lean.yml",
    "rust": "rust-session.yml",
    "node": "node-engine.yml",
    "typescript": "typescript-model.yml",
    "desktop": "desktop.yml",
    "website": "website.yml",
}

# What decides the scope.
EVERY_JOB = [".github/workflows/ci.yml", "scripts/ci_scope.py"]

# What no job but the pre-commit hooks reads.
UNREAD = [
    ".clang-format",
    ".clang-tidy",
    ".claude/",
    ".github/",
    ".gitignore",
    ".pre-commit-config.yaml",
    "CLAUDE.md",
    "LICENSE",
    "README.md",
    "slides/",
]


def lists(patterns: list[str], path: str) -> bool:
    """Whether the last pattern that holds of a path is not one that leaves it out."""
    listed = False
    for pattern in patterns:
        place = pattern.removeprefix("!")
        if path == place or (place.endswith("/") and path.startswith(place)):
            listed = not pattern.startswith("!")
    return listed


def is_placed(path: str) -> bool:
    """Whether the table says what reads a path, or that nothing does."""
    workflows = [f".github/workflows/{workflow}" for workflow in WORKFLOWS.values()]
    return any(lists(patterns, path) for patterns in [*READS.values(), workflows, UNREAD])


def scope(paths: list[str], *, merged: bool = False) -> dict[str, bool]:
    """Whether each job runs for a change to `paths`, on a pull request or a push to master."""
    reads = {
        job: [
            *patterns,
            *(AFTER_MERGE.get(job, []) if merged else []),
            f".github/workflows/{WORKFLOWS[job]}",
        ]
        for job, patterns in READS.items()
    }
    if any(lists(EVERY_JOB, path) or not is_placed(path) for path in paths):
        return dict.fromkeys(READS, True)
    runs = {job: any(lists(reads[job], path) for path in paths) for job in READS}
    # The Python suite is a step of the Metal job.
    runs["metal"] = runs["metal"] or runs["metal_python"]
    return runs


def check() -> int:
    """Reports patterns that hold of no file, and files that the table does not place."""
    files = subprocess.run(
        ["git", "ls-files"], cwd=ROOT, check=True, capture_output=True, text=True
    ).stdout.splitlines()
    patterns = {pattern.removeprefix("!") for job in READS.values() for pattern in job}
    patterns |= {f".github/workflows/{workflow}" for workflow in WORKFLOWS.values()}
    failures = [
        f"{pattern} is no file or directory of the repository"
        for pattern in sorted(patterns | set(EVERY_JOB))
        if not any(lists([pattern], path) for path in files)
    ]
    failures += [
        f"{path} is read by no job in READS and is not in UNREAD"
        for path in files
        if not lists(EVERY_JOB, path) and not is_placed(path)
    ]
    print("\n".join(failures), file=sys.stderr)
    return 1 if failures else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.partition("\n")[0])
    parser.add_argument("--all", action="store_true", help="run every job")
    parser.add_argument("--merged", action="store_true", help="the change is a push to master")
    parser.add_argument("--check", action="store_true", help="check the table")
    arguments = parser.parse_args()
    if arguments.check:
        return check()
    if arguments.all:
        runs = dict.fromkeys(READS, True)
    else:
        runs = scope(sys.stdin.read().splitlines(), merged=arguments.merged)
    for job, run in runs.items():
        print(f"{job}={str(run).lower()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
