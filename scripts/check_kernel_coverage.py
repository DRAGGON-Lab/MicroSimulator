#!/usr/bin/env python3
"""Checks that every GPU kernel is accounted for in `tests/conformance/kernel_coverage.json`.

The file places each kernel of the Metal and CUDA backends in one of three groups:

- `probes`: the probes of the worked examples, each with the kernels whose results it compares with
  the Lean library. A probe with no kernels runs code of the host.
- `without_examples`: quantities of the model that no worked example covers, each with the kernels
  that compute it. A kernel that a probe covers in part is here as well.
- `without_mathematics`: kernels that only count, sort, copy, or find their way.

A kernel that is in no group fails the check, and so does a name that is no kernel. The probes are
compared with the table in `tests/conformance/worked_examples_test.cpp`, the files that the table
reads with those under `tests/examples/`, and those with what `lean/WriteExamples.lean` writes.
"""

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
COVERAGE = "tests/conformance/kernel_coverage.json"
TABLE = "tests/conformance/worked_examples_test.cpp"
KERNEL = {
    "Metal": re.compile(r"\bkernel\s+void\s+([\w#]+)\s*\("),
    "CUDA": re.compile(r"__global__\s+void\s+(?:__launch_bounds__\s*\([^)]*\)\s*)?([\w#]+)\s*\("),
}
SOURCES = {"Metal": ("cpp/metal", {".metal"}), "CUDA": ("cpp/cuda", {".cu", ".cuh"})}


def step_kernels() -> set[str]:
    """The stages of the contact substep, which both backends define from one list."""
    layout = (ROOT / "cpp/shared/contact_step_layout.h").read_text()
    listed = re.search(r"#define MS_CONTACT_STEP_KERNELS\(X\)((?:.*\\\n)*.*)", layout)
    if listed is None:
        raise ValueError("contact_step_layout.h defines no MS_CONTACT_STEP_KERNELS")
    return set(re.findall(r"X\((\w+),", listed.group(1)))


def backend_kernels(backend: str) -> set[str]:
    """The kernels that a backend's sources define."""
    directory, suffixes = SOURCES[backend]
    names: set[str] = set()
    for path in (ROOT / directory).rglob("*"):
        if path.suffix in suffixes:
            names.update(KERNEL[backend].findall(path.read_text()))
    templates = {name for name in names if "#" in name}
    if templates != {"step_##name##_kernel"}:
        raise ValueError(f"{backend} defines kernels by macros unknown to this check: {templates}")
    return (names - templates) | {f"step_{stage}_kernel" for stage in step_kernels()}


def table_entries() -> list[tuple[str, str, bool]]:
    """The file and the probe of each entry of the table, and whether it runs on the host alone."""
    text = (ROOT / TABLE).read_text()
    starts = [match.start() for match in re.finditer(r"\{\.file = ", text)]
    entries = []
    for start, end in zip(starts, [*starts[1:], len(text)], strict=True):
        entry = text[start:end]
        names = re.match(r'\{\.file = "(\w+)",\s*\.kernel = "(\w+)"', entry)
        if names is None:
            raise ValueError(f"cannot read the entry of {TABLE} that starts {entry[:60]!r}")
        host = re.search(r"\.precision = (on_the_host|\{[^}]*\.metal = 0\b)", entry)
        entries.append((names.group(1), names.group(2), host is not None))
    return entries


def differences(what: str, found: set[str], expected: set[str], where: str) -> list[str]:
    """What is in one set and not the other, a line for each."""
    return [f"{what} {name} is not in {where}" for name in sorted(found - expected)]


def main() -> int:
    coverage = json.loads((ROOT / COVERAGE).read_text())
    probes: dict[str, list[str]] = coverage["probes"]
    probed = {kernel for kernels in probes.values() for kernel in kernels}
    unprobed = {kernel for kernels in coverage["without_examples"].values() for kernel in kernels}
    plain = set(coverage["without_mathematics"])
    kernels = {backend: backend_kernels(backend) for backend in SOURCES}
    defined = set().union(*kernels.values())
    listed = probed | unprobed | plain

    failures = differences("kernel", defined, listed, COVERAGE)
    failures += differences("the name", listed, defined, "the Metal or CUDA sources")
    failures += [
        f"kernel {name} is listed without mathematics and with some"
        for name in sorted(plain & (probed | unprobed))
    ]

    entries = table_entries()
    tabled = {probe for _, probe, _ in entries}
    failures += differences("probe", tabled, set(probes), COVERAGE)
    failures += differences("probe", set(probes), tabled, TABLE)
    for _, probe, on_the_host in entries:
        covered = set(probes.get(probe, []))
        if on_the_host and covered:
            failures.append(f"probe {probe} runs on the host alone and lists kernels")
        if not on_the_host:
            failures += [
                f"probe {probe} lists no {backend} kernel"
                for backend, names in kernels.items()
                if not covered & names
            ]

    files = {path.stem for path in (ROOT / "tests/examples").glob("*.json")}
    read = {file for file, _, _ in entries}
    writer = (ROOT / "lean/WriteExamples.lean").read_text()
    writer = writer[writer.index("def files") : writer.index("def number")]
    written = set(re.findall(r'^  \("(\w+)", [\w.]+\)[,\]]', writer, re.M))
    failures += differences("the examples of", files, read, TABLE)
    failures += differences("the examples of", read, files, "tests/examples")
    failures += differences("the examples of", files, written, "lean/WriteExamples.lean")
    failures += differences("the examples of", written, files, "tests/examples")

    print("\n".join(failures), file=sys.stderr)
    if not failures:
        print(
            f"{len(defined)} kernels: {len(probed)} compared with the Lean library, "
            f"{len(unprobed - probed)} without examples, {len(plain)} without mathematics"
        )
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
