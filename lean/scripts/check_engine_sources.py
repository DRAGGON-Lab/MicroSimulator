#!/usr/bin/env python3
"""Checks the engine sources that the library names.

A `Scheme` module says in its docstring where the engine computes what it
states: it names the functions and the files that hold them. Every file named
anywhere in the library must exist, and every file named in a paragraph that
says where the engine computes something must hold at least one of the
functions the paragraph names.

A fixture in `tests/spec/` names, for each backend, the file and the function
that compute its kernel. Each file must exist and hold its function, and the
probe of each backend the fixture names, for its subsystem, must name the kernel, so
that the engine's test can run it.
"""

import json
import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]
PROBES = {
    "flow": {
        "cpu": "cpp/cpu/cpu_kernel_probe.cpp",
        "metal": "cpp/metal/metal_flow.mm",
        "cuda": "cpp/cuda/cuda_flow.cu",
    },
    "drift": {
        "cpu": "cpp/cpu/cpu_kernel_probe.cpp",
        "metal": "cpp/metal/metal_cell_kernels.mm",
        "cuda": "cpp/cuda/cuda_cell_kernels.cu",
    },
}
PATH = re.compile(r"`((?:cpp|docs)/[A-Za-z0-9_./-]+\.[a-z]+)`")
NAME = re.compile(r"`([a-z][a-z0-9]*(?:_[a-z0-9]+)+)`")


def main() -> int:
    failures = []
    sources = sorted((REPO / "lean" / "MicroSimulator").rglob("*.lean"))
    sources += sorted((REPO / "lean" / "roadmap").glob("*.md"))
    for source in sources:
        text = source.read_text()
        where = source.relative_to(REPO)
        for path in sorted(set(PATH.findall(text))):
            if not (REPO / path).exists():
                failures.append(f"{where}: names {path}, which does not exist")
        for paragraph in text.split("\n\n"):
            if "The engine" not in paragraph:
                continue
            names = set(NAME.findall(paragraph))
            for path in sorted(set(PATH.findall(paragraph))):
                file = REPO / path
                if not names or not file.exists() or file.suffix == ".md":
                    continue
                held = file.read_text(errors="replace")
                if not any(name in held for name in names):
                    failures.append(f"{where}: {path} holds none of {', '.join(sorted(names))}")
    for fixture in sorted((REPO / "tests" / "spec").rglob("*.json")):
        where = fixture.relative_to(REPO)
        contract = json.loads(fixture.read_text())
        subsystem = fixture.relative_to(REPO / "tests" / "spec").parts[0]
        backends = {source["backend"] for source in contract.get("sources", [])}
        for backend, probe in PROBES.get(subsystem, {}).items():
            if backend not in backends:
                continue
            if f'"{contract["kernel"]}"' not in (REPO / probe).read_text(errors="replace"):
                failures.append(f"{where}: the probe in {probe} does not run {contract['kernel']}")
        if subsystem not in PROBES:
            failures.append(f"{where}: no probes are listed for the subsystem {subsystem}")
        for source in contract.get("sources", []):
            file = REPO / source["file"]
            if not file.exists():
                failures.append(f"{where}: names {source['file']}, which does not exist")
            elif source["function"] not in file.read_text(errors="replace"):
                failures.append(f"{where}: {source['file']} does not hold {source['function']}")
    for failure in failures:
        print(failure)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
