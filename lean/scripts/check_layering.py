#!/usr/bin/env python3
"""Checks that each subsystem of the library imports only those before it in `SUBSYSTEMS`.

The modules beside the subsystems, such as `MicroSimulator.Example`, are on a level with `Grid`.
Nothing in the library imports its tests or `WriteExamples`.
"""

import pathlib
import re
import sys

SUBSYSTEMS = [
    "Foundations",
    "Grid",
    "Device",
    "Cells",
    "Growth",
    "Transport",
    "Flow",
    "Mechanics",
    "Coupling",
    "Document",
    "WellPosedness",
]
ROOT = pathlib.Path(__file__).resolve().parent.parent


def rank(module: str) -> int:
    """The place of a module's subsystem in the order."""
    subsystem = module.split(".")[1]
    return SUBSYSTEMS.index(subsystem if subsystem in SUBSYSTEMS else "Grid")


def main() -> int:
    failures = []
    for path in sorted((ROOT / "MicroSimulator").glob("**/*.lean")):
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        for imported in re.findall(r"^(?:public )?import (\S+)", path.read_text(), re.M):
            library = imported.split(".")[0]
            if library in ("MicroSimulatorTest", "WriteExamples"):
                failures.append(f"{module} imports {imported}")
            elif library == "MicroSimulator" and rank(imported) > rank(module):
                failures.append(f"{module} imports {imported}, which comes after it")
    print("\n".join(failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
