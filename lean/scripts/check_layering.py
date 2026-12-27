#!/usr/bin/env python3
"""Checks that each directory of the library imports only those before it in `DIRECTORIES`.

A module is placed by the longest path in the list that holds it. Modules beside the listed
directories of a subsystem, such as `Mechanics.Links`, are held only to the order of the subsystems.
`MicroSimulator.Example` is on a level with `Grid`. Nothing in the library imports its tests or
`WriteExamples`.
"""

import pathlib
import re
import sys

DIRECTORIES = [
    "Foundations",
    "Grid",
    "Device",
    "Cells",
    "Growth",
    "Transport",
    "Transport.Scheme",
    "Transport.Evolution",
    "Transport.Signals",
    "Flow",
    "Mechanics",
    "Mechanics.Contact.Geometry",
    "Mechanics.Contact.Problem",
    "Mechanics.Contact.Force",
    "Coupling",
    "Coupling.Exchange",
    "Coupling.Model",
    "Coupling.History",
    "Coupling.Colony",
    "Document",
    "Document.Format",
    "Document.Check",
    "Document.Meaning",
    "WellPosedness",
    "WellPosedness.Equations",
    "WellPosedness.Boundedness",
    "WellPosedness.Uniqueness",
    "WellPosedness.Continuity",
    "WellPosedness.Measurability",
    "Convergence",
]
ROOT = pathlib.Path(__file__).resolve().parent.parent


def directory(module: str) -> str:
    """The listed directory that holds a module."""
    path = module.removeprefix("MicroSimulator.")
    held = [name for name in DIRECTORIES if path == name or path.startswith(name + ".")]
    return max(held, key=len, default="Grid")


def comes_after(imported: str, module: str) -> bool:
    """Whether a module's directory is listed before that of what it imports."""
    here, there = directory(module), directory(imported)
    subsystem = here.split(".")[0]
    if subsystem == there.split(".")[0] and subsystem in (here, there):
        return False
    return DIRECTORIES.index(there) > DIRECTORIES.index(here)


def main() -> int:
    failures = []
    for path in sorted((ROOT / "MicroSimulator").glob("**/*.lean")):
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        for imported in re.findall(r"^(?:public )?import (\S+)", path.read_text(), re.M):
            library = imported.split(".")[0]
            if library in ("MicroSimulatorTest", "WriteExamples"):
                failures.append(f"{module} imports {imported}")
            elif library == "MicroSimulator" and comes_after(imported, module):
                failures.append(f"{module} imports {imported}, which comes after it")
    print("\n".join(failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
