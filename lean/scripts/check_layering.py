#!/usr/bin/env python3
"""Checks that every import of the library goes down its layers.

The libraries, from the bottom: `Numerics` imports Mathlib only. `MicroSimulator` is divided into
subsystems, each of which imports only those before it in `SUBSYSTEMS`. Within a subsystem a
module is at one level, and imports only the levels `LEVELS` allows it. The oracle reads only
specifications and contracts, so that it never builds a proof over the reals.
"""

import pathlib
import re
import sys

SUBSYSTEMS = ["Engine", "Device", "Cells", "Growth", "Transport", "Flow", "Mechanics", "Coupling"]

# What a module at each level may import, besides Mathlib, Batteries, and Lean.
LEVELS = {
    "numerics": {"numerics"},
    "engine": {"numerics", "engine"},
    "model": {"numerics", "model"},
    "scheme": {"numerics", "engine", "model", "scheme"},
    "spec": {"floating", "engine", "spec"},
    "bridge": {"numerics", "engine", "model", "scheme", "spec", "bridge"},
    "contract": {"floating", "engine", "spec", "contract"},
    "oracle": {"floating", "engine", "spec", "contract", "oracle"},
    "test": {
        "numerics", "floating", "engine", "model", "scheme", "spec", "bridge", "contract", "root"
    },
}

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIBRARIES = ("Numerics", "MicroSimulator", "Oracle", "MicroSimulatorTest")
EXTERNAL = ("Mathlib", "Batteries", "Lean", "Std", "Init")


def classify(module: str) -> tuple[str, str | None]:
    """The level of a module and its subsystem, if it has one."""
    parts = module.split(".")
    if module in ("Numerics", "MicroSimulator") or (
        parts[0] == "MicroSimulator" and len(parts) == 2 and parts[1] in SUBSYSTEMS
    ):
        return "root", None
    if parts[0] == "Numerics":
        return ("floating" if parts[1] == "FloatingPoint" else "numerics"), None
    if parts[0] == "Oracle":
        return "oracle", None
    if parts[0] == "MicroSimulatorTest":
        return "test", None
    subsystem = parts[1]
    if subsystem == "Engine":
        return "engine", subsystem
    if subsystem in ("Device", "Cells"):
        return "model", subsystem
    level = parts[2]
    if level == "Kernels":
        return {"Spec": "spec", "Bridge": "bridge", "Contract": "contract"}[parts[-1]], subsystem
    return level.lower(), subsystem


def allowed(level: str, imported_level: str) -> bool:
    """Whether a module at one level may import a module at another."""
    if imported_level == "numerics" and level in ("spec", "contract", "oracle"):
        return False
    if imported_level == "floating" and "numerics" in LEVELS[level]:
        return True
    return imported_level in LEVELS[level]


def problems(module: str, imported: str) -> list[str]:
    """What is wrong with one import of a module, if anything."""
    level, subsystem = classify(module)
    imported_level, imported_subsystem = classify(imported)
    found = []
    if not allowed(level, imported_level):
        found.append(f"{module} imports {imported}: a {level} does not import a {imported_level}")
    order = SUBSYSTEMS.index
    if subsystem and imported_subsystem and order(imported_subsystem) > order(subsystem):
        found.append(f"{module} imports {imported}: {subsystem} precedes {imported_subsystem}")
    return found


def main() -> int:
    failures = []
    for path in sorted(ROOT.glob("**/*.lean")):
        relative = path.relative_to(ROOT)
        if relative.parts[0] not in LIBRARIES:
            continue
        module = ".".join(relative.with_suffix("").parts)
        if classify(module)[0] == "root":
            continue
        for imported in re.findall(r"^(?:public )?import (\S+)", path.read_text(), re.M):
            if imported.split(".")[0] not in EXTERNAL:
                failures += problems(module, imported)
    for failure in failures:
        print(failure)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
