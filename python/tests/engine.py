"""The simulation beneath a model, for tests that drive the engine directly.

The package's interface is the model. These names reach the engine
underneath it: a simulation built and stepped by hand, what it is built from
and reports, the simulation of a model, and checkpoints and scene frames of a
simulation.
"""

from collections.abc import Mapping
from os import PathLike
from typing import Any

from microsimulator._core import (  # pyright: ignore[reportMissingModuleSource]
    BackendKind,
    BiomassDeposit,
    BiomassDepositParameters,
    CellInit,
    ContactDynamicsParameters,
    ContactDynamicsResult,
    DepositCells,
    FlowDrag,
    FlowParameters,
    FlowPort,
    FlowPortKind,
    FlowReport,
    FlowResult,
    FlowSolverKind,
    GridBoundary,
    GridBoundaryKind,
    GridBoundaryPatch,
    GridFacePatch,
    GridShape,
    RateInstruction,
    RateOp,
    RatePlan,
    SignalGridAffineReaction,
    SignalGridSpec,
    SignalGridVelocityField,
    Simulation,
    dumps_simulation_scene,
    load_checkpoint,
    signal_boundary_region_count,
    signal_boundary_region_offsets,
    simulation_of,
    wall_shear_stress,
)
from microsimulator._core import (  # pyright: ignore[reportMissingModuleSource]
    save_checkpoint as _save_checkpoint,
)


def declaring(species: int, signals: int) -> dict[str, Any]:
    """The model member of a checkpoint whose definition only names channels."""

    names = [{"name": f"species {index}"} for index in range(species)]
    zero = {"type": "Constant", "value": 0.0}
    return {
        "completed_steps": 0,
        "definition": {
            "apiVersion": "microsimulator.org/v1alpha1",
            "kind": "Model",
            "metadata": {"name": "channels"},
            "spec": {
                "environment": {
                    "media": [
                        {"signal": f"signal {index}", "diffusion": 1.0} for index in range(signals)
                    ]
                },
                "strains": [
                    {"name": "cell", "initialSpecies": [{**name, "value": zero} for name in names]}
                ],
            },
        },
        "flow": {},
        "reservoirs": [],
    }


def save_checkpoint(
    simulation: Simulation,
    path: str | PathLike[str],
    *,
    provenance: Mapping[str, Any] | None = None,
) -> None:
    """Save a simulation built by hand, beside a model that names its channels."""

    model = declaring(simulation.species_count, simulation.signal_count)
    _save_checkpoint(simulation, path, model, dict(provenance or {}))


def load_simulation(
    path: str | PathLike[str],
    *,
    backend: BackendKind = BackendKind.CPU,
    device_index: int = 0,
) -> Simulation:
    """The simulation a checkpoint holds, continued on a backend."""

    return load_checkpoint(path).simulation(backend=backend, device_index=device_index)


__all__ = [
    "BiomassDeposit",
    "BiomassDepositParameters",
    "CellInit",
    "ContactDynamicsParameters",
    "ContactDynamicsResult",
    "DepositCells",
    "FlowDrag",
    "FlowParameters",
    "FlowPort",
    "FlowPortKind",
    "FlowReport",
    "FlowResult",
    "FlowSolverKind",
    "GridBoundary",
    "GridBoundaryKind",
    "GridBoundaryPatch",
    "GridFacePatch",
    "GridShape",
    "RateInstruction",
    "RateOp",
    "RatePlan",
    "SignalGridAffineReaction",
    "SignalGridSpec",
    "SignalGridVelocityField",
    "Simulation",
    "declaring",
    "dumps_simulation_scene",
    "load_checkpoint",
    "load_simulation",
    "save_checkpoint",
    "signal_boundary_region_count",
    "signal_boundary_region_offsets",
    "simulation_of",
    "wall_shear_stress",
]
