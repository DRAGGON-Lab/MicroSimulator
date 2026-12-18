"""Keyword-argument entry points to the native flow solvers and biomass deposition.

Each function fills the native parameter object and calls the method bound on
`Simulation`. A supplied simulation selects the backend that executes the
call; otherwise a simulation on ``backend`` does.
"""

from __future__ import annotations

import math
from collections.abc import Iterable, Sequence
from typing import Protocol

import numpy as np
from microsimulator import (
    BackendKind,
    BiomassDeposit,
    BiomassDepositParameters,
    DepositCells,
    DepthAveragedFlowParameters,
    DepthAveragedFlowReport,
    DepthAveragedPortFlowParameters,
    DepthAveragedPortFlowResult,
    FlowAxis,
    FlowDrag,
    FlowPort,
    FlowPortKind,
    GridFace,
    GridFacePatch,
    ResolvedPortFlowParameters,
    ResolvedPortFlowReport,
    ResolvedPortFlowResult,
    SignalGridSpec,
    SignalGridVelocityField,
    Simulation,
    Vec3,
)
from numpy.typing import NDArray

_AXES = {"x": FlowAxis.X, "y": FlowAxis.Y, "z": FlowAxis.Z}


class RodLike(Protocol):
    @property
    def position(self) -> Vec3: ...
    @property
    def length(self) -> float: ...
    @property
    def radius(self) -> float: ...


class SpeciesRodLike(RodLike, Protocol):
    @property
    def species(self) -> list[float]: ...


def biomass_volume(length: float, radius: float) -> float:
    """Return pi*r**2*(length + 2*r), the volume native cell division conserves."""
    return math.pi * radius * radius * (length + 2 * radius)


def _native(simulation: Simulation | None, backend: BackendKind) -> Simulation:
    return simulation if simulation is not None else Simulation(backend)


_FACES = {
    "x": (GridFace.X_LOWER, GridFace.X_UPPER),
    "y": (GridFace.Y_LOWER, GridFace.Y_UPPER),
    "z": (GridFace.Z_LOWER, GridFace.Z_UPPER),
}


def axis_ports(spec: SignalGridSpec, axis: str, mean_inlet_speed: float) -> list[FlowPort]:
    """Ports across both whole faces of one axis.

    The lower carries the mean speed into the grid and the upper holds zero pressure.
    """
    shape = (spec.shape.x, spec.shape.y, spec.shape.z)
    index = "xyz".index(axis)
    first, second = (shape[other] for other in range(3) if other != index)
    patch = GridFacePatch((0, 0), (first, second))
    lower, upper = _FACES[axis]
    return [
        FlowPort(lower, patch, FlowPortKind.SPEED, mean_inlet_speed),
        FlowPort(upper, patch, FlowPortKind.PRESSURE, 0.0),
    ]


def solve_flow_field(
    spec: SignalGridSpec,
    *,
    mean_inlet_speed: float,
    axis: str = "y",
    mobility: Sequence[float] | None = None,
    cells: FlowDrag | None = None,
    tolerance: float = 1.0e-6,
    max_iterations: int = 50_000,
    simulation: Simulation | None = None,
    backend: BackendKind = BackendKind.CPU,
) -> tuple[SignalGridVelocityField, DepthAveragedFlowReport]:
    """Solve the depth-averaged flow along one axis at a mean inlet speed."""
    parameters = DepthAveragedFlowParameters()
    parameters.mean_inlet_speed = mean_inlet_speed
    parameters.axis = _AXES[axis]
    if cells is not None:
        parameters.cells = cells
    parameters.relative_tolerance = tolerance
    parameters.max_iterations = max_iterations
    result = _native(simulation, backend).solve_depth_averaged_flow(
        spec, [] if mobility is None else [float(value) for value in mobility], parameters
    )
    return result.field, result.report


def solve_port_flow_field(
    spec: SignalGridSpec,
    ports: Sequence[FlowPort],
    *,
    tolerance: float = 1.0e-6,
    max_iterations: int = 50_000,
    simulation: Simulation | None = None,
    backend: BackendKind = BackendKind.CPU,
) -> DepthAveragedPortFlowResult:
    """Solve the depth-averaged flow driven through ports."""
    parameters = DepthAveragedPortFlowParameters()
    parameters.relative_tolerance = tolerance
    parameters.max_iterations = max_iterations
    return _native(simulation, backend).solve_depth_averaged_port_flow(
        spec, list(ports), [], parameters
    )


def solve_stokes_field(
    spec: SignalGridSpec,
    *,
    mean_inlet_speed: float,
    axis: str = "y",
    drag: Sequence[float] | None = None,
    cells: FlowDrag | None = None,
    tolerance: float = 1.0e-6,
    max_outer_iterations: int = 5000,
    inner_tolerance: float = 1.0e-2,
    max_inner_iterations: int = 50_000,
    simulation: Simulation | None = None,
    backend: BackendKind = BackendKind.CPU,
) -> tuple[SignalGridVelocityField, ResolvedPortFlowReport]:
    """Solve the resolved Stokes-Brinkman flow along one axis at a mean inlet speed."""
    parameters = ResolvedPortFlowParameters()
    if cells is not None:
        parameters.cells = cells
    parameters.relative_tolerance = tolerance
    parameters.max_outer_iterations = max_outer_iterations
    parameters.inner_relative_tolerance = inner_tolerance
    parameters.max_inner_iterations = max_inner_iterations
    result = _native(simulation, backend).solve_resolved_port_flow(
        spec,
        axis_ports(spec, axis, mean_inlet_speed),
        [] if drag is None else [float(value) for value in drag],
        parameters,
    )
    return result.field, result.report


def solve_port_stokes_field(
    spec: SignalGridSpec,
    ports: Sequence[FlowPort],
    *,
    tolerance: float = 1.0e-6,
    max_outer_iterations: int = 5000,
    inner_tolerance: float = 1.0e-2,
    max_inner_iterations: int = 50_000,
    simulation: Simulation | None = None,
    backend: BackendKind = BackendKind.CPU,
) -> ResolvedPortFlowResult:
    """Solve the resolved Stokes-Brinkman flow driven through ports."""
    parameters = ResolvedPortFlowParameters()
    parameters.relative_tolerance = tolerance
    parameters.max_outer_iterations = max_outer_iterations
    parameters.inner_relative_tolerance = inner_tolerance
    parameters.max_inner_iterations = max_inner_iterations
    return _native(simulation, backend).solve_resolved_port_flow(spec, list(ports), [], parameters)


def gap_mobility(spec: SignalGridSpec) -> list[float]:
    """Hele-Shaw relative mobility ``(gap / max_gap)^2`` of each fluid site.

    A z column's gap is its fluid-site count; solid sites get zero.
    """
    dims = (spec.shape.x, spec.shape.y, spec.shape.z)
    obstacles = spec.obstacles
    if obstacles:
        fluid = (np.asarray(obstacles, dtype=np.uint8).reshape(dims) == 0).astype(np.float64)
    else:
        fluid = np.ones(dims, dtype=np.float64)
    gaps = fluid.sum(axis=2, keepdims=True)
    mobility = fluid * (gaps / float(np.max(gaps))) ** 2
    return [float(value) for value in mobility.ravel()]


def _deposit(
    spec: SignalGridSpec,
    cells: Sequence[RodLike],
    channels: Sequence[Sequence[float]],
    averaging_radius: float,
    selected: Simulation,
) -> BiomassDeposit:
    """Deposit the cells' biomass and each channel's per-cell values times it."""
    native = DepositCells()
    native.positions = [cell.position for cell in cells]
    native.lengths = [float(cell.length) for cell in cells]
    native.radii = [float(cell.radius) for cell in cells]
    native.channel_count = len(channels)
    native.channels = [float(value) for channel in channels for value in channel]
    parameters = BiomassDepositParameters()
    parameters.averaging_radius = averaging_radius
    return selected.deposit_biomass(spec, native, parameters)


def colony_volume_fraction(
    spec: SignalGridSpec,
    cells: Iterable[RodLike],
    *,
    averaging_radius: float = 4.0,
    simulation: Simulation | None = None,
    backend: BackendKind = BackendKind.CPU,
) -> NDArray[np.float64]:
    """Deposited biomass volume per voxel volume, shaped as the grid."""
    deposit = _deposit(spec, list(cells), [], averaging_radius, _native(simulation, backend))
    dims = (spec.shape.x, spec.shape.y, spec.shape.z)
    return np.asarray(deposit.density, dtype=np.float64).reshape(dims)


def colony_species_density(
    spec: SignalGridSpec,
    cells: Iterable[SpeciesRodLike],
    *,
    species: int,
    averaging_radius: float = 4.0,
    simulation: Simulation | None = None,
    backend: BackendKind = BackendKind.CPU,
) -> list[float]:
    """Deposited density of one species' concentration times biomass volume."""
    listed = list(cells)
    levels = [float(cell.species[species]) for cell in listed]
    deposit = _deposit(spec, listed, [levels], averaging_radius, _native(simulation, backend))
    return deposit.channels.tolist()
