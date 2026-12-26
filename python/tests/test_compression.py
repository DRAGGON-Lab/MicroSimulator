"""Cells whose length yields to the load along their axis."""

from __future__ import annotations

import math

import microsimulator as ms
import pytest
from engine import (
    CellInit,
    ContactDynamicsParameters,
    GridBoundaryKind,
    GridShape,
    SignalGridSpec,
    Simulation,
)
from microsimulator import (
    BackendKind,
    GrowthLoadLaw,
    PlaneConstraintInit,
    Vec3,
    backend_available,
)

BACKENDS = [pytest.param(backend, id=backend.name.lower()) for backend in BackendKind]


def _simulation(backend: BackendKind) -> Simulation:
    if not backend_available(backend):
        pytest.skip("native backend is not built")
    simulation = Simulation(backend)
    return simulation


def _between_walls(simulation: Simulation, half_width: float) -> None:
    for sign in (-1.0, 1.0):
        wall = PlaneConstraintInit()
        wall.point = Vec3(sign * half_width, 0.0, 0.0)
        wall.inward_normal = Vec3(-sign, 0.0, 0.0)
        simulation.add_plane_constraint(wall)


def _parameters(axial_stiffness: float, stall_load: float | None) -> ContactDynamicsParameters:
    parameters = ContactDynamicsParameters()
    parameters.axial_stiffness = axial_stiffness
    parameters.wall_stiffness = 1.0e4
    if stall_load is not None:
        growth = parameters.growth
        growth.law = GrowthLoadLaw.LINEAR
        growth.stall_load = stall_load
        parameters.growth = growth
    return parameters


def _rod(length: float = 2.0) -> CellInit:
    cell = CellInit()
    cell.length, cell.radius = length, 0.5
    return cell


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_stalled_cell_is_shorter_than_its_rest_length_by_its_load(backend: BackendKind) -> None:
    simulation = _simulation(backend)
    _between_walls(simulation, 2.0)
    cell = simulation.add_cell(_rod())
    parameters = _parameters(axial_stiffness=100.0, stall_load=4.0)
    for _ in range(59):
        simulation.step(0.05, parameters)
    result = simulation.step(0.05, parameters)
    held = simulation.cell(cell)
    load = result.axial_loads[held.slot]
    # The walls hold the cell at their separation, its growth stalls at the
    # stall load, and that load has pressed the fraction load / stiffness of its
    # length out of it.
    assert math.isclose(held.length, 3.0, abs_tol=2e-3)
    assert math.isclose(load, 4.0, rel_tol=1e-3)
    assert math.isclose(held.compression, held.length * load / 100.0, rel_tol=1e-3)

    # The stalled cell stays as it is.
    again = simulation.step(0.05, parameters)
    after = simulation.cell(cell)
    assert math.isclose(after.compression, held.compression, rel_tol=1e-3)
    assert math.isclose(again.axial_loads[after.slot], load, rel_tol=1e-3)


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_cell_that_grows_whatever_its_load_stores_its_growth(backend: BackendKind) -> None:
    simulation = _simulation(backend)
    _between_walls(simulation, 2.0)
    cell = simulation.add_cell(_rod(3.0))
    # Growth that ignores load presses ever more length out of a held cell.
    parameters = _parameters(axial_stiffness=100.0, stall_load=None)
    rest = 3.0
    for _ in range(9):
        simulation.step(0.05, parameters)
    result = simulation.step(0.05, parameters)
    held = simulation.cell(cell)
    grown = held.length + held.compression
    load = result.axial_loads[held.slot]
    assert grown > 1.5 * rest
    # The load is that of the compression to first order in the growth of a
    # step, which is a twentieth of the cell here.
    assert math.isclose(load, 100.0 * held.compression / held.length, rel_tol=0.06)
    # Each wall yields to the load by its own stiffness.
    assert math.isclose(held.length, 3.0 + 2.0 * load / 1.0e4, abs_tol=2e-3)


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_load_above_the_stiffness_leaves_a_cell_its_length(backend: BackendKind) -> None:
    simulation = _simulation(backend)
    _between_walls(simulation, 2.0)
    cell = simulation.add_cell(_rod(3.0))
    parameters = _parameters(axial_stiffness=100.0, stall_load=None)
    for _ in range(29):
        simulation.step(0.05, parameters)
    result = simulation.step(0.05, parameters)
    held = simulation.cell(cell)
    load = result.axial_loads[held.slot]
    assert load > 200.0
    assert math.isclose(held.length, 3.0 + 2.0 * load / 1.0e4, abs_tol=5e-3)
    assert math.isclose(load, 100.0 * held.compression / held.length, rel_tol=0.1)


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_compressed_cell_recovers_its_length_when_its_load_is_gone(
    backend: BackendKind,
) -> None:
    simulation = _simulation(backend)
    cell = _rod()
    cell.compression, cell.growth_rate = 0.2, 0.0
    held = simulation.add_cell(cell)
    result = simulation.step(0.05, _parameters(axial_stiffness=100.0, stall_load=4.0))
    released = simulation.cell(held)
    assert math.isclose(released.length + released.compression, 2.2, rel_tol=1e-6)
    # The drag of the fluid leaves a trace of it.
    assert 0.0 <= released.compression < 1e-4
    recovered = 0.2 - released.compression
    assert math.isclose(result.length_increments[released.slot], recovered, rel_tol=1e-5)


@pytest.mark.parametrize("backend", BACKENDS)
@pytest.mark.parametrize("dt", [0.01, 0.04])
def test_a_thick_fluid_delays_how_a_cell_recovers(backend: BackendKind, dt: float) -> None:
    """The delay is a twelfth of the drag along the cell, times its full length
    over its stiffness. An implicit step leaves the share tau / (dt + tau)."""
    viscosity, stiffness = 1.0, 100.0
    simulation = _simulation(backend)
    cell = _rod()
    cell.compression, cell.growth_rate = 0.2, 0.0
    held = simulation.add_cell(cell)
    parameters = _parameters(axial_stiffness=stiffness, stall_load=4.0)
    parameters.viscosity = viscosity
    simulation.step(dt, parameters)

    half = 0.5 * cell.length + cell.radius
    e = math.sqrt(1.0 - (cell.radius / half) ** 2)
    span = math.log((1.0 + e) / (1.0 - e))
    drag = 6.0 * math.pi * viscosity * half * (8.0 / 3.0) * e**3 / ((1.0 + e**2) * span - 2.0 * e)
    delay = drag * 2.0 * half / (12.0 * stiffness)
    assert math.isclose(simulation.cell(held).compression, 0.2 * delay / (dt + delay), rel_tol=1e-4)


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_cell_without_a_length_recovers_whatever_its_load(backend: BackendKind) -> None:
    """A load presses out a multiple of the length a cell has, so one without a
    length recovers its compression at the rate C / tau under any load."""
    dt, viscosity, stiffness = 0.01, 1.0, 100.0
    simulation = _simulation(backend)
    _between_walls(simulation, 0.49)
    cell = _rod(0.0)
    cell.compression, cell.growth_rate = 0.001, 0.0
    held = simulation.add_cell(cell)
    parameters = _parameters(axial_stiffness=stiffness, stall_load=None)
    parameters.viscosity = viscosity
    result = simulation.step(dt, parameters)
    after = simulation.cell(held)
    assert result.axial_loads[after.slot] > 0.2 * stiffness
    delay = 6.0 * math.pi * viscosity * cell.radius * 2.0 * cell.radius / (12.0 * stiffness)
    assert math.isclose(after.compression, 0.001 * delay / (dt + delay), rel_tol=1e-3)


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_cell_of_unyielding_length_is_not_compressed(backend: BackendKind) -> None:
    simulation = _simulation(backend)
    _between_walls(simulation, 2.0)
    cell = simulation.add_cell(_rod())
    parameters = _parameters(axial_stiffness=math.inf, stall_load=4.0)
    for _ in range(59):
        simulation.step(0.05, parameters)
    result = simulation.step(0.05, parameters)
    held = simulation.cell(cell)
    assert held.compression == 0.0
    assert math.isclose(result.axial_loads[held.slot], 4.0, rel_tol=1e-2)


def test_daughters_share_what_was_pressed_out_of_their_parent() -> None:
    simulation = Simulation()
    cell = _rod(4.0)
    cell.compression = 0.3
    parent = simulation.add_cell(cell)
    first, second = simulation.divide(parent)
    assert math.isclose(simulation.cell(first).compression, 0.15, rel_tol=1e-6)
    assert math.isclose(simulation.cell(second).compression, 0.15, rel_tol=1e-6)

    with pytest.raises(ValueError, match="compression must be finite and non-negative"):
        negative = _rod()
        negative.compression = -0.1
        simulation.add_cell(negative)
    with pytest.raises(ValueError, match="axial stiffness of a cell must be positive"):
        simulation.step(0.05, _parameters(axial_stiffness=0.0, stall_load=None))


def test_a_refused_step_leaves_what_is_pressed_out_of_each_cell() -> None:
    simulation = Simulation()
    shape = GridShape()
    shape.x, shape.y, shape.z = 9, 1, 1
    grid = SignalGridSpec()
    grid.signal_count = 1
    grid.shape = shape
    grid.diffusion = [50.0]
    grid.x_lower.kind = GridBoundaryKind.FIXED
    grid.x_lower.values = [1.0]
    grid.x_upper.kind = GridBoundaryKind.FIXED
    grid.x_upper.values = [0.0]
    # A solve that cannot reach its tolerance, so the step is refused after
    # its cells have moved.
    solver = grid.solver
    solver.max_iterations = 1
    solver.absolute_tolerance = 1.0e-30
    solver.relative_tolerance = 1.0e-30
    grid.solver = solver
    simulation.configure_signal_grid(grid)
    cells: list[int] = []
    for x in (3.0, 4.2):
        rod = CellInit()
        rod.position = Vec3(x, 0.0, 0.0)
        rod.direction = Vec3(1.0, 0.0, 0.0)
        rod.length, rod.radius, rod.growth_rate = 1.0, 0.25, 0.5
        cells.append(simulation.add_cell(rod))
    parameters = ContactDynamicsParameters()
    parameters.axial_stiffness = 100.0
    with pytest.raises(RuntimeError, match="did not converge"):
        simulation.step(0.05, parameters)
    for cell in cells:
        held = simulation.cell(cell)
        assert (held.length, held.compression) == (1.0, 0.0)
    assert simulation.time == 0.0


def test_a_model_states_a_finite_axial_stiffness() -> None:
    builder = (
        ms.Model.builder("rigid")
        .inoculate(ms.Strain("cell"), [ms.Founder()])
        .mechanics(ms.Mechanics(axial_stiffness=math.inf))
    )
    with pytest.raises(ms.ModelError, match="axial stiffness of a cell must be finite"):
        builder.build()
