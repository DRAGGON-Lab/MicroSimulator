"""The forces cells and a device's fluid exert on each other."""

from __future__ import annotations

import math
from pathlib import Path

import microsimulator as ms
import numpy as np
import pytest
from flow_reference import duct_grid
from native_flow import solve_flow_field, solve_stokes_field

_BACKENDS = [backend for backend in ms.BackendKind if ms.backend_available(backend)]


def _uniform(spec: ms.SignalGridSpec, drag: float, source_y: float) -> ms.FlowDrag:
    cells = ms.FlowDrag()
    cells.drag = [drag] * spec.site_count
    cells.source = [(0.0, source_y, 0.0)] * spec.site_count
    return cells


@pytest.mark.parametrize("backend", _BACKENDS)
def test_cells_at_rest_slow_a_shallow_flow_as_their_drag_adds_to_the_walls(
    backend: ms.BackendKind,
) -> None:
    # A gap of height H whose cells drag with inverse permeability d carries
    # 1 / (1 + H^2 d / 12) of the flow the same pressures drive without them.
    height, drag = 2.0, 1.5
    spec = duct_grid(3, 8, 2, (1.0, 0.5, 1.0))
    simulation = ms.Simulation(backend)
    ports = [
        ms.FlowPort(
            ms.GridFace.Y_LOWER, ms.GridFacePatch((0, 0), (3, 2)), ms.FlowPortKind.PRESSURE, 6.0
        ),
        ms.FlowPort(
            ms.GridFace.Y_UPPER, ms.GridFacePatch((0, 0), (3, 2)), ms.FlowPortKind.PRESSURE, 0.0
        ),
    ]
    empty = simulation.solve_depth_averaged_port_flow(spec, ports)
    parameters = ms.DepthAveragedPortFlowParameters()
    cells = ms.FlowDrag()
    cells.drag = [drag] * spec.site_count
    parameters.cells = cells
    held = simulation.solve_depth_averaged_port_flow(spec, ports, [], parameters)
    slowed = 1.0 / (1.0 + height**2 * drag / 12.0)
    assert math.isclose(held.ports[0].mean_speed, slowed * empty.ports[0].mean_speed, rel_tol=1e-5)
    assert empty.report.solves == held.report.solves == 1


def _open_ends(spec: ms.SignalGridSpec, depth: int) -> list[ms.FlowPort]:
    """Ports over the whole of both ends of a duct, with a pressure across them."""
    patch = ms.GridFacePatch((0, 0), (spec.shape.x, depth))
    return [
        ms.FlowPort(ms.GridFace.Y_LOWER, patch, ms.FlowPortKind.PRESSURE, 1.0),
        ms.FlowPort(ms.GridFace.Y_UPPER, patch, ms.FlowPortKind.PRESSURE, 0.0),
    ]


@pytest.mark.parametrize("backend", _BACKENDS)
def test_the_force_of_cells_drives_a_shallow_flow_as_a_pressure_gradient_does(
    backend: ms.BackendKind,
) -> None:
    # A force per volume s over the viscosity drives a gap of height H at
    # H^2 s / 12, less what the cells' drag takes, beside what the pressure
    # across the ports drives.
    height, drag, source = 2.0, 1.5, 0.3
    spec = duct_grid(3, 8, 2, (1.0, 0.5, 1.0))
    simulation = ms.Simulation(backend)
    ports = _open_ends(spec, 2)
    parameters = ms.DepthAveragedPortFlowParameters()
    parameters.cells = _uniform(spec, drag, 0.0)
    held = simulation.solve_depth_averaged_port_flow(spec, ports, [], parameters)
    parameters.cells = _uniform(spec, drag, source)
    driven = simulation.solve_depth_averaged_port_flow(spec, ports, [], parameters)
    expected = (height**2 * source / 12.0) / (1.0 + height**2 * drag / 12.0)
    added = driven.ports[0].mean_speed - held.ports[0].mean_speed
    assert math.isclose(added, expected, rel_tol=1e-4)
    assert math.isclose(driven.ports[1].mean_speed, -driven.ports[0].mean_speed, rel_tol=1e-5)

    # Along one axis the stated speed is that of the whole flow, so the
    # pressure makes up what the cells do not drive.
    field, _ = solve_flow_field(
        spec, mean_inlet_speed=0.7, cells=_uniform(spec, drag, source), backend=backend
    )
    assert all(math.isclose(value, 0.7, rel_tol=1e-5) for value in field.y_faces)


@pytest.mark.parametrize("backend", _BACKENDS)
def test_the_force_of_cells_drives_a_resolved_flow_between_plates(backend: ms.BackendKind) -> None:
    # Between plates a spacing h beyond the outermost sites of a gap H, a
    # uniform force per volume s over the viscosity drives the discrete
    # Poiseuille flow of mean speed s (H^2 / 12 + h^2 / 6).
    count, source = 16, 0.8
    h = 1.0 / count
    spec = duct_grid(count, 6, 1, (h, 0.25, 1.0))
    simulation = ms.Simulation(backend)
    ports = _open_ends(spec, 1)
    # Binary32 keeps this grid's port solve from the default tolerance.
    parameters = ms.ResolvedPortFlowParameters()
    parameters.relative_tolerance = 1.0e-5
    empty = simulation.solve_resolved_port_flow(spec, ports, [], parameters)
    parameters.cells = _uniform(spec, 0.0, source)
    driven = simulation.solve_resolved_port_flow(spec, ports, [], parameters)
    expected = source * (1.0 / 12.0 + h * h / 6.0)
    added = driven.ports[0].mean_speed - empty.ports[0].mean_speed
    assert math.isclose(added, expected, rel_tol=1e-3)
    assert driven.report.divergence_rms < 1e-4

    # The drag of cells is the drag of a porous region.
    porous = [3.0] * spec.site_count
    as_region, _ = solve_stokes_field(spec, mean_inlet_speed=1.0, drag=porous, backend=backend)
    as_cells, _ = solve_stokes_field(
        spec, mean_inlet_speed=1.0, cells=_uniform(spec, 3.0, 0.0), backend=backend
    )
    assert all(
        math.isclose(left, right, rel_tol=1e-4, abs_tol=1e-5)
        for left, right in zip(as_region.y_faces, as_cells.y_faces, strict=True)
    )


def _bed(
    *,
    backend: ms.BackendKind,
    cells: bool,
    resolved: bool = False,
    fixed: bool = True,
    steps: int = 6,
    interval: int = 1,
    fluid: ms.Fluid | None = None,
) -> tuple[ms.Model, list[ms.StepReport]]:
    """A straight channel with a bed of cells across its whole width."""
    width, length, height = 12.0, 40.0, 2.0
    environment = (
        ms.Environment(
            ms.Layout(
                boxes=[((0.0, 0.0, 0.0), (width, length, height))],
                size=(width, length),
                ports=[
                    ms.LayoutPort(ms.GridFace.Y_LOWER, 0.0, width, speed=30.0),
                    ms.LayoutPort(ms.GridFace.Y_UPPER, 0.0, width),
                ],
                resolved_flow=resolved,
            )
        )
        .carrying(ms.Signal("dye"))
        .resolved_at((1.0, 1.0, 1.0))
    )
    if fluid is not None:
        environment = environment.with_fluid(fluid)
    strain = ms.Strain("cell").with_radius(0.4)
    founders = [
        ms.Founder(position=(x + 0.5, y, 1.0), length=1.2, fixed=fixed, direction=(1.0, 0.0, 0.0))
        for x in range(1, 11, 2)
        for y in (16.0, 19.0, 22.0)
    ]
    builder = (
        ms.Model.builder("bed")
        .on(ms.Backend(backend))
        .inside(environment)
        .time_unit("s")
        .mechanics(ms.Mechanics())
        .resolving_flow_every(interval, ms.FlowFeedback(hindrance=0.0, averaging_radius=3.0))
    )
    model = builder.inoculate(strain, founders if cells else []).build()
    reports: list[ms.StepReport] = []
    for _ in range(steps):
        model.step(0.01)
        reports.append(model.last_step)
    return model, reports


@pytest.mark.parametrize("backend", _BACKENDS)
def test_a_fixed_bed_raises_the_pressure_by_the_force_the_fluid_exerts_on_it(
    backend: ms.BackendKind,
) -> None:
    _, empty = _bed(backend=backend, cells=False)
    _, held = _bed(backend=backend, cells=True)
    last = held[-1]
    assert last.flow_resolved
    # The flow and the forces settle, and the fluid then receives the opposite
    # of the force it exerts on the cells.
    assert last.flow_coupling_residual < 1e-4
    assert held[0].flow_coupling_residual > last.flow_coupling_residual
    # The flux is stated, so the cells show in the pressure that drives it:
    # the rise in the inlet's pressure over the channel's cross-section is the
    # force on the bed.
    rise = last.ports[0].pressure - empty[-1].ports[0].pressure
    assert rise > 0.0
    assert last.fluid_force.y > 0.0
    assert math.isclose(rise * 12.0 * 2.0, last.fluid_force.y, rel_tol=1e-4)
    assert abs(last.fluid_force.x) < 1e-3 * last.fluid_force.y
    assert math.isclose(last.ports[0].mean_speed, 30.0, rel_tol=1e-4)


@pytest.mark.parametrize("backend", _BACKENDS)
def test_cells_carried_by_the_flow_exert_no_force_on_it(backend: ms.BackendKind) -> None:
    _, empty = _bed(backend=backend, cells=False)
    model, carried = _bed(backend=backend, cells=True, fixed=False)
    last = carried[-1]
    held_force = _bed(backend=backend, cells=True)[1][-1].fluid_force.y
    assert abs(last.fluid_force.y) < 1e-3 * held_force
    assert math.isclose(last.ports[0].pressure, empty[-1].ports[0].pressure, rel_tol=1e-3)
    # The cells moved with the medium.
    assert all(cell.position.y > 16.5 for cell in model.simulation.cells())


@pytest.mark.parametrize("backend", _BACKENDS)
def test_a_fixed_bed_resists_a_resolved_flow(backend: ms.BackendKind) -> None:
    _, empty = _bed(backend=backend, cells=False, resolved=True, steps=2)
    _, held = _bed(backend=backend, cells=True, resolved=True, steps=4)
    last = held[-1]
    assert last.flow_resolved and last.flow_coupling_residual < 5e-3
    rise = last.ports[0].pressure - empty[-1].ports[0].pressure
    # The walls carry part of what the bed's wake changes, so the pressure
    # rise answers for most of the force on the bed and not all of it.
    assert 0.6 * last.fluid_force.y < rise * 12.0 * 2.0 < 1.4 * last.fluid_force.y


@pytest.mark.parametrize("backend", _BACKENDS)
def test_a_fluid_with_inertia_settles_on_the_flow_a_fixed_bed_gives_one_without(
    backend: ms.BackendKind,
) -> None:
    # Momentum crosses the channel's height in microseconds, so each step of
    # ten milliseconds ends at the steady flow, and at this speed the fluid's
    # inertia carries nothing: the flow is the one without it.
    water = ms.Fluid(viscosity=1.0e-3, density=1000.0)
    still = ms.Fluid(viscosity=1.0e-3, density=0.0)
    _, plain = _bed(backend=backend, cells=True, resolved=True, fluid=still)
    _, empty = _bed(backend=backend, cells=False, resolved=True, fluid=water)
    _, dense = _bed(backend=backend, cells=True, resolved=True, fluid=water)
    last = dense[-1]
    assert last.flow_resolved
    assert last.fluid_force.y > 0.0
    assert math.isclose(last.fluid_force.y, plain[-1].fluid_force.y, rel_tol=1e-3)
    assert math.isclose(last.ports[0].pressure, plain[-1].ports[0].pressure, rel_tol=1e-3)
    assert last.ports[0].pressure > 1.05 * empty[-1].ports[0].pressure
    assert math.isclose(last.ports[0].mean_speed, 30.0, rel_tol=1e-3)


@pytest.mark.parametrize("backend", _BACKENDS)
def test_the_interval_between_solves_leaves_a_settled_bed_alone(backend: ms.BackendKind) -> None:
    _, often = _bed(backend=backend, cells=True, steps=12)
    _, seldom = _bed(backend=backend, cells=True, steps=12, interval=2)
    assert math.isclose(often[-1].fluid_force.y, seldom[-1].fluid_force.y, rel_tol=1e-3)


@pytest.mark.parametrize("backend", _BACKENDS)
@pytest.mark.parametrize("sheets", [3, 4])
def test_a_packed_bed_of_spheres_has_the_drag_of_kozeny_and_carman(
    backend: ms.BackendKind, sheets: int
) -> None:
    # A cubic lattice of spheres fills a channel. The force on a stretch of it
    # away from its ends is the Kozeny-Carman drag of its volume fraction, and
    # the Stokes drag that the crowding factor starts from.
    width, height, spacing, speed = 8.0, float(sheets), 1.0, 2.0
    radius = 0.49 if sheets == 4 else 0.42

    def force(length: int) -> float:
        environment = (
            ms.Environment(
                ms.Layout(
                    boxes=[((0.0, 0.0, 0.0), (width, 40.0, height))],
                    size=(width, 40.0),
                    ports=[
                        ms.LayoutPort(ms.GridFace.Y_LOWER, 0.0, width, speed=speed),
                        ms.LayoutPort(ms.GridFace.Y_UPPER, 0.0, width),
                    ],
                )
            )
            .carrying(ms.Signal("dye"))
            .resolved_at((1.0, 1.0, 1.0))
        )
        founders = [
            ms.Founder(position=(x + 0.5, y + 0.5, z + 0.5), length=0.0, radius=radius, fixed=True)
            for x in range(int(width))
            for y in range(8, 8 + length)
            for z in range(sheets)
        ]
        model = (
            ms.Model.builder("packed")
            .on(ms.Backend(backend))
            .inside(environment)
            .time_unit("s")
            .resolving_flow_every(1, ms.FlowFeedback(averaging_radius=spacing))
            .inoculate(ms.Strain("sphere"), founders)
            .build()
        )
        for _ in range(8):
            model.step(0.001)
        return model.last_step.fluid_force.y

    stretch = force(20) - force(12)
    fraction = 4.0 / 3.0 * math.pi * radius**3 / spacing**3
    carman = 180.0 * fraction**2 / ((2.0 * radius) ** 2 * (1.0 - fraction) ** 3)
    stokes = 4.5 * fraction / radius**2
    expected = 1.0e-3 * (carman + stokes) * speed * width * height * 8.0
    assert math.isclose(stretch, expected, rel_tol=0.05)
    assert stokes < 0.2 * carman


@pytest.mark.parametrize("backend", _BACKENDS)
def test_a_coupled_run_resumes_between_solves(backend: ms.BackendKind, tmp_path: Path) -> None:
    model, _ = _bed(backend=backend, cells=True, fixed=False, steps=4, interval=3)
    archive = tmp_path / "bed.json"
    model.save(archive)
    resumed = ms.Model.load(archive, ms.Backend(backend))
    for _ in range(7):
        model.step(0.01)
        resumed.step(0.01)
        assert resumed.last_step.flow_resolved == model.last_step.flow_resolved
        pairs = zip(resumed.last_step.ports, model.last_step.ports, strict=False)
        assert all(math.isclose(a.pressure, b.pressure, rel_tol=1e-5) for a, b in pairs)
    assert np.allclose(resumed.positions(), model.positions(), atol=1e-5)
    if backend == ms.BackendKind.CPU:
        assert np.array_equal(resumed.positions(), model.positions())
