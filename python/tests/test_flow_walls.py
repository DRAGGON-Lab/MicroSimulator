"""Walls that stand between the sites of a grid, where the grid states its distance from them."""

from __future__ import annotations

import math

import microsimulator as ms
import numpy as np
import pytest
from flow_reference import (
    channel_ends,
    conductance_error,
    duct_grid,
    inertial_parameters,
    inertial_sheet,
    offset_channel,
    pillar_pressure_drop,
    round_pillar,
    round_pipe,
    solve_along_y,
    stated_walls,
)
from microsimulator import (
    BackendKind,
    FlowState,
    ResolvedPortFlowParameters,
    Simulation,
    backend_available,
)
from native_flow import solve_port_stokes_field

_CPU = Simulation()


def test_a_channel_whose_walls_fall_between_sites_converges_at_second_order() -> None:
    errors = [conductance_error(_CPU, offset_channel(n)) for n in (8, 16, 32)]
    assert errors[2] < 4.0e-3
    assert errors[0] / errors[1] > 3.0
    assert errors[1] / errors[2] > 3.0
    # Walls that follow the faces between sites are a channel of another width.
    assert conductance_error(_CPU, offset_channel(32), stated=False) > 10.0 * errors[2]


def test_a_round_pipe_carries_what_hagen_and_poiseuille_give_it() -> None:
    coarse = conductance_error(_CPU, round_pipe(16))
    fine = conductance_error(_CPU, round_pipe(32))
    assert fine < 6.0e-3
    assert coarse / fine > 3.0
    assert conductance_error(_CPU, round_pipe(32), stated=False) > 2.0 * fine


def test_the_pressure_lost_past_a_round_pillar_converges_at_second_order() -> None:
    reference = pillar_pressure_drop(_CPU, 128)
    errors = [abs(pillar_pressure_drop(_CPU, n) / reference - 1.0) for n in (16, 32, 64)]
    assert errors[2] < 5.0e-3
    assert errors[0] / errors[1] > 3.0
    assert errors[1] / errors[2] > 3.0


@pytest.mark.parametrize("backend", [BackendKind.METAL, BackendKind.CUDA])
def test_every_backend_places_walls_where_the_grid_states_them(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    spec, distance = round_pillar(32)
    stated_walls(spec, distance)
    expected = solve_along_y(_CPU, spec)
    actual = solve_along_y(Simulation(backend), spec)
    scale = float(np.max(np.abs(expected.field.y_faces)))
    for name in ("x_faces", "y_faces"):
        difference = np.asarray(getattr(actual.field, name)) - np.asarray(
            getattr(expected.field, name)
        )
        assert float(np.max(np.abs(difference))) < 1.0e-4 * scale
    assert actual.report.divergence_rms < 2.0e-5


@pytest.mark.parametrize("backend", list(BackendKind))
def test_the_wall_of_a_round_pipe_bears_the_shear_of_its_flow(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    n = 32
    radius = 0.41
    spec, distance, _ = round_pipe(n)
    simulation = Simulation(backend)
    result = solve_along_y(simulation, stated_walls(spec, distance))
    spec.velocity_field = result.field
    shear = np.asarray(simulation.wall_shear_stress(spec, 1.0)).reshape(n, 6, n)[:, 3, :]
    volume = float(np.asarray(result.field.y_faces).reshape(n, 7, n)[:, 3, :].sum()) / n**2
    # A pipe carrying the volume Q bears 4 viscosity Q / (pi R^3) at its wall.
    exact = 4.0 * volume / (math.pi * radius**3)
    fluid = distance[:, 3, :] > 0.0
    solid = ~fluid
    beside = fluid & (
        np.roll(solid, 1, 0) | np.roll(solid, -1, 0) | np.roll(solid, 1, 1) | np.roll(solid, -1, 1)
    )
    assert abs(float(shear[beside].mean()) / exact - 1.0) < 0.05
    assert float(shear[beside].max()) / exact < 1.06
    assert float(shear[~beside].max()) == 0.0


def test_walls_stated_half_a_spacing_away_are_the_walls_between_sites() -> None:
    n = 16
    x = (np.arange(n) + 0.5) / n
    # Walls on the faces a quarter and three quarters of the way across.
    distance = np.minimum(x - 0.25, 0.75 - x)[:, None, None] * np.ones((n, 6, 1))
    spec = duct_grid(n, 6, 1, (1.0 / n, 0.25, 1.0))
    between = solve_along_y(_CPU, stated_walls(spec, distance, stated=False))
    stated = solve_along_y(_CPU, stated_walls(spec, distance))
    assert np.allclose(stated.field.y_faces, between.field.y_faces, rtol=1.0e-5, atol=1.0e-6)
    assert np.allclose(stated.pressure, between.pressure, rtol=1.0e-4, atol=1.0e-5)


def test_ports_carry_equal_volumes_past_a_stated_wall() -> None:
    n = 24
    spec, distance = round_pillar(n)
    stated_walls(spec, distance)

    result = solve_port_stokes_field(spec, channel_ends(n, pressure=1.0))
    inlet, outlet = result.ports
    assert inlet.flux > 0.0
    assert math.isclose(inlet.flux, -outlet.flux, rel_tol=1.0e-4)
    # The field holds what each face carries, so every plane across the
    # channel carries the same volume.
    carried = np.asarray(result.field.y_faces).reshape(n, 2 * n + 1).sum(axis=0)
    assert float(np.ptp(carried)) < 1.0e-4 * float(carried.mean())
    assert result.report.divergence_rms < 1.0e-4 * float(np.max(result.field.y_faces))


@pytest.mark.parametrize("backend", list(BackendKind))
def test_a_fluid_without_density_takes_the_stokes_flow_past_a_stated_wall(
    backend: BackendKind,
) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    spec = inertial_sheet(12, 16, 0.5)
    x = (np.arange(12) + 0.5) * 0.5
    y = (np.arange(16) + 0.5) * 0.5
    stated_walls(spec, (np.hypot(x[:, None] - 2.9, y[None, :] - 4.1) - 1.3)[:, :, None])
    ports = channel_ends(12, speed=2.0)
    simulation = Simulation(backend)
    stokes = simulation.solve_resolved_port_flow(spec, ports, [], ResolvedPortFlowParameters())
    advanced = simulation.advance_inertial_flow(
        spec, ports, FlowState(), inertial_parameters(0.0, 1.0)
    )
    assert np.allclose(advanced.field.y_faces, stokes.field.y_faces, atol=2e-5)
    assert np.allclose(advanced.field.x_faces, stokes.field.x_faces, atol=2e-5)
    # A fluid with little density that starts from that flow stays on it, and
    # the state it keeps is the field the grid carries.
    carried = simulation.advance_inertial_flow(
        spec, ports, advanced.state, inertial_parameters(1.0e-5, 0.2, 0.05)
    )
    assert carried.report.steps == 4
    assert np.allclose(carried.state.velocity, advanced.state.velocity, atol=3e-5)
    assert carried.state.velocity[: len(carried.field.x_faces)] == carried.field.x_faces


def test_a_grid_states_a_positive_distance_at_its_fluid_sites_and_at_no_others() -> None:
    spec = duct_grid(4, 4, 1, (0.25, 0.25, 1.0))
    spec.wall_distance = [0.1] * 15
    with pytest.raises(ValueError, match="wall distance must cover every site"):
        spec.validate()
    spec.wall_distance = [0.1] * 15 + [float("nan")]
    with pytest.raises(ValueError, match="wall distance must be finite"):
        spec.validate()
    spec.wall_distance = [0.1] * 15 + [-0.1]
    with pytest.raises(ValueError, match="positive at fluid sites"):
        spec.validate()
    spec.obstacles = [0] * 15 + [1]
    spec.validate()
    spec.wall_distance = [0.1] * 16
    with pytest.raises(ValueError, match="positive at fluid sites"):
        spec.validate()


def _duct_conductance(width: float, height: float) -> float:
    """The volume a rectangular duct carries per unit pressure gradient at unit viscosity."""
    long, short = max(width, height), min(width, height)
    series = sum(
        math.tanh(k * math.pi * long / (2.0 * short)) / k**5 for k in range(1, 200, 2)
    )
    return long * short**3 / 12.0 * (1.0 - 192.0 * short / (math.pi**5 * long) * series)


def _layout_pressure(width: float) -> float:
    """The inlet pressure of a channel of one width drawn off the lattice of a layout."""
    low = 6.3
    environment = (
        ms.Environment(
            ms.Layout(
                boxes=[((low, 0.0, 0.0), (low + width, 40.0, 30.0))],
                size=(20.0, 40.0),
                ports=[
                    ms.LayoutPort(ms.GridFace.Y_LOWER, low, low + width, speed=30.0),
                    ms.LayoutPort(ms.GridFace.Y_UPPER, low, low + width),
                ],
                resolved_flow=True,
            )
        )
        .carrying(ms.Signal("dye"))
        .resolved_at((1.0, 1.0, 1.0))
    )
    model = (
        ms.Model.builder("channel").inside(environment).without_mechanics().time_unit("s").build()
    )
    model.step(0.01)
    return float(model.last_step.ports[0].pressure)


def test_a_layout_channel_resists_by_the_width_it_is_drawn_with() -> None:
    # Three widths that cover the same seven sites, and so carry the same
    # volume at one speed.
    whole = _layout_pressure(7.0)
    for width in (6.8, 6.4):
        exact = _duct_conductance(7.0, 30.0) / _duct_conductance(width, 30.0)
        assert math.isclose(_layout_pressure(width) / whole, exact, rel_tol=0.02)


def test_a_layout_states_the_distance_to_the_ends_of_a_narrow_port() -> None:
    # A port from 5 to 15 on a channel 20 wide and 8 tall, with sites 2 apart.
    environment = (
        ms.Environment(
            ms.Layout(
                boxes=[((0.0, 0.0, 0.0), (20.0, 40.0, 8.0))],
                size=(20.0, 40.0),
                ports=[
                    ms.LayoutPort(ms.GridFace.Y_LOWER, 5.0, 15.0, speed=10.0),
                    ms.LayoutPort(ms.GridFace.Y_UPPER, 0.0, 20.0),
                ],
                resolved_flow=True,
            )
        )
        .carrying(ms.Signal("dye"))
        .resolved_at((2.0, 2.0, 2.0))
    )
    model = ms.Model.builder("narrow").inside(environment).without_mechanics().build()
    checkpoint = model.simulation._checkpoint()
    assert checkpoint.signal_grid is not None
    spec = checkpoint.signal_grid.spec
    distance = np.asarray(spec.wall_distance).reshape(spec.shape.x, spec.shape.y, spec.shape.z)
    # Site centers along x stand at -1, 1, 3, and so on, and those along y
    # start at -1, in the layer of sites the port opens through. Halfway up
    # the channel, the fluid of that layer ends at the ends of the port, and
    # one layer in it is as wide as the box, with the window's edge a wall
    # beside every site the port does not open onto.
    middle = spec.shape.z // 2
    assert distance[:, 0, middle].tolist() == [-6, -1, -1, 0, 2, 3, 3, 2, 0, -1, -1, -6]
    assert distance[:, 1, middle].tolist() == [-1, 1, 1, 1, 3, 3, 3, 3, 1, 1, 1, -1]
