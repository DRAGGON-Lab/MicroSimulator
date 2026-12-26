"""Cells that swim, tumble, and climb a gradient, against what is known of each."""

from __future__ import annotations

import math

import microsimulator as ms
import numpy as np
import pytest
from numpy.typing import NDArray

BACKENDS = [backend for backend in ms.BackendKind if ms.backend_available(backend)]

# Time in seconds, lengths in µm, forces in pN.
WATER = 1.0e-3
SPEED = 20.0


def _apart(count: int, gap: float = 1.0e3) -> list[tuple[float, float, float]]:
    """Places so far from each other that the cells at them never meet."""
    side = math.ceil(math.sqrt(count))
    return [(gap * (index // side), gap * (index % side), 0.0) for index in range(count)]


def _model(
    strain: ms.Strain,
    founders: list[ms.Founder],
    backend: ms.BackendKind = ms.BackendKind.CPU,
    environment: ms.Environment | ms.Chamber | None = None,
) -> ms.Model:
    device = environment or ms.Environment(ms.Chamber()).with_fluid(ms.Fluid(WATER))
    return (
        ms.Model.builder("swimmers")
        .on(ms.Backend(backend))
        .seed(3)
        .time_unit("s")
        .inside(device)
        .inoculate(strain, founders)
        .build()
    )


def _drag_along(length: float, radius: float) -> float:
    """The drag of water along the axis of the spheroid of a cell's length and width."""
    half = 0.5 * length + radius
    square = 1.0 - (radius / half) ** 2
    e = math.sqrt(square)
    span = math.log((1.0 + e) / (1.0 - e))
    shape = (8.0 / 3.0) * e**3 / ((1.0 + square) * span - 2.0 * e)
    return 6.0 * math.pi * WATER * half * shape


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_free_cell_swims_along_its_axis_and_exerts_no_force(backend: ms.BackendKind) -> None:
    axis = np.array([0.6, 0.0, 0.8])
    founder = ms.Founder(position=(0, 0, 0), direction=(0.6, 0.0, 0.8), length=2.0)
    model = _model(ms.Strain("swimmer").swims(SPEED), [founder], backend)
    for _ in range(10):
        model.step(0.1)
    np.testing.assert_allclose(model.positions()[0], SPEED * axis, rtol=1e-5, atol=1e-5)
    np.testing.assert_allclose(model.directions()[0], axis, rtol=1e-6, atol=1e-6)
    force = model.last_step.fluid_force
    thrust = _drag_along(2.0, 0.5) * SPEED
    assert math.hypot(force.x, force.y, force.z) < 1e-4 * thrust


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_wall_that_stops_a_cell_bears_its_thrust(backend: ms.BackendKind) -> None:
    wall = ms.PlaneConstraintInit()
    wall.point = ms.Vec3(5.0, 0.0, 0.0)
    wall.inward_normal = ms.Vec3(-1.0, 0.0, 0.0)
    chamber = ms.Environment(ms.Chamber(planes=[wall])).with_fluid(ms.Fluid(WATER))
    founder = ms.Founder(position=(0, 0, 0), length=2.0)
    model = _model(ms.Strain("swimmer").swims(SPEED), [founder], backend, chamber)
    for _ in range(10):
        model.step(0.1)
    # The cell's cap rests on the wall, and the fluid pushes it on.
    assert math.isclose(float(model.positions()[0][0]), 5.0 - 1.5, abs_tol=2e-3)
    thrust = _drag_along(2.0, 0.5) * SPEED
    # A substep places the cell to the accepted overlap, 0.001, and lets it swim no
    # farther than its radius, 0.5. The force is as exact as the ratio of the two.
    assert math.isclose(model.last_step.fluid_force.x, thrust, rel_tol=2e-3)


def test_cells_that_swim_at_each_other_do_not_pass_through() -> None:
    founders = [
        ms.Founder(position=(-3.0, 0, 0), direction=(1, 0, 0), length=2.0),
        ms.Founder(position=(3.0, 0, 0), direction=(-1, 0, 0), length=2.0),
    ]
    model = _model(ms.Strain("swimmer").swims(100.0), founders)
    for _ in range(5):
        model.step(0.1)
    first, second = model.positions()[:, 0]
    assert math.isclose(float(second - first), 3.0, abs_tol=5e-3)


def _spread(positions: NDArray[np.floating], starts: NDArray[np.floating]) -> float:
    return float(np.mean(np.sum((positions - starts) ** 2, axis=1)))


@pytest.mark.parametrize("planar", [False, True])
def test_runs_and_tumbles_spread_as_berg_gives(planar: bool) -> None:
    count, rate, dt = 3000, 1.0, 0.1
    strain = ms.Strain("swimmer").swims(SPEED)
    strain = strain.tumbles_in_plane(rate) if planar else strain.tumbles(rate)
    places = _apart(count)
    model = _model(strain, [ms.Founder(position=place, length=2.0) for place in places])
    starts = np.asarray(places)
    for steps in range(1, 151):
        model.step(dt)
        if steps in (5, 150):
            time = steps * dt
            # The square of v t at first and 6 D t in the end, where D is the square
            # of v over three times the rate.
            expected = 2 * SPEED**2 * (rate * time - 1 + math.exp(-rate * time)) / rate**2
            measured = _spread(model.positions(), starts)
            assert math.isclose(measured, expected, rel_tol=0.06)
    heights = np.abs(model.positions()[:, 2])
    assert (heights.max() < 1e-3) if planar else (heights.max() > SPEED)


def test_cells_that_remember_climb_a_gradient_at_the_predicted_speed() -> None:
    count, rate, gain, memory_time, dt = 4000, 1.0, 0.01, 2.0, 0.1
    # The concentration rises by one per µm along x, from none far behind the
    # cells, and a cell compares what it meets with a memory that follows it.
    memory = ms.Species("memory")
    behind = 1000.0
    ahead = ms.max(ms.cell.x + behind, 0.0) - memory
    strain = (
        ms.Strain("swimmer")
        .swims(SPEED)
        .tumbles(rate * (1.0 - gain * ahead))
        .expresses(memory, ahead / memory_time)
        .starting_with(memory, behind)
    )
    places = [(0.0, 50.0 * index, 0.0) for index in range(count)]
    turns = np.random.default_rng(1).normal(size=(count, 3))
    founders = [
        ms.Founder(
            position=place, direction=(float(turn[0]), float(turn[1]), float(turn[2])), length=2.0
        )
        for place, turn in zip(places, turns, strict=True)
    ]
    model = _model(strain, founders)
    # The mean of the cells' drift settles within a few memories and runs.
    settled, steps = 60, 400
    for _ in range(settled):
        model.step(dt)
    start = float(np.mean(model.positions()[:, 0]))
    for _ in range(steps):
        model.step(dt)
    drift = (float(np.mean(model.positions()[:, 0])) - start) / (steps * dt)
    # To first order in the gain.
    expected = gain * SPEED**2 / (3 * (rate + 1 / memory_time))
    assert math.isclose(drift, expected, rel_tol=0.2)


def _pressure_to_drive(strain: ms.Strain) -> float:
    """The pressure that drives a flow past a cell of the strain, resolved around it."""
    device = (
        ms.Layout(
            boxes=[((0, 0, 0), (40, 40, 16))],
            size=(40, 40),
            ports=[ms.Port(ms.GridFace.Y_LOWER, speed=1.0), ms.Port(ms.GridFace.Y_UPPER)],
            resolved_flow=True,
        )
        .resolved_at((4, 4, 4))
        .carrying(ms.Signal("nutrient"), ms.Medium(diffusion=10))
        .with_fluid(ms.Fluid(WATER))
    )
    model = (
        ms.Model.builder("stirring")
        .time_unit("s")
        .inside(device)
        .inoculate(strain, [ms.Founder(position=(20, 20, 8), direction=(0, 1, 0), length=2.0)])
        .resolving_flow_every(1)
        .build()
    )
    for _ in range(3):
        model.step(0.05)
    return model.last_step.ports[0].pressure


def test_free_swimmers_do_not_stir_a_resolved_flow() -> None:
    # A cell's thrust on the fluid cancels its drag, so the flow is that past
    # a cell that the fluid carries.
    carried = _pressure_to_drive(ms.Strain("carried"))
    assert math.isclose(
        _pressure_to_drive(ms.Strain("swimmer").swims(SPEED)), carried, rel_tol=1e-3
    )


def test_a_strain_that_swims_needs_mechanics() -> None:
    with pytest.raises(ms.ModelError, match="swims, and a model without mechanics"):
        ms.Model.builder("still").inoculate(
            ms.Strain("swimmer").swims(1.0), [ms.Founder()]
        ).without_mechanics().build()
