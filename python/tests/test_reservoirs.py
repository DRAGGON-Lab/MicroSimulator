"""Reservoirs of finite volume behind the ports of a layout."""

from __future__ import annotations

import math
from pathlib import Path

import microsimulator as ms
import pytest
from engine import simulation_of

_WIDTH = 20.0
_LENGTH = 40.0
_HEIGHT = 4.0
_SPEED = 30.0
_AREA = _WIDTH * _HEIGHT
_FLOW = _SPEED * _AREA
_DYE = ms.Signal("dye")


def _loop(
    reservoirs: list[ms.Reservoir],
    *,
    inlet: str | None = "tank",
    outlet: str | None = "tank",
    initial: float = 0.0,
    decay: float = 0.0,
) -> ms.Model:
    """A channel between a port that enters and one that leaves."""
    environment = ms.Environment(
        ms.Layout(
            boxes=[((0.0, 0.0, 0.0), (_WIDTH, _LENGTH, _HEIGHT))],
            size=(_WIDTH, _LENGTH),
            ports=[
                ms.Port(ms.GridFace.Y_LOWER, 0.0, _WIDTH, speed=_SPEED, reservoir=inlet),
                ms.Port(ms.GridFace.Y_UPPER, 0.0, _WIDTH, reservoir=outlet),
            ],
        )
    ).resolved_at((2.0, 2.0, 2.0))
    for reservoir in reservoirs:
        environment = environment.with_reservoir(reservoir)
    environment = environment.carrying(_DYE, ms.Medium(diffusion=20.0, initial=initial))
    strain = ms.Strain("sink")
    if decay > 0.0:
        strain = strain.degrades(_DYE, decay)
    builder = ms.Model.builder("loop").inside(environment).time_unit("s").without_mechanics()
    if decay > 0.0:
        founders = [
            ms.Founder(position=(x, 20.0, 2.0), length=2.0, fixed=True) for x in (5.0, 10.0, 15.0)
        ]
        builder = builder.inoculate(strain, founders)
    return builder.build()


def _device_amount(model: ms.Model) -> float:
    grid = simulation_of(model)._checkpoint().signal_grid  # pyright: ignore[reportPrivateUsage]
    assert grid is not None
    return math.fsum(simulation_of(model).signal_levels) * grid.spec.voxel_volume


def test_a_loop_through_a_reservoir_keeps_what_it_holds() -> None:
    volume = 4.0e4
    model = _loop([ms.Reservoir("tank", volume, initial={_DYE: 2.0})])
    total = 2.0 * volume
    for step in range(10_000):
        model.step(0.01)
        (levels,) = model.last_step.reservoirs
        held = levels[0] * volume + _device_amount(model)
        # What leaves the reservoir is in the device, and what leaves the
        # device is back in the reservoir.
        assert math.isclose(held, total, rel_tol=2.0e-5), step
    (levels,) = model.last_step.reservoirs
    # The dye spreads until the device holds the reservoir's concentration.
    assert levels[0] < 2.0
    device = _WIDTH * (_LENGTH + 4.0) * _HEIGHT
    assert math.isclose(levels[0], total / (volume + device), rel_tol=2.0e-2)


def test_a_feed_and_an_overflow_make_a_chemostat() -> None:
    # The reservoir feeds the device, which returns nothing to it: the feed
    # replaces what the port draws, and the reservoir comes to the feed's
    # concentration at the rate the feed turns its volume over.
    volume = 2.0e4
    tank = ms.Reservoir(
        "tank", volume, initial={_DYE: 0.0}, feed_flow=2.0 * _FLOW, feed={_DYE: 3.0}
    )
    model = _loop([tank], outlet=None)
    time = 0.0
    for _ in range(300):
        model.step(0.01)
        time += 0.01
        (levels,) = model.last_step.reservoirs
        expected = 3.0 * (1.0 - math.exp(-2.0 * _FLOW * time / volume))
        assert math.isclose(levels[0], expected, rel_tol=2.0e-2, abs_tol=2.0e-3)
    assert model.last_step.reservoirs[0][0] > 1.4


@pytest.mark.parametrize("steps", [40, 1_000])
def test_the_least_feed_washes_a_loop_out(steps: int) -> None:
    # What a slow feed of fresh liquid brings in runs over, and takes dye along.
    # In a short step that is little, and a solve still has to see it.
    volume = 4.0e3
    feed = 5.0e-5 * _FLOW
    model = _loop([ms.Reservoir("tank", volume, initial={_DYE: 1.0}, feed_flow=feed)], initial=1.0)
    start = volume + _device_amount(model)
    for _ in range(steps):
        model.step(20.0 / steps)
    (levels,) = model.last_step.reservoirs
    lost = start - levels[0] * volume - _device_amount(model)
    assert math.isclose(lost, feed * 20.0, rel_tol=0.05), lost / (feed * 20.0)


def test_cells_deplete_a_reservoir_they_recirculate_through() -> None:
    volume = 2.0e4
    model = _loop([ms.Reservoir("tank", volume, initial={_DYE: 1.0})], initial=1.0, decay=40.0)
    start = volume + _device_amount(model)
    for _ in range(300):
        model.step(0.01)
    (levels,) = model.last_step.reservoirs
    remaining = levels[0] * volume + _device_amount(model)
    assert remaining < 0.97 * start
    assert levels[0] < 1.0


def test_a_run_resumes_with_what_its_reservoirs_hold(tmp_path: Path) -> None:
    model = _loop([ms.Reservoir("tank", 2.0e4, initial={_DYE: 2.0})])
    for _ in range(40):
        model.step(0.01)
    archive = tmp_path / "loop.json"
    model.save(archive)
    resumed = ms.Model.load(archive)
    for _ in range(40):
        model.step(0.01)
        resumed.step(0.01)
    assert resumed.last_step.reservoirs == model.last_step.reservoirs
    assert simulation_of(resumed).signal_levels == simulation_of(model).signal_levels


def test_a_reservoir_is_checked_when_the_model_is_built() -> None:
    with pytest.raises(ValueError, match="positive volume"):
        ms.Environment().with_reservoir(ms.Reservoir("tank", 0.0))
    # A supply that nothing depletes is a port that states its media.
    with pytest.raises(ValueError, match="finite positive volume"):
        ms.Environment().with_reservoir(ms.Reservoir("tank", math.inf))
    with pytest.raises(ValueError, match="feed flow"):
        ms.Environment().with_reservoir(ms.Reservoir("tank", 1.0, feed_flow=-1.0))
    with pytest.raises(ValueError, match="does not hold"):
        _loop([], inlet="missing")
    # A reservoir that only feeds a port has nothing to make up what it gives.
    with pytest.raises(ValueError, match="draw more from a reservoir than they return"):
        _loop([ms.Reservoir("tank", 1.0e4)], outlet=None)
    # A refused step leaves the model where it was.
    small = _loop([ms.Reservoir("tank", 40.0, initial={_DYE: 1.0})])
    with pytest.raises(ValueError, match="half of what reservoir"):
        small.step(0.01)
    assert (small.time, small.completed_steps, small.last_step.reservoirs) == (0.0, 0, [])


def _side_port(volume: float) -> ms.Model:
    """A channel between two pressures, open along its side onto a reservoir that
    takes liquid upstream and gives as much back downstream."""
    environment = (
        ms.Environment(
            ms.Layout(
                boxes=[((0.0, 0.0, 0.0), (_WIDTH, _LENGTH, _HEIGHT))],
                size=(_WIDTH, _LENGTH),
                ports=[
                    ms.Port(ms.GridFace.Y_LOWER, 0.0, _WIDTH, pressure=1.0),
                    ms.Port(ms.GridFace.Y_UPPER, 0.0, _WIDTH, pressure=-1.0),
                    ms.Port(ms.GridFace.X_UPPER, 10.0, 30.0, speed=0.0, reservoir="tank"),
                ],
            )
        )
        .resolved_at((2.0, 2.0, 2.0))
        .with_reservoir(ms.Reservoir("tank", volume))
        .carrying(_DYE, ms.Medium(diffusion=1.0))
    )
    return ms.Model.builder("side").inside(environment).time_unit("s").build()


def test_a_step_is_limited_by_all_that_a_port_draws() -> None:
    # On balance no liquid crosses the port.
    _side_port(1.0e6).step(0.01)
    with pytest.raises(ValueError, match="half of what reservoir"):
        _side_port(10.0).step(0.01)


def test_a_step_is_limited_by_what_diffuses_out_of_a_reservoir_at_rest() -> None:
    environment = (
        ms.Environment(
            ms.Layout(
                boxes=[((0.0, 0.0, 0.0), (_WIDTH, _LENGTH, _HEIGHT))],
                size=(_WIDTH, _LENGTH),
                ports=[ms.Port(ms.GridFace.Y_LOWER, 0.0, _WIDTH, reservoir="tank")],
            )
        )
        .resolved_at((2.0, 2.0, 2.0))
        .with_reservoir(ms.Reservoir("tank", 1.0, initial={_DYE: 1.0}))
        .carrying(_DYE, ms.Medium(diffusion=20.0))
    )
    model = ms.Model.builder("rest").inside(environment).time_unit("s").build()
    with pytest.raises(ValueError, match="half of what reservoir"):
        model.step(0.01)


def _reporting_loop(backend: ms.BackendKind) -> ms.Model:
    inlet = ms.Port(
        ms.GridFace.Y_LOWER,
        0,
        _WIDTH,
        speed=5,
        schedule=ms.PortSchedule([0.005], [10]),
        reservoir="tank",
    )
    outlet = ms.Port(ms.GridFace.Y_UPPER, 0, _WIDTH, reservoir="tank")
    environment = (
        ms.Environment(
            ms.Layout(
                boxes=[((0, 0, 0), (_WIDTH, _LENGTH, _HEIGHT))],
                size=(_WIDTH, _LENGTH),
                ports=[inlet, outlet],
            )
        )
        .resolved_at((2, 2, 2))
        .with_reservoir(ms.Reservoir("tank", 1e4, initial={_DYE: 1}))
        .carrying(_DYE, ms.Medium(diffusion=5))
    )
    # The report leaves binary32 once the cell is longer than 2.012.
    strain = (
        ms.Strain("rod")
        .grows(0.25)
        .reports(ms.Species("report"), 1e38 * (283.4 * (ms.cell.length - 2)))
    )
    return (
        ms.Model.builder("loop")
        .on(ms.Backend(backend))
        .inside(environment)
        .time_unit("s")
        .inoculate(strain, [ms.Founder(position=(10, 20, 2), length=2, fixed=True)])
        .without_mechanics()
        .build()
    )


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_late_error_in_run_preserves_last_accepted_step(
    backend: ms.BackendKind, tmp_path: Path
) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    model = _reporting_loop(backend)
    clean = _reporting_loop(backend)
    clean.step(0.01)
    # Only the second assignment fails, after the new port speed, transport,
    # reservoir balance, simulation time and step counter have all advanced.
    with pytest.raises((ValueError, RuntimeError), match=r"not finite|non-finite"):
        model.run(steps=2, dt=0.01)
    assert model.completed_steps == 1
    for dt in (0, 0.002):
        if dt:
            model.step(dt)
            clean.step(dt)
        assert model.last_step.reservoirs == clean.last_step.reservoirs
        assert model.last_step.ports[0].mean_speed == clean.last_step.ports[0].mean_speed
        expected = clean.last_step.signals
        assert expected is not None
        for actual in (model.last_step.signals, simulation_of(model).last_signal_solve_report):
            assert actual is not None
            assert actual.boundary_amounts == expected.boundary_amounts
        clean.save(tmp_path / "clean.json")
        model.save(tmp_path / "retry.json")
        assert (tmp_path / "clean.json").read_bytes() == (tmp_path / "retry.json").read_bytes()
