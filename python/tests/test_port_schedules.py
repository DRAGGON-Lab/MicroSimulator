"""Ports whose speed or pressure changes over model time."""

from __future__ import annotations

import math
from pathlib import Path

import microsimulator as ms
import pytest
from engine import simulation_of

_WIDTH = 20.0
_LENGTH = 40.0
_HEIGHT = 4.0


def _velocity(model: ms.Model) -> list[float]:
    grid = simulation_of(model)._checkpoint().signal_grid  # pyright: ignore[reportPrivateUsage]
    assert grid is not None
    field = grid.spec.velocity_field
    assert field is not None
    return [*field.x_faces, *field.y_faces, *field.z_faces]


def _junction(
    first: ms.Port, second: ms.Port, *, resolved: bool = False, feedback: bool = False
) -> ms.Model:
    """Two inlets on one face, a wall between them, each with its own dye, and an outlet."""
    dye = ms.Signal("dye")
    environment = (
        ms.Environment(
            ms.Layout(
                boxes=[((0.0, 0.0, 0.0), (_WIDTH, _LENGTH, _HEIGHT))],
                size=(_WIDTH, _LENGTH),
                ports=[first, second, ms.Port(ms.GridFace.Y_UPPER, 0.0, _WIDTH)],
                resolved_flow=resolved,
            )
        )
        .carrying(dye, ms.Medium(diffusion=5.0))
        .resolved_at((2.0, 2.0, 2.0))
    )
    builder = ms.Model.builder("junction").inside(environment).time_unit("s")
    if feedback:
        strain = ms.Strain("cell").with_radius(0.4)
        founders = [ms.Founder(position=(x, 20.0, 2.0), length=1.2, fixed=True) for x in (6, 14)]
        builder = (
            builder.inoculate(strain, founders)
            .mechanics(ms.Mechanics())
            .resolving_flow_every(3, ms.FlowFeedback(hindrance=0.0))
        )
    else:
        builder = builder.without_mechanics()
    return builder.build()


def _inlet(low: float, speed: float, schedule: ms.PortSchedule | None = None) -> ms.Port:
    dye = ms.Signal("dye")
    return ms.Port(
        ms.GridFace.Y_LOWER,
        low,
        low + 0.4 * _WIDTH,
        speed=speed,
        schedule=schedule if schedule is not None else ms.PortSchedule(),
        media={dye: 1.0 if low == 0.0 else 0.0},
    )


def _advance(model: ms.Model, until: float, dt: float = 0.01) -> None:
    while model.time < until - 1.0e-9:
        model.step(dt)


@pytest.mark.parametrize("resolved", [False, True])
def test_a_schedule_gives_the_flow_a_fresh_solve_of_its_values_gives(resolved: bool) -> None:
    switched = _junction(
        _inlet(0.0, 40.0, ms.PortSchedule([0.05, 0.15], [10.0, 25.0])),
        _inlet(12.0, 10.0, ms.PortSchedule([0.05], [40.0])),
        resolved=resolved,
    )
    for until, speeds in ((0.04, (40.0, 10.0)), (0.1, (10.0, 40.0)), (0.2, (25.0, 40.0))):
        _advance(switched, until)
        fresh = _junction(_inlet(0.0, speeds[0]), _inlet(12.0, speeds[1]), resolved=resolved)
        fresh.step(0.01)
        ports = switched.last_step.ports
        for port, stated, expected in zip(ports, speeds, fresh.last_step.ports, strict=False):
            assert math.isclose(port.mean_speed, stated, rel_tol=1.0e-4)
            assert math.isclose(port.pressure, expected.pressure, rel_tol=2.0e-4, abs_tol=1.0e-6)
        # What enters leaves.
        assert abs(sum(port.flux for port in ports)) < 1.0e-4 * abs(ports[0].flux)
        scale = max(abs(value) for value in _velocity(fresh))
        assert all(
            abs(left - right) <= 2.0e-4 * scale
            for left, right in zip(_velocity(switched), _velocity(fresh), strict=True)
        )


def test_a_ramp_carries_the_flow_between_its_values_and_keeps_volume() -> None:
    ramped = _junction(
        _inlet(0.0, 0.0, ms.PortSchedule([0.0, 0.2], [0.0, 40.0], ramp=True)),
        _inlet(12.0, 20.0),
    )
    previous = -1.0
    for _ in range(25):
        ramped.step(0.01)
        ports = ramped.last_step.ports
        expected = min(ramped.time - 0.01, 0.2) / 0.2 * 40.0
        assert math.isclose(ports[0].mean_speed, expected, rel_tol=1.0e-4, abs_tol=1.0e-4)
        assert math.isclose(ports[1].mean_speed, 20.0, rel_tol=1.0e-4)
        assert abs(sum(port.flux for port in ports)) < 1.0e-4 * abs(ports[1].flux)
        assert ports[0].mean_speed >= previous
        previous = ports[0].mean_speed
    assert math.isclose(previous, 40.0, rel_tol=1.0e-4)


def test_a_port_that_reverses_carries_the_media_of_the_way_it_flows() -> None:
    dye = ms.Signal("dye")
    # A pressure port beside a speed inlet: it lets fluid out while it is held
    # low, and draws its own medium in once it is held above the device.
    reversing = ms.Port(
        ms.GridFace.Y_LOWER,
        12.0,
        20.0,
        pressure=0.0,
        schedule=ms.PortSchedule([0.2], [20.0]),
        media={dye: 4.0},
    )
    model = _junction(_inlet(0.0, 30.0), reversing)
    _advance(model, 0.15)
    before = model.last_step.ports[1].flux
    assert before < 0.0
    low = max(simulation_of(model).signal_levels)
    # The inlet's dye is 1 and nothing brings in more.
    assert low <= 1.0 + 1.0e-5
    _advance(model, 0.6)
    assert model.last_step.ports[1].flux > 0.0
    assert math.isclose(model.last_step.ports[1].pressure, 20.0, rel_tol=1.0e-6)
    # The port's own medium now enters.
    assert max(simulation_of(model).signal_levels) > 2.0


@pytest.mark.parametrize(
    ("speed", "schedule", "enters"),
    [
        (0.0, ms.PortSchedule(), False),
        (0.0, ms.PortSchedule([0.2], [30.0]), False),
        (30.0, ms.PortSchedule([0.05], [0.0]), True),
        (30.0, ms.PortSchedule(), True),
    ],
)
def test_the_inlet_medium_enters_where_a_speed_runs_inward(
    speed: float, schedule: ms.PortSchedule, enters: bool
) -> None:
    dye = ms.Signal("dye")
    device = ms.Layout(
        boxes=[((0.0, 0.0, 0.0), (_WIDTH, _LENGTH, _HEIGHT))],
        size=(_WIDTH, _LENGTH),
        ports=[
            ms.Port(ms.GridFace.Y_LOWER, 0.0, _WIDTH, speed=speed, schedule=schedule),
            ms.Port(ms.GridFace.Y_UPPER, 0.0, _WIDTH),
        ],
    )
    environment = (
        ms.Environment(device)
        .carrying(dye, ms.Medium(diffusion=5.0, inlet=1.0))
        .resolved_at((2.0, 2.0, 2.0))
    )
    model = (
        ms.Model.builder("inlet").inside(environment).time_unit("s").without_mechanics().build()
    )
    _advance(model, 0.04)
    assert (max(simulation_of(model).signal_levels) > 0.0) is enters


def test_the_medium_outside_a_pressure_port_changes_gradually_as_its_flow_turns() -> None:
    dye = ms.Signal("dye")
    entire = 1.0 / 60.0  # the mean speed, in µm/s, from which only the inlet medium enters

    def outside(pressure: float) -> tuple[float, float]:
        device = ms.Layout(
            boxes=[((0.0, 0.0, 0.0), (_WIDTH, _LENGTH, _HEIGHT))],
            size=(_WIDTH, _LENGTH),
            ports=[
                ms.Port(ms.GridFace.Y_LOWER, 0.0, _WIDTH, pressure=pressure),
                ms.Port(ms.GridFace.Y_UPPER, 0.0, _WIDTH),
            ],
        )
        environment = (
            ms.Environment(device)
            .carrying(dye, ms.Medium(diffusion=5.0, inlet=5.0, outlet=1.0))
            .resolved_at((2.0, 2.0, 2.0))
        )
        builder = ms.Model.builder("turning").inside(environment).time_unit("s")
        model = builder.without_mechanics().build()
        model.step(0.01)
        grid = simulation_of(model)._checkpoint().signal_grid  # pyright: ignore[reportPrivateUsage]
        assert grid is not None
        (patch,) = grid.spec.y_lower.patches
        return model.last_step.ports[0].mean_speed, patch.values[0]

    speed_per_pressure = outside(1.0)[0]
    for share, expected in [(-1.0, 1.0), (0.01, 1.04), (0.25, 2.0), (0.5, 3.0), (2.0, 5.0)]:
        speed, value = outside(share * entire / speed_per_pressure)
        assert math.isclose(speed, share * entire, rel_tol=1.0e-3, abs_tol=1.0e-9)
        assert math.isclose(value, expected, rel_tol=1.0e-3)


def test_the_medium_outside_a_pressure_port_follows_the_flow_that_cells_hold_back() -> None:
    dye = ms.Signal("dye")
    entire = 1.0 / 60.0  # the mean speed, in µm/s, from which only the inlet medium enters
    device = ms.Layout(
        boxes=[((0.0, 0.0, 0.0), (_WIDTH, _LENGTH, _HEIGHT))],
        size=(_WIDTH, _LENGTH),
        ports=[
            ms.Port(ms.GridFace.Y_LOWER, 0.0, _WIDTH, pressure=5.0e-4),
            ms.Port(ms.GridFace.Y_UPPER, 0.0, _WIDTH),
        ],
    )
    environment = (
        ms.Environment(device)
        .carrying(dye, ms.Medium(diffusion=5.0, inlet=5.0, outlet=1.0))
        .resolved_at((2.0, 2.0, 2.0))
    )
    founders = [
        ms.Founder(position=(x, y, 2.0), length=2.0, fixed=True)
        for x in range(2, 20, 4)
        for y in range(10, 32, 4)
    ]
    model = (
        ms.Model.builder("held-back")
        .inside(environment)
        .time_unit("s")
        .inoculate(ms.Strain("cell").with_radius(0.8), founders)
        .mechanics(ms.Mechanics())
        .resolving_flow_every(1, ms.FlowFeedback(hindrance=0.0))
        .build()
    )

    def outside() -> float:
        grid = simulation_of(model)._checkpoint().signal_grid  # pyright: ignore[reportPrivateUsage]
        assert grid is not None
        return grid.spec.y_lower.patches[0].values[0]

    model.step(0.01)
    free = outside()
    speed = model.last_step.ports[0].mean_speed
    assert 0.0 < speed < 0.9 * entire
    model.step(0.01)
    assert outside() < 0.9 * free
    assert math.isclose(outside(), 1.0 + 4.0 * speed / entire, rel_tol=1.0e-4)


def test_a_run_resumes_in_the_middle_of_a_schedule(tmp_path: Path) -> None:
    def build() -> ms.Model:
        return _junction(
            _inlet(0.0, 40.0, ms.PortSchedule([0.05, 0.15], [10.0, 25.0])),
            _inlet(12.0, 10.0, ms.PortSchedule([0.1], [40.0])),
        )

    model = build()
    _advance(model, 0.08)
    archive = tmp_path / "junction.json"
    model.save(archive)
    resumed = ms.Model.load(archive)
    for _ in range(12):
        model.step(0.01)
        resumed.step(0.01)
    assert _velocity(resumed) == _velocity(model)
    assert simulation_of(resumed).signal_levels == simulation_of(model).signal_levels
    assert [port.mean_speed for port in resumed.last_step.ports] == [
        port.mean_speed for port in model.last_step.ports
    ]


@pytest.mark.parametrize("resolved", [False, True])
def test_a_run_resumes_as_a_schedule_returns_to_its_first_value(
    resolved: bool, tmp_path: Path
) -> None:
    # The first inlet slows and then returns to the speed it started with,
    # at the very step a run is saved before.
    dt = 1.0 / 128.0
    model = _junction(
        _inlet(0.0, 40.0, ms.PortSchedule([8 * dt, 16 * dt], [10.0, 40.0])),
        _inlet(12.0, 10.0),
        resolved=resolved,
    )
    for _ in range(16):
        model.step(dt)
    assert math.isclose(model.last_step.ports[0].mean_speed, 10.0, rel_tol=1.0e-4)
    path = tmp_path / "returning.json"
    model.save(path)
    resumed = ms.Model.load(path)
    for _ in range(2):
        model.step(dt)
        resumed.step(dt)
        assert math.isclose(model.last_step.ports[0].mean_speed, 40.0, rel_tol=1.0e-4)
        assert _velocity(resumed) == _velocity(model)


def test_a_resumed_run_reports_what_its_ports_carry(tmp_path: Path) -> None:
    model = _junction(_inlet(0.0, 40.0), _inlet(12.0, 10.0))
    for _ in range(3):
        model.step(0.01)
    path = tmp_path / "steady.json"
    model.save(path)
    resumed = ms.Model.load(path)
    model.step(0.01)
    resumed.step(0.01)
    carried = [(port.pressure, port.flux, port.mean_speed) for port in model.last_step.ports]
    assert len(carried) == 3
    assert [
        (port.pressure, port.flux, port.mean_speed) for port in resumed.last_step.ports
    ] == carried


def test_a_coupled_run_resumes_in_the_middle_of_a_schedule(tmp_path: Path) -> None:
    first = _inlet(0.0, 20.0, ms.PortSchedule([0.02, 0.07], [60.0, 10.0]))
    model = _junction(first, _inlet(12.0, 20.0), feedback=True)
    _advance(model, 0.04)
    archive = tmp_path / "coupled.json"
    model.save(archive)
    resumed = ms.Model.load(archive)
    for _ in range(8):
        model.step(0.01)
        resumed.step(0.01)
        assert _velocity(resumed) == _velocity(model)


def test_pressure_ports_stop_and_start_a_flow() -> None:
    schedule = ms.PortSchedule([0.05, 0.1], [0.0, 2.0])
    layout = ms.Layout(
        boxes=[((0.0, 0.0, 0.0), (_WIDTH, _LENGTH, _HEIGHT))],
        size=(_WIDTH, _LENGTH),
        ports=[
            ms.Port(ms.GridFace.Y_LOWER, 0.0, _WIDTH, pressure=1.0, schedule=schedule),
            ms.Port(ms.GridFace.Y_UPPER, 0.0, _WIDTH),
        ],
    )
    environment = (
        ms.Environment(layout)
        .carrying(ms.Signal("dye"), ms.Medium(diffusion=400.0))
        .resolved_at((2.0, 2.0, 2.0))
    )
    model = ms.Model.builder("valve").inside(environment).time_unit("s").without_mechanics().build()
    model.step(0.01)
    driven = model.last_step.ports[0].flux
    _advance(model, 0.08)
    assert driven > 0.0 and model.last_step.ports[0].flux == 0.0
    assert all(value == 0.0 for value in _velocity(model))
    _advance(model, 0.15)
    assert math.isclose(model.last_step.ports[0].flux, 2.0 * driven, rel_tol=1.0e-4)


def test_cells_that_resist_the_flow_keep_resisting_as_its_ports_change() -> None:
    model = _junction(
        _inlet(0.0, 20.0, ms.PortSchedule([0.1], [60.0])),
        _inlet(12.0, 20.0, ms.PortSchedule([0.1], [60.0])),
        feedback=True,
    )
    _advance(model, 0.09)
    slow = model.last_step.fluid_force.y
    _advance(model, 0.3)
    fast = model.last_step
    # Three times the flow drags three times as hard on the fixed cells, and
    # the fluid receives the opposite of that force.
    assert math.isclose(fast.fluid_force.y, 3.0 * slow, rel_tol=1.0e-2)
    assert fast.flow_coupling_residual < 1.0e-4


def test_a_schedule_needs_one_finite_value_for_each_increasing_time() -> None:
    with pytest.raises(ValueError, match="one value per time"):
        ms.PortSchedule([0.1, 0.2], [1.0])
    with pytest.raises(ValueError, match="strictly increasing"):
        ms.PortSchedule([0.2, 0.1], [1.0, 2.0])
    with pytest.raises(ValueError, match="finite"):
        ms.PortSchedule([0.1], [float("nan")])
