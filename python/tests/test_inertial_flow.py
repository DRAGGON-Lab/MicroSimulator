from __future__ import annotations

import cmath
import math

import numpy as np
import pytest
from microsimulator import (
    BackendKind,
    FlowDrag,
    FlowPort,
    FlowPortKind,
    FlowState,
    GridBoundaryKind,
    GridFace,
    GridFacePatch,
    GridShape,
    InertialFlowParameters,
    InertialFlowResult,
    ResolvedPortFlowParameters,
    SignalGridSpec,
    Simulation,
    Vec3,
    backend_available,
)
from numpy.typing import NDArray

Profile = NDArray[np.float64]


# A sheet of nx by ny square sites of side h whose four sides a port may open.
def _sheet(nx: int, ny: int, h: float) -> SignalGridSpec:
    spec = SignalGridSpec()
    shape = GridShape()
    shape.x, shape.y, shape.z = nx, ny, 1
    spec.shape, spec.signal_count = shape, 1
    spec.spacing = Vec3(h, h, h)
    spec.diffusion, spec.advection = [0.0], [Vec3()]
    for name in ("x_lower", "x_upper", "y_lower", "y_upper"):
        boundary = getattr(spec, name)
        boundary.kind = GridBoundaryKind.FIXED
        boundary.values = [0.0]
        setattr(spec, name, boundary)
    return spec


# The two ends of a channel along y, the lower held at `pressure` or carrying
# `speed`, and the upper held at zero.
def _ends(nx: int, *, pressure: float = 0.0, speed: float | None = None) -> list[FlowPort]:
    across = GridFacePatch((0, 0), (nx, 1))
    inlet = (
        FlowPort(GridFace.Y_LOWER, across, FlowPortKind.PRESSURE, pressure)
        if speed is None
        else FlowPort(GridFace.Y_LOWER, across, FlowPortKind.SPEED, speed)
    )
    return [inlet, FlowPort(GridFace.Y_UPPER, across, FlowPortKind.PRESSURE, 0.0)]


def _parameters(density: float, duration: float, time_step: float = 0.0) -> InertialFlowParameters:
    parameters = InertialFlowParameters()
    parameters.density = density
    parameters.viscosity = 1.0
    parameters.duration = duration
    parameters.time_step = time_step
    return parameters


def _along(result: InertialFlowResult, nx: int, ny: int) -> Profile:
    return np.asarray(result.field.y_faces, dtype=np.float64).reshape(nx, ny + 1)


@pytest.mark.parametrize("backend", list(BackendKind))
def test_a_fluid_without_density_takes_the_stokes_flow_in_one_step(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    spec = _sheet(8, 12, 0.5)
    obstacles = np.zeros((8, 12), dtype=np.uint8)
    obstacles[2:5, 5:7] = 1
    spec.obstacles = obstacles.ravel().tolist()
    ports = _ends(8, speed=2.0)
    simulation = Simulation(backend)
    stokes = simulation.solve_resolved_port_flow(spec, ports, [], ResolvedPortFlowParameters())
    advanced = simulation.advance_inertial_flow(spec, ports, FlowState(), _parameters(0.0, 1.0))
    assert advanced.report.steps == 1
    assert advanced.report.steady
    assert advanced.state.time == 1.0
    assert advanced.state.previous_velocity == []
    assert np.allclose(advanced.field.y_faces, stokes.field.y_faces, atol=2e-5)
    assert np.allclose(advanced.field.x_faces, stokes.field.x_faces, atol=2e-5)
    assert np.allclose(advanced.pressure, stokes.pressure, atol=2e-4 * max(stokes.pressure))
    assert math.isclose(advanced.ports[0].mean_speed, 2.0, rel_tol=1e-5)


# The largest error, as a fraction of the peak, in the flow a pressure drop
# starts from rest between plates one unit apart with unit kinematic
# viscosity, against the series solution at `duration`.
def _startup_error(backend: BackendKind, nx: int, time_step: float, duration: float = 0.1) -> float:
    ny, h = 6, 1 / nx
    spec = _sheet(nx, ny, h)
    result = Simulation(backend).advance_inertial_flow(
        spec, _ends(nx, pressure=1.0), FlowState(), _parameters(1.0, duration, time_step)
    )
    assert result.report.steps == round(duration / time_step)
    # A port holds its pressure one spacing beyond the site beside it.
    gradient = 1 / ((ny + 1) * h)
    x = (np.arange(nx) + 0.5) * h
    exact = gradient / 2 * x * (1 - x)
    for n in range(1, 400, 2):
        decay = math.exp(-((n * math.pi) ** 2) * duration)
        exact -= 4 * gradient / (math.pi * n) ** 3 * np.sin(n * math.pi * x) * decay
    return float(np.abs(_along(result, nx, ny)[:, ny // 2] - exact).max() / exact.max())


@pytest.mark.parametrize("backend", list(BackendKind))
def test_flow_starts_from_rest_as_the_series_solution(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    assert _startup_error(backend, 16, 0.01) < 0.008


def test_starting_flow_converges_at_second_order_in_space() -> None:
    coarse = _startup_error(BackendKind.CPU, 16, 0.0025)
    fine = _startup_error(BackendKind.CPU, 32, 0.0025)
    assert fine < 0.002
    assert coarse / fine > 3.5


def test_starting_flow_converges_at_second_order_in_time() -> None:
    nx, ny, duration = 8, 6, 0.08

    def centre(time_step: float) -> float:
        result = Simulation().advance_inertial_flow(
            _sheet(nx, ny, 1 / nx),
            _ends(nx, pressure=1.0),
            FlowState(),
            _parameters(1.0, duration, time_step),
        )
        return float(_along(result, nx, ny)[nx // 2, ny // 2])

    reference = centre(duration / 256)
    coarse = abs(centre(duration / 8) - reference)
    fine = abs(centre(duration / 16) - reference)
    assert coarse / fine > 3.2


def test_a_run_in_two_parts_matches_a_run_in_one() -> None:
    nx, ny = 8, 6
    spec = _sheet(nx, ny, 1 / nx)
    ports = _ends(nx, pressure=1.0)
    simulation = Simulation()
    half = _parameters(1.0, 0.04, 0.01)
    whole = simulation.advance_inertial_flow(spec, ports, FlowState(), _parameters(1.0, 0.08, 0.01))
    first = simulation.advance_inertial_flow(spec, ports, FlowState(), half)
    assert math.isclose(first.state.time, 0.04, rel_tol=1e-6)
    second = simulation.advance_inertial_flow(spec, ports, first.state, half)
    assert math.isclose(second.state.time, 0.08, rel_tol=1e-6)
    assert np.allclose(second.state.velocity, whole.state.velocity, rtol=0, atol=1e-7)


def test_developed_flow_keeps_its_profile_whatever_the_density() -> None:
    nx, ny = 12, 16
    spec = _sheet(nx, ny, 1 / nx)
    ports = _ends(nx, speed=3.0)
    simulation = Simulation()
    steady = simulation.advance_inertial_flow(spec, ports, FlowState(), _parameters(0.0, 1.0))
    # A Reynolds number of 60 on the gap: the momentum the flow carries is the
    # same through every section, so it changes nothing.
    carried = simulation.advance_inertial_flow(spec, ports, steady.state, _parameters(20.0, 0.5))
    assert carried.report.steps > 4
    assert np.allclose(carried.state.velocity, steady.state.velocity, atol=3e-4)
    assert math.isclose(carried.ports[0].mean_speed, 3.0, rel_tol=1e-5)
    profile = _along(carried, nx, ny)[:, ny // 2]
    x = (np.arange(nx) + 0.5) / nx
    assert np.allclose(profile, 18 * x * (1 - x), atol=0.04)


def test_oscillating_flow_between_plates_follows_the_womersley_solution() -> None:
    # Plates one unit apart, unit kinematic viscosity, and a pressure drop
    # that swings at a Womersley number of three.
    nx, ny = 16, 6
    h = 1 / nx
    spec = _sheet(nx, ny, h)
    frequency = 36.0
    period = 2 * math.pi / frequency
    steps = 80
    time_step = period / steps
    simulation = Simulation()
    state = FlowState()
    history: list[float] = []
    for step in range(5 * steps):
        pressure = math.cos(frequency * (step + 1) * time_step)
        result = simulation.advance_inertial_flow(
            spec, _ends(nx, pressure=pressure), state, _parameters(1.0, time_step, time_step)
        )
        state = result.state
        history.append(float(_along(result, nx, ny)[nx // 2, ny // 2]))
    gradient = 1 / ((ny + 1) * h)
    root = cmath.sqrt(1j * frequency)
    centre = (nx // 2 + 0.5) * h
    response = (
        gradient / (1j * frequency) * (1 - cmath.cosh(root * (centre - 0.5)) / cmath.cosh(root / 2))
    )
    times = (np.arange(4 * steps, 5 * steps) + 1) * time_step
    last = np.asarray(history[4 * steps :])
    # The response at the driving frequency, by projection over one period.
    measured = 2 * np.mean(last * np.exp(-1j * frequency * times))
    assert math.isclose(abs(measured), abs(response), rel_tol=0.01)
    assert abs(cmath.phase(measured / response)) < math.radians(1.0)


# A square cavity of unit side whose lid slides at unit speed, at a Reynolds
# number of 100, run until steady. The lid stands half a spacing above the
# top row, where a force on that row's faces holds the fluid to its speed. One
# open face holds the pressure and can carry no flow. Returns the least
# velocity along the lid on the vertical centreline, and the greatest and
# least across it on the horizontal one.
def _cavity(backend: BackendKind, n: int, duration: float) -> tuple[float, float, float, int]:
    h = 1 / n
    spec = _sheet(n, n, h)
    ports = [FlowPort(GridFace.Y_LOWER, GridFacePatch((0, 0), (1, 1)), FlowPortKind.PRESSURE, 0.0)]
    parameters = _parameters(100.0, duration, 0.5 * h)
    parameters.steady_tolerance = 1e-4
    force = np.zeros((n, n, 3))
    force[:, n - 1, 0] = 2 / h**2
    lid = FlowDrag()
    lid.source = [(float(x), float(y), float(z)) for x, y, z in force.reshape(-1, 3)]
    parameters.cells = lid
    result = Simulation(backend).advance_inertial_flow(spec, ports, FlowState(), parameters)
    assert abs(result.ports[0].flux) < 1e-6
    along = np.asarray(result.field.x_faces, dtype=np.float64).reshape(n + 1, n)[n // 2]
    across = np.asarray(result.field.y_faces, dtype=np.float64).reshape(n, n + 1)[:, n // 2]
    return float(along.min()), float(across.max()), float(across.min()), result.report.steps


def test_a_lid_driven_cavity_matches_the_spectral_benchmark() -> None:
    # Botella and Peyret (1998), Reynolds number 100.
    exact = (-0.2140424, 0.1795728, -0.2538030)
    coarse = _cavity(BackendKind.CPU, 16, 80.0)
    fine = _cavity(BackendKind.CPU, 32, 80.0)
    for value, reference in zip(fine[:3], exact, strict=True):
        assert math.isclose(value, reference, rel_tol=0.03)
    coarse_error = max(abs(a - b) for a, b in zip(coarse[:3], exact, strict=True))
    fine_error = max(abs(a - b) for a, b in zip(fine[:3], exact, strict=True))
    assert coarse_error / fine_error > 3


@pytest.mark.parametrize("backend", list(BackendKind))
def test_a_backend_carries_momentum_as_the_cpu_does(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    # Eight steps of the cavity, while the flow under the lid still turns.
    n = 16
    reference = _cavity(BackendKind.CPU, n, 8 * 0.5 / n)
    measured = _cavity(backend, n, 8 * 0.5 / n)
    assert measured[3] == reference[3] == 8
    assert np.allclose(measured[:3], reference[:3], rtol=0, atol=2e-5)


def test_ports_that_drive_nothing_are_accepted_only_when_something_else_does() -> None:
    spec = _sheet(4, 4, 1.0)
    ports = [FlowPort(GridFace.Y_LOWER, GridFacePatch((0, 0), (1, 1)), FlowPortKind.PRESSURE, 0.0)]
    with pytest.raises(ValueError, match="nothing flows"):
        Simulation().advance_inertial_flow(spec, ports, FlowState(), _parameters(1.0, 1.0))
    wrong = FlowState()
    wrong.velocity = [0.0]
    with pytest.raises(ValueError, match="one velocity per grid face"):
        Simulation().advance_inertial_flow(spec, ports, wrong, _parameters(1.0, 1.0))
    wrong_values = (("density", -1.0), ("duration", 0.0), ("courant", 0.0), ("time_step", -1.0))
    for name, value in wrong_values:
        parameters = _parameters(1.0, 1.0)
        setattr(parameters, name, value)
        with pytest.raises(ValueError):
            parameters.validate()
