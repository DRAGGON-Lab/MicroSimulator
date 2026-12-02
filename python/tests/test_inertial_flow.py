from __future__ import annotations

import cmath
import math

import numpy as np
import pytest
from flow_reference import (
    CAVITY_EXTREMA_RE_100,
    cavity_extrema,
    channel_ends,
    inertial_parameters,
    inertial_sheet,
    startup_error,
    velocity_along,
    womersley_response,
)
from microsimulator import (
    BackendKind,
    FlowPort,
    FlowPortKind,
    FlowState,
    GridFace,
    GridFacePatch,
    ResolvedPortFlowParameters,
    Simulation,
    backend_available,
)


@pytest.mark.parametrize("backend", list(BackendKind))
def test_a_fluid_without_density_takes_the_stokes_flow_in_one_step(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    spec = inertial_sheet(8, 12, 0.5)
    obstacles = np.zeros((8, 12), dtype=np.uint8)
    obstacles[2:5, 5:7] = 1
    spec.obstacles = obstacles.ravel().tolist()
    ports = channel_ends(8, speed=2.0)
    simulation = Simulation(backend)
    stokes = simulation.solve_resolved_port_flow(spec, ports, [], ResolvedPortFlowParameters())
    massless = inertial_parameters(0.0, 1.0)
    advanced = simulation.advance_inertial_flow(spec, ports, FlowState(), massless)
    assert advanced.report.steps == 1
    assert advanced.report.steady
    assert advanced.state.time == 1.0
    assert advanced.state.previous_velocity == []
    assert np.allclose(advanced.field.y_faces, stokes.field.y_faces, atol=2e-5)
    assert np.allclose(advanced.field.x_faces, stokes.field.x_faces, atol=2e-5)
    assert np.allclose(advanced.pressure, stokes.pressure, atol=2e-4 * max(stokes.pressure))
    assert math.isclose(advanced.ports[0].mean_speed, 2.0, rel_tol=1e-5)


@pytest.mark.parametrize("backend", list(BackendKind))
def test_flow_starts_from_rest_as_the_series_solution(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    assert startup_error(Simulation(backend), 16, 0.01) < 0.008


def test_starting_flow_converges_at_second_order_in_space() -> None:
    coarse = startup_error(Simulation(), 16, 0.0025)
    fine = startup_error(Simulation(), 32, 0.0025)
    assert fine < 0.002
    assert coarse / fine > 3.5


def test_starting_flow_converges_at_second_order_in_time() -> None:
    nx, ny, duration = 8, 6, 0.08

    def centre(time_step: float) -> float:
        result = Simulation().advance_inertial_flow(
            inertial_sheet(nx, ny, 1 / nx),
            channel_ends(nx, pressure=1.0),
            FlowState(),
            inertial_parameters(1.0, duration, time_step),
        )
        return float(velocity_along(result, nx, ny)[nx // 2, ny // 2])

    reference = centre(duration / 256)
    coarse = abs(centre(duration / 8) - reference)
    fine = abs(centre(duration / 16) - reference)
    assert coarse / fine > 3.2


def test_a_run_in_two_parts_matches_a_run_in_one() -> None:
    nx, ny = 8, 6
    spec = inertial_sheet(nx, ny, 1 / nx)
    ports = channel_ends(nx, pressure=1.0)
    simulation = Simulation()
    half = inertial_parameters(1.0, 0.04, 0.01)
    full = inertial_parameters(1.0, 0.08, 0.01)
    whole = simulation.advance_inertial_flow(spec, ports, FlowState(), full)
    first = simulation.advance_inertial_flow(spec, ports, FlowState(), half)
    assert math.isclose(first.state.time, 0.04, rel_tol=1e-6)
    second = simulation.advance_inertial_flow(spec, ports, first.state, half)
    assert math.isclose(second.state.time, 0.08, rel_tol=1e-6)
    assert np.allclose(second.state.velocity, whole.state.velocity, rtol=0, atol=1e-7)


def test_developed_flow_keeps_its_profile_whatever_the_density() -> None:
    nx, ny = 12, 16
    spec = inertial_sheet(nx, ny, 1 / nx)
    ports = channel_ends(nx, speed=3.0)
    simulation = Simulation()
    massless = inertial_parameters(0.0, 1.0)
    steady = simulation.advance_inertial_flow(spec, ports, FlowState(), massless)
    # A Reynolds number of 60 on the gap: the momentum the flow carries is the
    # same through every section, so it changes nothing.
    dense = inertial_parameters(20.0, 0.5)
    carried = simulation.advance_inertial_flow(spec, ports, steady.state, dense)
    assert carried.report.steps > 4
    assert np.allclose(carried.state.velocity, steady.state.velocity, atol=3e-4)
    assert math.isclose(carried.ports[0].mean_speed, 3.0, rel_tol=1e-5)
    profile = velocity_along(carried, nx, ny)[:, ny // 2]
    x = (np.arange(nx) + 0.5) / nx
    assert np.allclose(profile, 18 * x * (1 - x), atol=0.04)


def test_oscillating_flow_between_plates_follows_the_womersley_solution() -> None:
    measured, exact = womersley_response(Simulation(), 16)
    assert math.isclose(abs(measured), abs(exact), rel_tol=0.01)
    assert abs(cmath.phase(measured / exact)) < math.radians(1.0)


def test_a_lid_driven_cavity_matches_the_spectral_benchmark() -> None:
    coarse = cavity_extrema(Simulation(), 16, 80.0)
    fine = cavity_extrema(Simulation(), 32, 80.0)
    for value, reference in zip(fine[:3], CAVITY_EXTREMA_RE_100, strict=True):
        assert math.isclose(value, reference, rel_tol=0.03)
    coarse_error = max(abs(a - b) for a, b in zip(coarse[:3], CAVITY_EXTREMA_RE_100, strict=True))
    fine_error = max(abs(a - b) for a, b in zip(fine[:3], CAVITY_EXTREMA_RE_100, strict=True))
    assert coarse_error / fine_error > 3


@pytest.mark.parametrize("backend", list(BackendKind))
def test_a_backend_carries_momentum_as_the_cpu_does(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    # Eight steps of the cavity, while the flow under the lid still turns.
    n = 16
    reference = cavity_extrema(Simulation(), n, 8 * 0.5 / n)
    measured = cavity_extrema(Simulation(backend), n, 8 * 0.5 / n)
    assert measured[3] == reference[3] == 8
    assert np.allclose(measured[:3], reference[:3], rtol=0, atol=2e-5)


def test_ports_that_drive_nothing_are_accepted_only_when_something_else_does() -> None:
    spec = inertial_sheet(4, 4, 1.0)
    ports = [FlowPort(GridFace.Y_LOWER, GridFacePatch((0, 0), (1, 1)), FlowPortKind.PRESSURE, 0.0)]
    with pytest.raises(ValueError, match="nothing flows"):
        Simulation().advance_inertial_flow(spec, ports, FlowState(), inertial_parameters(1.0, 1.0))
    wrong = FlowState()
    wrong.velocity = [0.0]
    with pytest.raises(ValueError, match="one velocity per grid face"):
        Simulation().advance_inertial_flow(spec, ports, wrong, inertial_parameters(1.0, 1.0))
    wrong_values = (("density", -1.0), ("duration", 0.0), ("courant", 0.0), ("time_step", -1.0))
    for name, value in wrong_values:
        parameters = inertial_parameters(1.0, 1.0)
        setattr(parameters, name, value)
        with pytest.raises(ValueError):
            parameters.validate()
