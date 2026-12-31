from __future__ import annotations

import math

import numpy as np
import pytest
from engine import (
    CellInit,
    GridBoundaryKind,
    GridBoundaryPatch,
    GridFacePatch,
    GridShape,
    RateInstruction,
    RateOp,
    RatePlan,
    SignalGridSpec,
    SignalGridVelocityField,
    Simulation,
)
from microsimulator import (
    BackendKind,
    GridFace,
    SignalAdvectionKind,
    Vec3,
    backend_available,
)
from numpy.typing import NDArray

Profile = NDArray[np.float64]


@pytest.mark.parametrize("backend", list(BackendKind))
def test_release_bridges_corners_and_sampling_does_not(
    backend: BackendKind,
) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")
    spec = SignalGridSpec()
    shape = GridShape()
    shape.x = shape.y = 2
    shape.z = 1
    spec.shape, spec.signal_count = shape, 1
    spec.diffusion = [0]
    spec.obstacles = [0, 1, 1, 0]
    simulation = Simulation(backend)
    simulation.configure_signal_grid(spec, [2, 0, 0, 50])
    position = Vec3(0.4, 0.4, 0)
    assert simulation.sample_signals(position) == [2]
    assert simulation.sample_signals(Vec3(0.6, 0.6, 0)) == [50]
    secretion = RateInstruction()
    secretion.operation, secretion.value = RateOp.CONSTANT, 1
    simulation.set_rate_plan(RatePlan(0, 1, [secretion], [], [0]))
    cell = CellInit()
    cell.position, cell.growth_rate = position, 0
    simulation.add_cell(cell)
    simulation.step(0.25)
    near, *walls, far = simulation.signal_levels
    assert walls == [0, 0]
    assert near - 2 > far - 50 > 0
    assert math.isclose((near - 2) + (far - 50), 0.25, rel_tol=1e-4)


# The error of a decaying wave carried down a channel of n sites whose
# reservoirs hold the exact solution one spacing beyond each end.
def _channel_error(backend: BackendKind, n: int) -> float:
    diffusion, speed, duration = 0.03, 0.2, 0.1
    h = 1 / n

    def exact(i: int, time: float) -> float:
        amplitude = 0.25 * math.exp(-diffusion * (2 * math.pi) ** 2 * time)
        return 1 + amplitude * math.sin(2 * math.pi * (i * h - speed * time))

    spec = SignalGridSpec()
    shape = GridShape()
    shape.x, shape.y, shape.z = n, 1, 1
    spec.shape, spec.signal_count = shape, 1
    spec.spacing = Vec3(h, 1, 1)
    spec.diffusion = [diffusion]
    _bound(spec, "x_lower", GridBoundaryKind.FIXED, exact(-1, 0))
    _bound(spec, "x_upper", GridBoundaryKind.FIXED, exact(n, 0))
    field = SignalGridVelocityField()
    field.x_faces = [speed] * (n + 1)
    field.y_faces = field.z_faces = [0.0] * (2 * n)
    spec.velocity_field = field
    simulation = Simulation(backend)
    simulation.configure_signal_grid(spec, [exact(i, 0) for i in range(n)])
    steps = math.ceil(duration / (0.12 * h * h / diffusion))
    for step in range(1, steps + 1):
        time = duration * step / steps
        simulation.set_signal_boundary_values(GridFace.X_LOWER, [exact(-1, time)])
        simulation.set_signal_boundary_values(GridFace.X_UPPER, [exact(n, time)])
        simulation.step(duration / steps)
    values = simulation.signal_levels
    assert min(values) >= 0
    return math.sqrt(sum((value - exact(i, duration)) ** 2 for i, value in enumerate(values)) / n)


@pytest.mark.parametrize("backend", list(BackendKind))
def test_advection_diffusion_converges_in_an_open_channel(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")
    errors = [_channel_error(backend, n) for n in (16, 32, 64)]
    assert errors[0] / errors[1] > 1.7
    assert errors[1] / errors[2] > 1.7


# A sheet of nx by ny square voxels of side h whose fluid moves along x at
# `speeds[j]` in row j and along y at `cross` everywhere.
def _sheet(
    nx: int,
    ny: int,
    h: float,
    diffusion: float,
    speeds: Profile,
    scheme: SignalAdvectionKind,
    cross: float = 0.0,
) -> SignalGridSpec:
    spec = SignalGridSpec()
    shape = GridShape()
    shape.x, shape.y, shape.z = nx, ny, 1
    spec.shape, spec.signal_count = shape, 1
    spec.spacing = Vec3(h, h, h)
    spec.diffusion = [diffusion]
    field = SignalGridVelocityField()
    field.x_faces = np.tile(speeds, nx + 1).tolist()
    field.y_faces = [cross] * (nx * (ny + 1))
    field.z_faces = [0.0] * (nx * ny * 2)
    spec.velocity_field = field
    spec.advection_scheme = scheme
    return spec


def _bound(
    spec: SignalGridSpec,
    face: str,
    kind: GridBoundaryKind,
    value: float = 0.0,
    patches: list[GridBoundaryPatch] | None = None,
) -> None:
    boundary = getattr(spec, face)
    boundary.kind = kind
    if kind == GridBoundaryKind.FIXED:
        boundary.values = [value]
        boundary.patches = patches or []
    setattr(spec, face, boundary)


def _levels(simulation: Simulation, nx: int, ny: int) -> Profile:
    return np.asarray(simulation.signal_levels, dtype=np.float64).reshape(nx, ny)


# The diffusivity a scheme adds to a pulse it carries a unit length down an
# open channel of three units with none of its own, in units of speed times
# spacing, with n sites to the unit length. The pulse stays a unit from either
# end, so nothing leaves through the reservoirs.
def _pulse_spreading(backend: BackendKind, scheme: SignalAdvectionKind, n: int) -> float:
    h = 1 / n
    spec = _sheet(3 * n, 1, h, 0.0, np.ones(1), scheme)
    _bound(spec, "x_lower", GridBoundaryKind.FIXED)
    _bound(spec, "x_upper", GridBoundaryKind.FIXED)
    x = (np.arange(3 * n) + 0.5) * h
    initial = np.exp(-((x - 1) ** 2) / (2 * 0.05**2))
    simulation = Simulation(backend)
    simulation.configure_signal_grid(spec, initial.tolist())
    steps = 4 * n
    for _ in range(steps):
        simulation.step(1 / steps)
    final = _levels(simulation, 3 * n, 1)[:, 0]
    assert final.min() >= -1e-6
    assert final.max() <= 1 + 1e-6
    assert math.isclose(final.sum(), initial.sum(), rel_tol=2e-5)

    def variance(levels: Profile) -> float:
        mean = (levels * x).sum() / levels.sum()
        return float((levels * (x - mean) ** 2).sum() / levels.sum())

    # The backward Euler step adds half the square of the speed times the step,
    # which is taken out to leave what the scheme adds.
    return (variance(final) - variance(initial)) / 2 / h - (1 / steps) / 2 / h


@pytest.mark.parametrize("backend", list(BackendKind))
def test_a_pulse_carried_without_diffusion_keeps_its_width(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")
    # First-order upwind adds half the speed times the spacing.
    upwind = _pulse_spreading(backend, SignalAdvectionKind.UPWIND, 64)
    assert math.isclose(upwind, 0.5, abs_tol=0.01)
    coarse = _pulse_spreading(backend, SignalAdvectionKind.VAN_LEER, 64)
    fine = _pulse_spreading(backend, SignalAdvectionKind.VAN_LEER, 128)
    assert coarse < 0.035
    assert fine < 0.010
    # In those units a second-order scheme halves what it adds with the spacing.
    assert coarse / fine > 3


# Two streams that enter side by side and mix across a flow along the grid:
# the ratio of the diffusivity the interface shows to the fluid's, at each of
# the stations `stations` downstream.
def _aligned_mixing(backend: BackendKind, ny: int, stations: tuple[float, ...]) -> list[float]:
    diffusion, length = 0.002, 3.0
    h = 1 / ny
    nx = round(length / h)
    spec = _sheet(nx, ny, h, diffusion, np.ones(ny), SignalAdvectionKind.VAN_LEER)
    half = GridBoundaryPatch(GridFacePatch([0, 0], [ny // 2, 1]), [1.0])
    _bound(spec, "x_lower", GridBoundaryKind.FIXED, 0.0, [half])
    _bound(spec, "x_upper", GridBoundaryKind.FIXED)
    simulation = Simulation(backend)
    simulation.configure_signal_grid(spec, [0.0] * (nx * ny))
    for _ in range(round(2 * length / (0.5 * h))):
        simulation.step(0.5 * h)
    levels = _levels(simulation, nx, ny)
    assert levels.min() >= -1e-6
    assert levels.max() <= 1 + 1e-6
    ratios: list[float] = []
    for station in stations:
        i = round(station / h - 0.5)
        # The fall across the interface is a Gaussian in y whose variance is
        # 2 D x / U, with x measured from where the inlet holds its value.
        fall = -np.diff(levels[i])
        y = np.arange(1, ny) * h
        variance = float((fall * (y - 0.5) ** 2).sum() / fall.sum())
        ratios.append(variance / (2 * diffusion * (i + 1) * h))
    return ratios


@pytest.mark.parametrize("backend", list(BackendKind))
def test_streams_side_by_side_mix_as_the_root_of_the_distance(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")
    near, far = _aligned_mixing(backend, 32, (1.0, 2.0))
    assert math.isclose(near, 1, abs_tol=0.03)
    assert math.isclose(far, 1, abs_tol=0.03)
    # Width goes as the root of diffusivity times distance, so the exponent of
    # distance is half of one plus that of the diffusivity shown.
    exponent = 0.5 * (1 + math.log(far / near) / math.log(2))
    assert math.isclose(exponent, 0.5, abs_tol=0.01)


# The same two streams meeting along the diagonal of a square, where the flow
# crosses every face at 45 degrees: the ratio of the diffusivity the interface
# shows to the fluid's, halfway along. `cell_peclet` is speed times spacing
# over diffusivity.
def _oblique_mixing(
    backend: BackendKind, scheme: SignalAdvectionKind, n: int, cell_peclet: float
) -> float:
    h = 1 / n
    diffusion = h / cell_peclet
    component = 1 / math.sqrt(2)
    spec = _sheet(n, n, h, diffusion, np.full(n, component), scheme, cross=component)
    _bound(spec, "x_lower", GridBoundaryKind.FIXED, 0.0)
    _bound(spec, "y_lower", GridBoundaryKind.FIXED, 1.0)
    _bound(spec, "x_upper", GridBoundaryKind.FIXED)
    _bound(spec, "y_upper", GridBoundaryKind.FIXED)
    simulation = Simulation(backend)
    simulation.configure_signal_grid(spec, [0.0] * (n * n))
    for _ in range(round(3 / (0.4 * h))):
        simulation.step(0.4 * h)
    levels = _levels(simulation, n, n)
    assert levels.min() >= -1e-6
    assert levels.max() <= 1 + 1e-6
    i = n // 2
    slope = (levels[i, i - 1] - levels[i - 1, i]) / (math.sqrt(2) * h)
    distance = math.sqrt(2) * (i + 0.5) * h
    return 1 / (4 * math.pi * slope**2 * distance * diffusion)


@pytest.mark.parametrize("backend", list(BackendKind))
def test_streams_oblique_to_the_grid_mix_at_the_fluids_diffusivity(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")
    # Upwind adds speed * spacing * sin * cos of the angle, 0.35 at 45 degrees.
    upwind = _oblique_mixing(backend, SignalAdvectionKind.UPWIND, 64, 4)
    assert math.isclose(upwind, 1 + 4 * 0.354, rel_tol=0.05)
    limited = SignalAdvectionKind.VAN_LEER
    assert math.isclose(_oblique_mixing(backend, limited, 64, 4), 1, abs_tol=0.02)
    assert math.isclose(_oblique_mixing(backend, limited, 64, 8), 1, abs_tol=0.12)


# The ratio of the dispersion a pulse shows between parallel plates to
# D * (1 + Pe^2 / 210), with Pe the mean speed times the gap over D.
def _plate_dispersion(backend: BackendKind, ny: int) -> float:
    diffusion, length = 0.05, 24.0
    h = 1 / ny
    nx = round(length / h)
    edges = np.arange(ny + 1) * h
    # Each row's mean of the parabola 6 y (1 - y), whose mean over the gap is one.
    speeds = np.diff(3 * edges**2 - 2 * edges**3) / h
    spec = _sheet(nx, ny, h, diffusion, speeds, SignalAdvectionKind.VAN_LEER)
    _bound(spec, "x_lower", GridBoundaryKind.FIXED)
    _bound(spec, "x_upper", GridBoundaryKind.FIXED)
    x = (np.arange(nx) + 0.5) * h
    initial = np.repeat(np.exp(-((x - 4) ** 2) / (2 * 0.5**2)), ny)
    simulation = Simulation(backend)
    simulation.configure_signal_grid(spec, initial.tolist())

    def advance(duration: float) -> tuple[float, float]:
        steps = round(duration / (h / 3))
        for _ in range(steps):
            simulation.step(duration / steps)
        column = _levels(simulation, nx, ny).sum(axis=1)
        mean = float((column * x).sum() / column.sum())
        return mean, float((column * (x - mean) ** 2).sum() / column.sum())

    # Four time units is eight decay times of the slowest profile across the gap.
    first_mean, first_variance = advance(4)
    second_mean, second_variance = advance(4)
    assert math.isclose((second_mean - first_mean) / 4, 1, rel_tol=1e-3)
    peclet = 1 / diffusion
    # The backward Euler step disperses a pulse carried at the mean speed by
    # half its square times the step, which is taken out.
    stepped = (h / 3) / 2
    return ((second_variance - first_variance) / 8 - stepped) / (diffusion * (1 + peclet**2 / 210))


@pytest.mark.parametrize("backend", list(BackendKind))
def test_a_pulse_between_plates_disperses_at_the_taylor_aris_rate(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")
    assert math.isclose(_plate_dispersion(backend, 8), 1, abs_tol=0.01)
    assert math.isclose(_plate_dispersion(backend, 16), 1, abs_tol=0.005)


# A shear flow over a wall that holds the solute at zero: the ratio of the
# flux into the wall to the Leveque solution at each station downstream.
def _wall_flux(backend: BackendKind, ny: int, stations: tuple[float, ...]) -> list[float]:
    shear, diffusion, length = 32.0, 0.444 / 32, 4.0
    h = 1 / ny
    nx = round(length / h)
    # A fixed boundary holds its value one spacing from the first site's
    # centre, so that is where the wall and the zero of the speed are.
    speeds = shear * h * np.arange(1, ny + 1, dtype=np.float64)
    spec = _sheet(nx, ny, h, diffusion, speeds, SignalAdvectionKind.VAN_LEER)
    _bound(spec, "x_lower", GridBoundaryKind.FIXED, 1.0)
    _bound(spec, "x_upper", GridBoundaryKind.FIXED, 1.0)
    _bound(spec, "y_lower", GridBoundaryKind.FIXED, 0.0)
    simulation = Simulation(backend)
    simulation.configure_signal_grid(spec, [1.0] * (nx * ny))
    for _ in range(500):
        simulation.step(2 / shear)
    levels = _levels(simulation, nx, ny)
    ratios: list[float] = []
    for station in stations:
        i = round(station / h - 0.5)
        distance = (i + 1) * h
        exact = diffusion / (math.gamma(4 / 3) * (9 * diffusion * distance / shear) ** (1 / 3))
        ratios.append(float(diffusion * levels[i, 0] / h / exact))
    return ratios


@pytest.mark.parametrize("backend", list(BackendKind))
def test_flux_to_a_wall_under_shear_follows_the_leveque_solution(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")
    near, far = _wall_flux(backend, 32, (1.0, 3.0))
    assert math.isclose(near, 1, abs_tol=0.02)
    assert math.isclose(far, 1, abs_tol=0.01)
    # The flux falls as the cube root of the distance from the leading edge.
    exponent = -1 / 3 + math.log(far / near) / math.log(3)
    assert math.isclose(exponent, -1 / 3, abs_tol=0.01)


# What a cell releases into a sealed box over a uniform background, less the
# background, in proportion to the largest level it makes.
@pytest.mark.parametrize("scheme", list(SignalAdvectionKind))
@pytest.mark.parametrize("backend", list(BackendKind))
def test_a_background_does_not_hide_what_cells_release(
    backend: BackendKind, scheme: SignalAdvectionKind
) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")

    def released(background: float) -> Profile:
        spec = SignalGridSpec()
        shape = GridShape()
        shape.x = shape.y = shape.z = 16
        spec.shape, spec.signal_count, spec.diffusion = shape, 1, [40.0]
        spec.spacing = Vec3(0.25, 0.25, 0.25)
        spec.advection_scheme = scheme
        simulation = Simulation(backend)
        simulation.configure_signal_grid(spec, [background] * spec.level_count)
        secretion = RateInstruction()
        secretion.operation, secretion.value = RateOp.CONSTANT, 0.1
        simulation.set_rate_plan(RatePlan(0, 1, [secretion], [], [0]))
        cell = CellInit()
        cell.position, cell.growth_rate = Vec3(1, 1, 1), 0
        simulation.add_cell(cell)
        for _ in range(20):
            simulation.step(0.005)
        return np.asarray(simulation.signal_levels, dtype=np.float64) - background

    alone, beside = released(0.0), released(10.0)
    assert np.abs(beside - alone).max() < 0.02 * alone.max()
