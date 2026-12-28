from __future__ import annotations

import math
from itertools import pairwise
from pathlib import Path

import numpy as np
import pytest
from engine import (
    CellInit,
    FlowPort,
    FlowPortKind,
    GridBoundary,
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
    load_simulation,
    save_checkpoint,
)
from microsimulator import (
    BackendKind,
    GridFace,
    SignalAdvectionKind,
    Vec3,
    backend_available,
)
from native_flow import solve_port_flow_field


def _line_spec(length: int = 3) -> SignalGridSpec:
    shape = GridShape()
    shape.x = length
    shape.y = 1
    shape.z = 1
    spec = SignalGridSpec()
    spec.signal_count = 1
    spec.shape = shape
    spec.diffusion = [1.0]
    return spec


def _assert_levels(actual: list[float], expected: list[float], tolerance: float = 1.0e-6) -> None:
    assert len(actual) == len(expected)
    for left, right in zip(actual, expected, strict=True):
        assert math.isclose(left, right, rel_tol=tolerance, abs_tol=tolerance)


def _instruction(
    operation: RateOp, *, first: int = 0, second: int = 0, value: float = 0.0
) -> RateInstruction:
    instruction = RateInstruction()
    instruction.operation = operation
    instruction.first = first
    instruction.second = second
    instruction.value = value
    return instruction


def test_cpu_signal_transport_and_sampling() -> None:
    spec = _line_spec()
    # The relative tolerance asks for a reduction of the residual the step
    # starts with, so it sets how closely the committed field approaches the
    # exact one: this solve is checked to a millionth, so it asks for rather
    # better than that.
    spec.solver.relative_tolerance = 1.0e-7
    simulation = Simulation()
    simulation.configure_signal_grid(spec, [0.0, 1.0, 0.0])

    assert simulation.has_signal_grid
    assert simulation.signal_count == 1
    assert simulation.sample_signals(Vec3(0.5, 0.0, 0.0)) == [0.5]

    simulation.step(1.0)

    _assert_levels(simulation.signal_levels, [0.25, 0.5, 0.25])
    assert math.isclose(sum(simulation.signal_levels), 1.0, rel_tol=1.0e-6)
    report = simulation.last_signal_solve_report
    assert report is not None
    assert report.converged
    assert report.iterations > 0
    assert report.residual_rms <= 2.0e-5
    with pytest.raises(IndexError, match="outside"):
        simulation.sample_signals(Vec3(3.0, 0.0, 0.0))


def _uptake_removed(background: float) -> float:
    """Total signal a single growing cell removes from a uniform field in one step."""

    # The signal rate is minus the growth rate times the cell volume.
    plan = RatePlan(
        0,
        1,
        [
            _instruction(RateOp.GROWTH_RATE),
            _instruction(RateOp.CELL_VOLUME),
            _instruction(RateOp.MULTIPLY, first=0, second=1),
            _instruction(RateOp.NEGATE, first=2),
        ],
        [],
        [3],
    )

    shape = GridShape()
    shape.x, shape.y, shape.z = 4, 4, 4
    spec = SignalGridSpec()
    spec.signal_count = 1
    spec.shape = shape
    spec.spacing = Vec3(4.0, 4.0, 4.0)
    spec.diffusion = [0.0]

    simulation = Simulation()
    simulation.configure_signal_grid(spec, [background] * 64)
    simulation.set_rate_plan(plan)
    cell = CellInit()
    cell.position = Vec3(4.0, 4.0, 4.0)
    cell.length = 2.6
    cell.radius = 0.5
    cell.growth_rate = 0.667
    simulation.add_cell(cell)

    before = sum(simulation.signal_levels)
    simulation.step(0.02)
    return (before - sum(simulation.signal_levels)) * spec.voxel_volume


@pytest.mark.parametrize("background", [1.0, 10.0, 100.0])
def test_cell_sources_reach_the_grid_at_any_resolvable_background(background: float) -> None:
    """A cell's exchange with the field must survive the convergence test.

    An implicit step is accepted on a residual, and a cell's contribution is
    small next to a well-stocked field. Judging that residual against the field
    would let the contribution fall under the threshold and be dropped, leaving
    the model silently inert, so it is judged against the residual the step
    starts with instead. The amount removed from a lightly stocked field is the
    reference here.
    """

    removed = _uptake_removed(background)
    # A level is stored to half a unit in the last place, over the 27 sites of
    # 64 volume units that the cell reaches.
    resolution = 27 * 64.0 * background * 2.0**-24
    assert math.isclose(removed, _uptake_removed(1.0), rel_tol=1.0e-3, abs_tol=resolution)
    assert removed > 0.0


def _feeding_cell(
    spec: SignalGridSpec,
    levels: list[float],
    position: Vec3,
    backend: BackendKind,
    greatest: float,
) -> tuple[Simulation, int]:
    """A cell that takes greatest * c / (1 + c) per unit time and counts it as a species."""

    simulation = Simulation(backend, species_count=1)
    simulation.configure_signal_grid(spec, levels)
    simulation.set_rate_plan(
        RatePlan(
            1,
            1,
            [
                _instruction(RateOp.SIGNAL),
                _instruction(RateOp.CONSTANT, value=1.0),
                _instruction(RateOp.ADD, first=0, second=1),
                _instruction(RateOp.DIVIDE, first=0, second=2),
                _instruction(RateOp.CONSTANT, value=greatest),
                _instruction(RateOp.MULTIPLY, first=3, second=4),
                _instruction(RateOp.NEGATE, first=5),
            ],
            [5],
            [6],
        )
    )
    cell = CellInit()
    cell.position = position
    cell.length = 2.0
    cell.radius = 0.5
    cell.growth_rate = 0.0
    cell.species = [0.0]
    return simulation, simulation.add_cell(cell)


def _box(sites: int, width: float) -> SignalGridSpec:
    spacing = width / sites
    shape = GridShape()
    shape.x = shape.y = shape.z = sites
    spec = SignalGridSpec()
    spec.signal_count = 1
    spec.shape = shape
    spec.spacing = Vec3(spacing, spacing, spacing)
    spec.origin = Vec3(spacing / 2, spacing / 2, spacing / 2)
    spec.diffusion = [1.0]
    return spec


@pytest.mark.parametrize("backend", list(BackendKind))
def test_uptake_converges_as_the_grid_is_refined(backend: BackendKind) -> None:
    """A cell feeds over its own size, so a finer grid changes less and less of what it takes."""

    if not backend_available(backend):
        pytest.skip("backend unavailable")
    taken: list[float] = []
    for sites in (8, 16, 32):
        simulation, cell_id = _feeding_cell(
            _box(sites, 8.0), [1.0] * sites**3, Vec3(4.1, 3.9, 4.05), backend, 20.0
        )
        for _ in range(50):
            simulation.step(0.01)
        taken.append(simulation.cell(cell_id).species[0])
        lost = (1.0 - sum(simulation.signal_levels) / sites**3) * 8.0**3
        assert math.isclose(lost, taken[-1], rel_tol=1.0e-3)
    coarse, fine = abs(taken[1] - taken[0]), abs(taken[2] - taken[1])
    assert fine < 0.4 * coarse
    assert fine < 0.01 * taken[2]


def _released_through_a_tent(sites: int, width: float, radius: float, dt: float) -> np.ndarray:
    """One backward Euler step of a unit release at the middle of a sealed cube, in binary64.

    The cosine transform diagonalizes the diffusion operator, and a tent of 5/2 cell radii is a
    product over the axes, so the step is a product of weights divided by one plus an eigenvalue.
    """

    spacing = width / sites
    middles = spacing * (np.arange(sites) + 0.5) - width / 2
    within = (np.arange(64) + 0.5) / 64 * spacing - spacing / 2
    tent = np.maximum(0.0, 1.0 - np.abs(middles[:, None] + within) / (2.5 * radius)).mean(axis=1)
    order = np.arange(sites)
    cosines = np.cos(np.pi * order[:, None] * (order + 0.5) / sites) * math.sqrt(2.0 / sites)
    cosines[0] /= math.sqrt(2.0)
    modes = cosines @ (tent / tent.sum())
    decay = 4.0 / spacing**2 * np.sin(np.pi * order / (2 * sites)) ** 2
    total = decay[:, None, None] + decay[None, :, None] + decay[None, None, :]
    amounts = np.einsum("i,j,k->ijk", modes, modes, modes) / (1.0 + dt * total)
    levels = np.einsum("ijk,ia,jb,kc->abc", amounts, cosines, cosines, cosines, optimize=True)
    return levels * dt / spacing**3


@pytest.mark.parametrize("backend", list(BackendKind))
def test_a_release_follows_the_tent_at_every_spacing(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")
    peaks: list[float] = []
    for sites in (8, 16, 32):
        simulation = Simulation(backend)
        simulation.configure_signal_grid(_box(sites, 8.0), [0.0] * sites**3)
        simulation.set_rate_plan(
            RatePlan(0, 1, [_instruction(RateOp.CONSTANT, value=1.0)], [], [0])
        )
        cell = CellInit()
        cell.position = Vec3(4.0, 4.0, 4.0)
        cell.radius = 0.5
        cell.growth_rate = 0.0
        simulation.add_cell(cell)
        simulation.step(0.5)
        levels = np.asarray(simulation.signal_levels).reshape((sites,) * 3)
        expected = _released_through_a_tent(sites, 8.0, 0.5, 0.5)
        np.testing.assert_allclose(levels, expected, rtol=0.0, atol=1.0e-4 * expected.max())
        peaks.append(float(levels.max()))
    # A release at a point would raise the peak without bound as the spacing falls.
    assert abs(peaks[2] - peaks[1]) < 0.5 * abs(peaks[1] - peaks[0])


@pytest.mark.parametrize("backend", list(BackendKind))
def test_a_cell_takes_nothing_from_an_empty_site(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")
    spec = _line_spec()
    spec.diffusion = [0.0]
    simulation, cell_id = _feeding_cell(spec, [0.0, 1.0, 0.0], Vec3(1.0, 0.0, 0.0), backend, 1.0)
    simulation.step(0.5)
    # The middle site weighs 0.64 and is all the cell reads.
    amount = 0.5 * 0.64 / 1.64
    _assert_levels(simulation.signal_levels, [0.0, 1.0 - amount, 0.0])
    assert math.isclose(simulation.cell(cell_id).species[0], amount, rel_tol=1.0e-6)


@pytest.mark.parametrize("backend", list(BackendKind))
def test_a_cell_feeds_on_all_the_fluid_it_reaches(backend: BackendKind) -> None:
    """A wall one site thick is thinner than a cell's reach on this grid."""

    if not backend_available(backend):
        pytest.skip("backend unavailable")
    spec = _line_spec(16)
    spec.spacing = Vec3(0.25, 1.0, 1.0)
    spec.diffusion = [0.0]
    spec.obstacles = [int(site == 8) for site in range(16)]
    levels = [float(site != 8) for site in range(16)]
    simulation, _ = _feeding_cell(spec, levels, Vec3(1.5, 0.0, 0.0), backend, 0.1)
    simulation.step(0.5)
    after = simulation.signal_levels
    assert after[7] < after[9] < 1.0
    assert after[8] == 0.0


def test_a_source_below_the_field_noise_commits_a_converged_step() -> None:
    """The limit of an implicit solve: a source it cannot see is not an error.

    Convergence is decided on a residual computed in float32, so a source that
    moves the field by less than its own representable resolution leaves no
    residual to detect. The step still converges and commits rather than
    failing; a model whose exchange is that small next to its background needs
    a concentration scale that resolves it.
    """

    removed = _uptake_removed(1.0e4)
    assert removed == 0.0


def test_cell_sources_match_their_declared_amount() -> None:
    cell_volume = math.pi * 0.5**2 * (2.6 + 2.0 * 0.5)
    expected = 0.02 * 0.667 * cell_volume
    assert math.isclose(_uptake_removed(10.0), expected, rel_tol=0.02)


def test_fixed_boundaries() -> None:
    fixed = _line_spec(2)
    lower = GridBoundary()
    lower.kind = GridBoundaryKind.FIXED
    lower.values = [2.0]
    fixed.x_lower = lower
    simulation = Simulation()
    simulation.configure_signal_grid(fixed, [0.0, 0.0])
    simulation.step(0.25)
    _assert_levels(simulation.signal_levels, [0.5 / 1.45, 0.1 / 1.45], 1.0e-5)


def _inlet_line(inlet: float, backend: BackendKind = BackendKind.CPU) -> Simulation:
    """A line of fluid fed through a fixed lower x face and closed at the other end."""

    spec = _line_spec(4)
    lower = GridBoundary()
    lower.kind = GridBoundaryKind.FIXED
    lower.values = [inlet]
    spec.x_lower = lower
    simulation = Simulation(backend)
    simulation.configure_signal_grid(spec, [1.0, 0.5, 0.0, 0.0])
    return simulation


@pytest.mark.parametrize("backend", [BackendKind.CPU, BackendKind.METAL, BackendKind.CUDA])
def test_fixed_boundary_values_set_during_a_run_act_like_configured_ones(
    backend: BackendKind,
) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    switched = _inlet_line(0.0, backend)
    for _ in range(3):
        switched.step(0.1)
    before_switch = switched.signal_levels

    # From the switch on, the run is the one a grid configured with the new
    # inlet value would make from the same field.
    reference = _inlet_line(4.0, backend)
    reference.set_signal_levels(before_switch)
    switched.set_signal_boundary_values(GridFace.X_LOWER, [4.0])
    for _ in range(5):
        switched.step(0.1)
        reference.step(0.1)
    assert switched.signal_levels == reference.signal_levels
    assert switched.signal_levels[0] > before_switch[0]

    for _ in range(2000):
        switched.step(0.1)
    # The closed far end leaves the inlet value as the only steady state.
    assert all(math.isclose(level, 4.0, rel_tol=1.0e-4) for level in switched.signal_levels)


@pytest.mark.parametrize(
    "backend", [kind for kind in BackendKind if backend_available(kind)], ids=str
)
def test_sites_that_slow_diffusion_resist_in_series(backend: BackendKind) -> None:
    share = [1.0] * 5 + [0.2] * 6 + [0.0625]
    spec = _line_spec(len(share))
    spec.diffusion_share = share
    spec.solver.relative_tolerance = 1.0e-6
    lower = GridBoundary()
    lower.kind = GridBoundaryKind.FIXED
    lower.values = [1.0]
    upper = GridBoundary()
    upper.kind = GridBoundaryKind.FIXED
    upper.values = [0.0]
    spec.x_lower = lower
    spec.x_upper = upper
    simulation = Simulation(backend)
    simulation.configure_signal_grid(spec, [0.0] * len(share))
    for _ in range(20):
        simulation.step(1000.0)

    # A signal at rest passes every face at the same rate, so it falls across
    # each by what that face resists: half a spacing in each of its two sites,
    # and a whole one between the last site and the reservoir beyond it.
    resistance = [1.0 / share[0]]
    resistance += [0.5 / here + 0.5 / there for here, there in pairwise(share)]
    resistance += [1.0 / share[-1]]
    fallen = np.cumsum(resistance)
    expected = 1.0 - fallen[:-1] / fallen[-1]
    _assert_levels(simulation.signal_levels, expected.tolist(), 1.0e-4)


def test_a_share_of_the_diffusivity_lies_between_zero_and_one() -> None:
    for share in ([0.5, 1.5, 0.5], [0.5, -0.5, 0.5], [0.5, math.nan, 0.5], [0.5, 0.5]):
        spec = _line_spec()
        spec.diffusion_share = share
        with pytest.raises(ValueError, match="diffusion share"):
            Simulation().configure_signal_grid(spec, [0.0] * 3)


def test_only_a_fixed_boundary_accepts_valid_values() -> None:
    simulation = _inlet_line(2.0)
    with pytest.raises(RuntimeError, match="only a fixed signal grid boundary"):
        simulation.set_signal_boundary_values(GridFace.X_UPPER, [1.0])
    with pytest.raises(ValueError, match="must match signal count"):
        simulation.set_signal_boundary_values(GridFace.X_LOWER, [1.0, 1.0])
    with pytest.raises(ValueError, match="finite and non-negative"):
        simulation.set_signal_boundary_values(GridFace.X_LOWER, [-1.0])
    with pytest.raises(RuntimeError, match="does not have a signal grid"):
        Simulation().set_signal_boundary_values(GridFace.X_LOWER, [1.0])

    # A rejected call leaves the configured inlet in place.
    untouched = _inlet_line(2.0)
    simulation.step(0.1)
    untouched.step(0.1)
    assert simulation.signal_levels == untouched.signal_levels


def test_boundary_values_set_during_a_run_survive_a_checkpoint(tmp_path: Path) -> None:
    simulation = _inlet_line(0.0)
    simulation.step(0.1)
    simulation.set_signal_boundary_values(GridFace.X_LOWER, [3.0])
    simulation.step(0.1)
    path = tmp_path / "inlet.msim"
    save_checkpoint(simulation, path)
    restored = load_simulation(path)
    for _ in range(4):
        simulation.step(0.1)
        restored.step(0.1)
    assert restored.signal_levels == simulation.signal_levels
    assert restored.signal_levels[0] > 1.0


def _patched_sheet(
    patch_values: tuple[float, float], backend: BackendKind = BackendKind.CPU
) -> Simulation:
    """A sheet fed through its lower x face, which holds two patches of its own media.

    The face spans y and z. Its sites at y = 1 and y = 2 are one patch and its
    site at y = 4 another; the sites between and beside them carry the face's
    own value. The far end is closed.
    """

    shape = GridShape()
    shape.x, shape.y, shape.z = 3, 6, 1
    spec = SignalGridSpec()
    spec.signal_count = 1
    spec.shape = shape
    spec.diffusion = [1.0]
    lower = GridBoundary()
    lower.kind = GridBoundaryKind.FIXED
    lower.values = [1.0]
    lower.patches = [
        GridBoundaryPatch(GridFacePatch((1, 0), (3, 1)), [patch_values[0]]),
        GridBoundaryPatch(GridFacePatch((4, 0), (5, 1)), [patch_values[1]]),
    ]
    spec.x_lower = lower
    simulation = Simulation(backend)
    simulation.configure_signal_grid(spec, [0.0] * 18)
    return simulation


@pytest.mark.parametrize("backend", [BackendKind.CPU, BackendKind.METAL, BackendKind.CUDA])
def test_patches_of_a_fixed_boundary_hold_their_own_media(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    simulation = _patched_sheet((8.0, 0.0), backend)
    reference = _patched_sheet((8.0, 0.0))
    for _ in range(3):
        simulation.step(0.05)
        reference.step(0.05)
    levels = simulation.signal_levels
    assert all(
        math.isclose(level, expected, rel_tol=1.0e-5, abs_tol=1.0e-6)
        for level, expected in zip(levels, reference.signal_levels, strict=True)
    )
    # The first column of sites, one per y, faces the boundary: richest opposite
    # the first patch and poorest opposite the second, with the face's own
    # value between.
    facing = levels[0:6]
    assert facing[1] > facing[0] > facing[4]
    assert facing[2] > facing[3] > facing[4]

    # Changing one patch during a run is the run a grid configured that way makes.
    switched = _patched_sheet((8.0, 0.0), backend)
    switched.set_signal_boundary_patch_values(GridFace.X_LOWER, 1, [5.0])
    configured = _patched_sheet((8.0, 5.0), backend)
    for _ in range(3):
        switched.step(0.05)
        configured.step(0.05)
    assert switched.signal_levels == configured.signal_levels
    assert switched.signal_levels[4] > levels[4]


def test_boundary_patches_are_validated_and_survive_a_checkpoint(tmp_path: Path) -> None:
    simulation = _patched_sheet((8.0, 0.0))
    with pytest.raises(IndexError, match="no such patch"):
        simulation.set_signal_boundary_patch_values(GridFace.X_LOWER, 2, [1.0])
    with pytest.raises(RuntimeError, match="only a fixed signal grid boundary"):
        simulation.set_signal_boundary_patch_values(GridFace.X_UPPER, 0, [1.0])
    with pytest.raises(ValueError, match="finite and non-negative"):
        simulation.set_signal_boundary_patch_values(GridFace.X_LOWER, 0, [-1.0])

    spec = SignalGridSpec()
    spec.signal_count = 1
    lower = GridBoundary()
    lower.kind = GridBoundaryKind.FIXED
    lower.values = [1.0]
    lower.patches = [GridBoundaryPatch(GridFacePatch((0, 0), (2, 1)), [1.0])]
    spec.x_lower = lower
    spec.diffusion = [1.0]
    with pytest.raises(ValueError, match="must lie on their face"):
        spec.validate()

    simulation.set_signal_boundary_patch_values(GridFace.X_LOWER, 0, [3.0])
    simulation.step(0.05)
    path = tmp_path / "patched.msim"
    save_checkpoint(simulation, path)
    restored = load_simulation(path)
    for _ in range(4):
        simulation.step(0.05)
        restored.step(0.05)
    assert restored.signal_levels == simulation.signal_levels


@pytest.mark.parametrize("backend", [BackendKind.CPU, BackendKind.METAL, BackendKind.CUDA])
def test_an_inlet_pulse_is_carried_downstream_by_the_flow(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    length, speed, dt = 40, 2.0, 0.05
    spec = _line_spec(length)
    spec.diffusion = [0.01]
    for name in ("x_lower", "x_upper"):
        boundary = GridBoundary()
        boundary.kind = GridBoundaryKind.FIXED
        boundary.values = [0.0]
        setattr(spec, name, boundary)
    flow = SignalGridVelocityField()
    flow.x_faces = [speed] * (length + 1)
    flow.y_faces = flow.z_faces = [0.0] * (2 * length)
    spec.velocity_field = flow
    simulation = Simulation(backend)
    simulation.configure_signal_grid(spec, [0.0] * length)

    probe = 20
    pulse_start, pulse_end = 1.0, 13.0
    arrival: float | None = None
    departure: float | None = None
    peak = 0.0
    for step in range(600):
        time = step * dt
        inlet = 1.0 if pulse_start <= time < pulse_end else 0.0
        simulation.set_signal_boundary_values(GridFace.X_LOWER, [inlet])
        simulation.step(dt)
        level = simulation.signal_levels[probe]
        peak = max(peak, level)
        if arrival is None and level >= 0.5:
            arrival = time + dt
        if arrival is not None and departure is None and level < 0.5:
            departure = time + dt

    # Site centers sit at integer x and the inlet face at -0.5, so the pulse
    # edges reach the probe a transit time after they pass the inlet.
    transit = (probe + 0.5) / speed
    assert arrival is not None and departure is not None
    assert abs(arrival - (pulse_start + transit)) < 0.1 * transit
    assert abs(departure - (pulse_end + transit)) < 0.1 * transit
    assert peak > 0.95
    assert simulation.signal_levels[probe] < 0.01


def test_gpu_signal_paths_match_the_cpu() -> None:
    spec = _line_spec()
    reference = Simulation()
    reference.configure_signal_grid(spec, [0.0, 1.0, 0.0])
    reference.step(0.25)
    for backend in (BackendKind.METAL, BackendKind.CUDA):
        if not backend_available(backend):
            continue
        simulation = Simulation(backend)
        simulation.configure_signal_grid(spec, [0.0, 1.0, 0.0])
        simulation.step(0.25)
        _assert_levels(simulation.signal_levels, reference.signal_levels)
        assert simulation.time == reference.time


def test_gpu_coupling_matches_the_cpu() -> None:
    for backend in BackendKind:
        if not backend_available(backend):
            continue
        simulation = Simulation(backend, species_count=1)
        simulation.configure_signal_grid(_line_spec(), [0.0, 1.0, 0.0])
        cell = CellInit()
        cell.position = Vec3(1.0, 0.0, 0.0)
        cell.growth_rate = 0.0
        cell.species = [1.0]
        cell_id = simulation.add_cell(cell)
        simulation.set_rate_plan(
            RatePlan(
                1,
                1,
                [
                    _instruction(RateOp.SIGNAL, first=0),
                    _instruction(RateOp.CONSTANT, value=0.0),
                ],
                [0],
                [1],
            )
        )
        simulation.step(0.25)
        # The cell's tent has radius 1.25, so the middle site weighs 0.64.
        assert math.isclose(simulation.cell(cell_id).species[0], 1.0 + 0.25 * 0.64, rel_tol=1.0e-6)
        _assert_levels(simulation.signal_levels, [1 / 7, 5 / 7, 1 / 7], 1.0e-5)


def test_native_coupling_handles_empty_grids_and_atomic_failure() -> None:
    for backend in BackendKind:
        if not backend_available(backend):
            continue
        empty = Simulation(backend)
        empty.configure_signal_grid(_line_spec(), [0.0, 1.0, 0.0])
        empty.set_rate_plan(RatePlan(0, 1, [_instruction(RateOp.CONSTANT, value=0.0)], [], [0]))
        empty.step(0.25)
        _assert_levels(empty.signal_levels, [1 / 7, 5 / 7, 1 / 7], 1.0e-5)

        failing = Simulation(backend, species_count=1)
        spec = _line_spec()
        spec.diffusion = [0.0]
        failing.configure_signal_grid(spec, [0.0, 0.0, 0.0])
        cell = CellInit()
        cell.position = Vec3(1.0, 0.0, 0.0)
        cell.growth_rate = 0.0
        cell.species = [2.0]
        cell_id = failing.add_cell(cell)
        failing.set_rate_plan(
            RatePlan(
                1,
                1,
                [
                    _instruction(RateOp.CONSTANT, value=0.0),
                    _instruction(RateOp.CONSTANT, value=-1.0),
                ],
                [0],
                [1],
            )
        )
        with pytest.raises(ValueError, match=r"negative|invalid"):
            failing.step(0.25)
        assert failing.cell(cell_id).species == [2.0]
        assert failing.signal_levels == [0.0, 0.0, 0.0]
        assert failing.time == 0.0


def _two_streams_through_a_bend(
    scheme: SignalAdvectionKind, backend: BackendKind = BackendKind.CPU
) -> tuple[Simulation, SignalGridSpec]:
    """Two streams side by side, turned through a right angle.

    A channel eight sites wide runs along x and then along y. The lower half
    of its inlet carries the signal at 1 and the upper half at 0, with almost
    no diffusion, so what blurs the boundary between them is the scheme.
    """

    count, width = 24, 8
    shape = GridShape()
    shape.x, shape.y, shape.z = count, count, 1
    spec = SignalGridSpec()
    spec.signal_count = 1
    spec.shape = shape
    spec.diffusion = [0.002]
    spec.advection_scheme = scheme
    spec.obstacles = [
        0 if y < width or x >= count - width else 1 for x in range(count) for y in range(count)
    ]
    inlet = spec.x_lower
    inlet.kind = GridBoundaryKind.FIXED
    inlet.values = [0.0]
    inlet.patches = [GridBoundaryPatch(GridFacePatch((0, 0), (width // 2, 1)), [1.0])]
    spec.x_lower = inlet
    outlet = spec.y_upper
    outlet.kind = GridBoundaryKind.FIXED
    outlet.values = [0.0]
    spec.y_upper = outlet
    ports = [
        FlowPort(GridFace.X_LOWER, GridFacePatch((0, 0), (width, 1)), FlowPortKind.SPEED, 1.0),
        FlowPort(
            GridFace.Y_UPPER,
            GridFacePatch((count - width, 0), (count, 1)),
            FlowPortKind.PRESSURE,
            0.0,
        ),
    ]
    simulation = Simulation(backend)
    spec.velocity_field = solve_port_flow_field(spec, ports, simulation=simulation).field
    simulation.configure_signal_grid(spec, [0.0] * (count * count))
    return simulation, spec


def _segregation_leaving_the_bend(simulation: Simulation, spec: SignalGridSpec) -> float:
    """How unmixed the two streams leave: one when side by side, zero when blended."""

    count, width = spec.shape.x, 8
    assert spec.velocity_field is not None
    levels = simulation.signal_levels
    shares: list[tuple[float, float]] = []
    for x in range(count - width, count):
        speed = spec.velocity_field.y_faces[x * (count + 1) + count - 1]
        shares.append((speed, levels[x * count + count - 2]))
    total = sum(speed for speed, _ in shares)
    mean = sum(speed * level for speed, level in shares) / total
    variance = sum(speed * (level - mean) ** 2 for speed, level in shares) / total
    return variance / (mean * (1.0 - mean))


@pytest.mark.parametrize("backend", [BackendKind.CPU, BackendKind.METAL, BackendKind.CUDA])
def test_van_leer_keeps_streams_apart_where_upwind_blends_them(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    kept: dict[SignalAdvectionKind, float] = {}
    for scheme in (SignalAdvectionKind.UPWIND, SignalAdvectionKind.VAN_LEER):
        simulation, spec = _two_streams_through_a_bend(scheme, backend)
        for _ in range(80):
            simulation.step(2.0)
        levels = simulation.signal_levels
        # Half of what enters is the signal, and no level leaves its range.
        assert min(levels) >= 0.0 and max(levels) <= 1.0 + 1.0e-4
        kept[scheme] = _segregation_leaving_the_bend(simulation, spec)
    # Upwind has blended most of the boundary away in one bend; van Leer keeps
    # the streams largely apart.
    assert kept[SignalAdvectionKind.UPWIND] < 0.45
    assert kept[SignalAdvectionKind.VAN_LEER] > 0.6

    reference, _ = _two_streams_through_a_bend(SignalAdvectionKind.VAN_LEER)
    candidate, _ = _two_streams_through_a_bend(SignalAdvectionKind.VAN_LEER, backend)
    for _ in range(10):
        reference.step(2.0)
        candidate.step(2.0)
    assert all(
        math.isclose(level, expected, rel_tol=1.0e-4, abs_tol=1.0e-4)
        for level, expected in zip(candidate.signal_levels, reference.signal_levels, strict=True)
    )


def test_the_advection_scheme_is_checked_saved_and_explains_a_step_too_long(
    tmp_path: Path,
) -> None:
    simulation, _ = _two_streams_through_a_bend(SignalAdvectionKind.VAN_LEER)
    for _ in range(5):
        simulation.step(2.0)
    path = tmp_path / "bend.msim"
    save_checkpoint(simulation, path)
    restored = load_simulation(path)
    assert '"advection_scheme": "van_leer"' in path.read_text(encoding="utf-8")
    for _ in range(5):
        simulation.step(2.0)
        restored.step(2.0)
    assert restored.signal_levels == simulation.signal_levels

    # A step that carries fluid across many sites does not settle under the
    # limited scheme, and the failure says what to do about it.
    hasty, _ = _two_streams_through_a_bend(SignalAdvectionKind.VAN_LEER)
    with pytest.raises(RuntimeError, match="under the van Leer scheme, shorten the step"):
        for _ in range(40):
            hasty.step(200.0)
    patient, _ = _two_streams_through_a_bend(SignalAdvectionKind.UPWIND)
    for _ in range(3):
        patient.step(200.0)


@pytest.mark.parametrize("scheme", list(SignalAdvectionKind))
def test_streams_in_a_straight_channel_mix_at_the_rate_diffusion_sets(
    scheme: SignalAdvectionKind,
) -> None:
    # Two streams enter side by side and run along a channel aligned with the
    # grid. Across the flow only diffusion acts, so the slowest mode of the
    # difference between them, half a cosine across the width, decays along
    # the channel at a known rate: pi^2 D / (U W^2) per unit length for speed
    # U and width W, or with the lattice's own diffusion operator
    # 2 D (1 - cos(pi h / W)) / (U h^2).
    width, length, diffusivity, speed = 8, 80, 0.12, 1.0
    shape = GridShape()
    shape.x, shape.y, shape.z = width, length, 1
    spec = SignalGridSpec()
    spec.signal_count = 1
    spec.shape = shape
    spec.diffusion = [diffusivity]
    spec.advection_scheme = scheme
    inlet = spec.y_lower
    inlet.kind = GridBoundaryKind.FIXED
    inlet.values = [0.0]
    inlet.patches = [GridBoundaryPatch(GridFacePatch((0, 0), (width // 2, 1)), [1.0])]
    spec.y_lower = inlet
    outlet = spec.y_upper
    outlet.kind = GridBoundaryKind.FIXED
    outlet.values = [0.5]
    spec.y_upper = outlet
    ports = [
        FlowPort(GridFace.Y_LOWER, GridFacePatch((0, 0), (width, 1)), FlowPortKind.SPEED, speed),
        FlowPort(GridFace.Y_UPPER, GridFacePatch((0, 0), (width, 1)), FlowPortKind.PRESSURE, 0.0),
    ]
    simulation = Simulation()
    spec.velocity_field = solve_port_flow_field(spec, ports, simulation=simulation).field
    simulation.configure_signal_grid(spec, [0.5] * (width * length))
    for _ in range(150):
        simulation.step(2.0)
    levels = simulation.signal_levels

    def amplitude(along: int) -> float:
        return sum(
            levels[x * length + along] * math.cos(math.pi * (x + 0.5) / width) for x in range(width)
        )

    measured = math.log(amplitude(10) / amplitude(60)) / 50.0
    lattice = 2.0 * diffusivity * (1.0 - math.cos(math.pi / width)) / speed
    continuum = math.pi**2 * diffusivity / (speed * width**2)
    assert math.isclose(measured, lattice, rel_tol=0.02)
    assert math.isclose(measured, continuum, rel_tol=0.04)
    # The streams are still far from blended where the rate is measured.
    assert amplitude(60) > 0.5


# A wall one site thick, thinner than a cell's tent, parts two channels up to an
# open end. A cell slides along it past the end. The share of what it releases
# that lands beyond the wall follows its place without a jump.
@pytest.mark.parametrize("backend", list(BackendKind))
def test_what_a_cell_reaches_past_a_wall_changes_without_a_jump(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    h, along, across = 0.25, 48, 16
    spec = SignalGridSpec()
    shape = GridShape()
    shape.x, shape.y, shape.z = along, across, 1
    spec.shape, spec.signal_count, spec.diffusion = shape, 1, [0.0]
    spec.spacing = Vec3(h, h, h)
    wall = across // 2
    spec.obstacles = [
        int(y == wall and x < along // 2) for x in range(along) for y in range(across)
    ]

    def beyond(x: float) -> float:
        simulation = Simulation(backend)
        simulation.configure_signal_grid(spec, [0.0] * spec.level_count)
        simulation.set_rate_plan(
            RatePlan(0, 1, [_instruction(RateOp.CONSTANT, value=1.0)], [], [0])
        )
        cell = CellInit()
        cell.position, cell.growth_rate = Vec3(x, (wall - 1) * h, 0), 0
        simulation.add_cell(cell)
        simulation.step(0.01)
        levels = np.asarray(simulation.signal_levels).reshape(along, across)
        return float(levels[:, wall + 1 :].sum() / levels.sum())

    # From where the tent ends short of the opening to where the wall is behind.
    shares = [beyond(x) for x in np.linspace(3.5, 8.0, 46)]
    assert all(share > 0 for share in shares)
    assert max(abs(after - before) for before, after in pairwise(shares)) < 0.02
