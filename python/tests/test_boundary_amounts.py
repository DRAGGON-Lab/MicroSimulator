"""What a transport step reports as entering the grid through its boundaries."""

from __future__ import annotations

import math

import microsimulator as ms
import pytest

_INTEGRATIONS = [
    ms.SignalIntegrationKind.FORWARD_EULER,
    ms.SignalIntegrationKind.BACKWARD_EULER,
    ms.SignalIntegrationKind.CRANK_NICOLSON,
]
_SCHEMES = [ms.SignalAdvectionKind.UPWIND, ms.SignalAdvectionKind.VAN_LEER]


def _fixed(values: list[float]) -> ms.GridBoundary:
    boundary = ms.GridBoundary()
    boundary.kind = ms.GridBoundaryKind.FIXED
    boundary.values = values
    return boundary


def _duct(
    integration: ms.SignalIntegrationKind, scheme: ms.SignalAdvectionKind
) -> ms.SignalGridSpec:
    """A duct along y with a pillar, two signals, and a patch on its inlet."""
    shape = ms.GridShape()
    shape.x, shape.y, shape.z = 6, 12, 2
    spec = ms.SignalGridSpec()
    spec.signal_count = 2
    spec.shape = shape
    spec.spacing = ms.Vec3(1.0, 0.5, 0.75)
    spec.diffusion = [0.4, 0.05]
    spec.advection = [ms.Vec3(), ms.Vec3()]
    spec.integration = integration
    spec.advection_scheme = scheme
    inlet = _fixed([1.0, 0.25])
    inlet.patches = [ms.GridBoundaryPatch(ms.GridFacePatch((0, 0), (3, 2)), [3.0, 0.0])]
    spec.y_lower = inlet
    spec.y_upper = _fixed([0.0, 0.5])
    obstacles = [0] * (6 * 12 * 2)
    for x in (2, 3):
        for y in (5, 6):
            for z in (0, 1):
                obstacles[(x * 12 + y) * 2 + z] = 1
    spec.obstacles = obstacles
    solver = ms.SignalSolveParameters()
    solver.absolute_tolerance = 1.0e-7
    solver.relative_tolerance = 1.0e-7
    solver.max_iterations = 20_000
    spec.solver = solver
    return spec


def _totals(spec: ms.SignalGridSpec, levels: list[float]) -> list[float]:
    """The amount of each signal in the grid."""
    sites = len(levels) // spec.signal_count
    volume = spec.voxel_volume
    return [
        volume * math.fsum(levels[signal * sites : (signal + 1) * sites])
        for signal in range(spec.signal_count)
    ]


@pytest.mark.parametrize("backend", list(ms.BackendKind))
@pytest.mark.parametrize("integration", _INTEGRATIONS)
@pytest.mark.parametrize("scheme", _SCHEMES)
def test_the_amounts_through_the_boundaries_are_the_change_in_the_grid(
    backend: ms.BackendKind,
    integration: ms.SignalIntegrationKind,
    scheme: ms.SignalAdvectionKind,
) -> None:
    if not ms.backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    spec = _duct(integration, scheme)
    simulation = ms.Simulation(backend)
    parameters = ms.DepthAveragedFlowParameters()
    parameters.mean_inlet_speed = 0.8
    spec.velocity_field = simulation.solve_depth_averaged_flow(spec, [], parameters).field
    levels = [0.0 if solid else 0.2 for solid in spec.obstacles] * 2
    simulation.configure_signal_grid(spec, levels)
    grid_spec = spec
    offsets = ms.signal_boundary_region_offsets(grid_spec)
    assert offsets == [0, 1, 2, 4, 5, 6]
    regions = ms.signal_boundary_region_count(grid_spec)
    assert regions == 7

    dt = 0.02
    entered = [0.0, 0.0]
    before = _totals(grid_spec, simulation.signal_levels)
    for _ in range(25):
        start = _totals(grid_spec, simulation.signal_levels)
        simulation.step(dt)
        report = simulation.last_signal_solve_report
        assert report is not None
        amounts = report.boundary_amounts
        assert len(amounts) == regions * 2
        step_in = [math.fsum(amounts[signal::2]) for signal in range(2)]
        end = _totals(grid_spec, simulation.signal_levels)
        for signal in range(2):
            # A step changes the grid by what its boundaries carried.
            assert math.isclose(
                end[signal] - start[signal], step_in[signal], rel_tol=2.0e-4, abs_tol=2.0e-5
            )
            entered[signal] += step_in[signal]
        # Closed faces and the outside of solid sites carry nothing.
        for region in (0, 1, 5, 6):
            assert amounts[2 * region : 2 * region + 2] == [0.0, 0.0]
        # The inlet's patch holds more of the first signal than the level
        # inside, and none of the second.
        assert amounts[2 * 3] > 0.0
    after = _totals(grid_spec, simulation.signal_levels)
    for signal in range(2):
        assert math.isclose(
            after[signal] - before[signal], entered[signal], rel_tol=2.0e-4, abs_tol=1.0e-4
        )
        assert abs(entered[signal]) > 1.0e-2


def test_a_reservoir_at_the_level_inside_exchanges_nothing_without_flow() -> None:
    spec = _duct(ms.SignalIntegrationKind.BACKWARD_EULER, ms.SignalAdvectionKind.UPWIND)
    spec.y_lower = _fixed([0.5, 0.5])
    spec.y_upper = _fixed([0.5, 0.5])
    simulation = ms.Simulation()
    simulation.configure_signal_grid(spec, [0.0 if solid else 0.5 for solid in spec.obstacles] * 2)
    simulation.step(0.1)
    report = simulation.last_signal_solve_report
    assert report is not None
    assert all(abs(amount) < 1.0e-9 for amount in report.boundary_amounts)
