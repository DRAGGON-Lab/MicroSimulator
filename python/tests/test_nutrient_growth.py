import json
import math
from pathlib import Path
from typing import cast

import microsimulator as ms
import numpy as np
import pytest


@pytest.fixture(params=list(ms.BackendKind), ids=lambda kind: kind.name.lower())
def backend(request: pytest.FixtureRequest) -> ms.BackendKind:
    selected = cast(ms.BackendKind, request.param)
    if not ms.backend_available(selected):
        pytest.skip(f"{selected.name} device unavailable")
    return selected


def grid(sites: int = 1, diffusion: float = 0.0) -> ms.SignalGridSpec:
    spec = ms.SignalGridSpec()
    shape = ms.GridShape()
    shape.x = sites
    spec.shape = shape
    spec.signal_count = 1
    spec.diffusion = [diffusion]
    spec.advection = [ms.Vec3()]
    spec.integration = ms.SignalIntegrationKind.BACKWARD_EULER
    spec.solver.relative_tolerance = 1e-7
    return spec


def cell(length: float = 2.0, rate: float = 0.4, x: float = 0.0) -> ms.CellInit:
    rod = ms.CellInit()
    rod.length, rod.radius, rod.growth_rate = length, 0.5, rate
    rod.position = ms.Vec3(x, 0.0, 0.0)
    return rod


@pytest.mark.parametrize("contact", [False, True])
def test_exponential_biomass_including_sphere(backend: ms.BackendKind, contact: bool) -> None:
    sim = ms.Simulation(backend)
    sim.growth_law = ms.GrowthLaw.BIOMASS
    for x, length in ((0.0, 0.0), (10.0, 2.0)):
        sim.add_cell(cell(length, x=x))
    for dt in (0.0, 0.1, 0.2):
        if contact:
            sim.step(dt, ms.ContactDynamicsParameters())
        else:
            sim.step(dt)
    for rod, birth in zip(sim.cells(), (1.0, 3.0), strict=True):
        assert math.isclose(rod.length + 1, birth * math.exp(0.4 * 0.3), rel_tol=2e-6)


def test_competing_rods_conserve_substrate_and_restart(
    backend: ms.BackendKind, tmp_path: Path
) -> None:
    sim = ms.Simulation(backend)
    sim.configure_signal_grid(grid(), [0.01])
    sim.nutrient_growth = ms.NutrientGrowth(0, 0.02, 2)
    assert sim.growth_law == ms.GrowthLaw.BIOMASS
    for _ in range(2):
        sim.add_cell(cell())
    sim.step(0.5)
    first, second = sim.cells()
    assert first.length == second.length > 2
    consumed = math.pi / 4 * (first.length - 2)
    assert math.isclose(sim.signal_levels[0] + consumed, 0.01, abs_tol=2e-8)
    report = sim.last_nutrient_report
    assert report is not None
    assert math.isclose(report.consumed_amount, consumed, abs_tol=1e-8)
    assert math.isclose(
        report.consumed_amount + report.refunded_amount, report.reserved_amount, rel_tol=1e-6
    )
    path = tmp_path / "competition.json"
    ms.save_checkpoint(sim, path)
    restart = ms.load_checkpoint(path, backend=backend)
    assert restart.nutrient_growth is not None and restart.nutrient_growth.yield_volume == 2
    for runner in (sim, restart):
        runner.step(0.25)
    assert sim.signal_levels == restart.signal_levels
    assert sim.cell(1).length == restart.cell(1).length
    with pytest.raises(ValueError, match="biomass"):
        sim.growth_law = ms.GrowthLaw.CENTERLINE
    sim.nutrient_growth = None
    sim.growth_law = ms.GrowthLaw.CENTERLINE


def test_fed_stalled_rod_settles_refund_through_transport(backend: ms.BackendKind) -> None:
    sim = ms.Simulation(backend)
    spec = grid(5, 8)
    reservoir = ms.GridBoundary()
    reservoir.kind, reservoir.values = ms.GridBoundaryKind.FIXED, [1.0]
    spec.x_lower = spec.x_upper = reservoir
    sim.configure_signal_grid(spec, [1.0] * 5)
    sim.nutrient_growth = ms.NutrientGrowth(0, 0.01, 0.02)
    sim.add_cell(cell(rate=0.8, x=2.0))
    for sign in (-1, 1):
        wall = ms.PlaneConstraintInit()
        wall.point = ms.Vec3(2 + sign * 1.5, 0, 0)
        wall.inward_normal = ms.Vec3(-sign, 0, 0)
        sim.add_plane_constraint(wall)
    dynamics, contacts, walls = ms.MechanicsConfig(
        growth_law="linear", growth_stall_load=0.05
    ).native_parameters()
    sim.step(0.5, dynamics, contacts, walls)
    levels = sim.signal_levels
    report = sim.last_nutrient_report
    assert report is not None
    assert report.refunded_amount > 0.1
    assert max(levels) <= 1.0001
    assert min(levels) >= 0
    # The native fixed ghost site is one grid spacing from its neighbor.
    influx = 0.5 * 8 * (2 - levels[0] - levels[-1])
    consumed = math.pi / 4 * (sim.cell(1).length - 2) / 0.02
    assert math.isclose(sum(levels) + consumed, 5 + influx, abs_tol=4e-4)


def test_failed_step_preserves_report_cells_field_and_time(backend: ms.BackendKind) -> None:
    sim = ms.Simulation(backend)
    sim.configure_signal_grid(grid(), [1.0])
    sim.nutrient_growth = ms.NutrientGrowth(0, 0.1, 2)
    index = sim.add_cell(cell())
    sim.step(0.1)
    assert sim.last_nutrient_report is not None
    before = (
        sim.time,
        sim.cell(index).length,
        sim.signal_levels,
        sim.last_nutrient_report.consumed_amount,
    )
    sim.set_cell_attributes(index, -0.1, 0)
    with pytest.raises(ValueError, match="nonnegative"):
        sim.step(0.1, ms.ContactDynamicsParameters())
    assert before == (
        sim.time,
        sim.cell(index).length,
        sim.signal_levels,
        sim.last_nutrient_report.consumed_amount,
    )


def test_banded_implicit_field_against_double_precision(backend: ms.BackendKind) -> None:
    spec = grid(3, 120)
    spec.shape.y = 3
    spec.spacing = ms.Vec3(1, 2, 1)
    spec.obstacles = [0, 0, 0, 0, 1, 0, 0, 0, 0]
    spec.y_lower.kind = ms.GridBoundaryKind.FIXED
    spec.y_lower.values = [2]
    rates = ms.SignalGridAffineReaction()
    rates.source_rates = [0.0, 0.2, 0, 0, 0, 0.4, 0, 0.1, 0]
    rates.loss_rates = [0.0, 0.1, 0, 0, 0, 0.2, 0, 0.2, 0]
    spec.reaction = rates
    initial = np.linspace(0.1, 0.9, 9)
    initial[4] = 0
    rhs = initial + np.array(rates.source_rates)
    matrix = np.diag(1 + np.array(rates.loss_rates))
    for i in range(9):
        x, y = divmod(i, 3)
        if i == 4:
            continue
        if y == 0:
            matrix[i, i] += 30
            rhs[i] += 60
        for a, b, c in ((x - 1, y, 120), (x + 1, y, 120), (x, y - 1, 30), (x, y + 1, 30)):
            j = 3 * a + b
            if 0 <= a < 3 and 0 <= b < 3 and j != 4:
                matrix[i, i] += c
                matrix[i, j] -= c
    sim = ms.Simulation(backend)
    sim.configure_signal_grid(spec, initial.tolist())
    sim.nutrient_growth = ms.NutrientGrowth(0, 1, 1)
    sim.add_cell(cell(length=0, rate=0))
    sim.step(1)
    assert sim.last_nutrient_report is not None
    assert sim.last_nutrient_report.transport_solver == "banded"
    np.testing.assert_allclose(
        sim.signal_levels, np.linalg.solve(matrix, rhs), rtol=3e-6, atol=1e-6
    )


def test_v11_source_checkpoint_preserves_legacy_law(tmp_path: Path) -> None:
    fixture = Path(__file__).parent / "fixtures" / "centerline-v11.json"
    sim = ms.load_checkpoint(fixture)
    assert sim.growth_law == ms.GrowthLaw.CENTERLINE and sim.nutrient_growth is None
    sim.step(1)
    assert sim.cell(1).length == 2.5
    doc = json.loads(fixture.read_text())
    doc["simulation"]["world"]["cells"][0]["length"] = 3
    damaged = tmp_path / "damaged.json"
    damaged.write_text(json.dumps(doc))
    with pytest.raises(ms.CheckpointError, match="digest"):
        ms.load_checkpoint(damaged)
