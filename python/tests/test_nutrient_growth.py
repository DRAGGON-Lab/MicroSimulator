import json
import math
from pathlib import Path

import microsimulator as ms
import pytest


@pytest.fixture(params=list(ms.BackendKind), ids=lambda kind: kind.name.lower())
def backend(request):
    if not ms.backend_available(request.param):
        pytest.skip(f"{request.param.name} device unavailable")
    return request.param


def grid(sites=1, diffusion=0.0):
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


def cell(length=2.0, rate=0.4, x=0.0):
    rod = ms.CellInit()
    rod.length, rod.radius, rod.growth_rate = length, 0.5, rate
    rod.position = ms.Vec3(x, 0.0, 0.0)
    return rod


@pytest.mark.parametrize("contact", [False, True])
def test_exponential_biomass_including_sphere(backend, contact):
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
        assert rod.length + 1 == pytest.approx(birth * math.exp(0.4 * 0.3), rel=2e-6)


def test_competing_rods_conserve_substrate_and_restart(backend, tmp_path):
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
    assert sim.signal_levels[0] + consumed == pytest.approx(0.01, abs=2e-8)
    report = sim.last_nutrient_report
    assert report.consumed_amount == pytest.approx(consumed, abs=1e-8)
    assert report.consumed_amount + report.refunded_amount == pytest.approx(report.reserved_amount)
    path = tmp_path / "competition.json"
    ms.save_checkpoint(sim, path)
    restart = ms.load_checkpoint(path, backend=backend)
    assert restart.nutrient_growth.yield_volume == 2
    for runner in (sim, restart):
        runner.step(0.25)
    assert sim.signal_levels == restart.signal_levels
    assert sim.cell(1).length == restart.cell(1).length
    with pytest.raises(ValueError, match="biomass"):
        sim.growth_law = ms.GrowthLaw.CENTERLINE
    sim.nutrient_growth = None
    sim.growth_law = ms.GrowthLaw.CENTERLINE


def test_fed_stalled_rod_settles_refund_through_transport(backend):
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
    assert report.refunded_amount > 0.1
    assert max(levels) <= 1.0001
    assert min(levels) >= 0
    # The native fixed ghost site is one grid spacing from its neighbor.
    influx = 0.5 * 8 * (2 - levels[0] - levels[-1])
    consumed = math.pi / 4 * (sim.cell(1).length - 2) / 0.02
    assert sum(levels) + consumed == pytest.approx(5 + influx, abs=4e-4)


def test_failed_step_preserves_report_cells_field_and_time(backend):
    sim = ms.Simulation(backend)
    sim.configure_signal_grid(grid(), [1.0])
    sim.nutrient_growth = ms.NutrientGrowth(0, 0.1, 2)
    index = sim.add_cell(cell())
    sim.step(0.1)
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


def test_v11_source_checkpoint_preserves_legacy_law(tmp_path):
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
