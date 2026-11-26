"""Numerical acceptance checks independent of the large experimental archives."""

import numpy as np
import pytest
from chamber import RADIUS, YIELD, DepthField, advance
from microsimulator import (
    CellInit,
    ContactDynamicsParameters,
    GrowthLoadLaw,
    PlaneConstraintInit,
    Simulation,
    Vec3,
)
from microsimulator.biomass import biomass_volume


def two_rods(feed, steps, *, confine=False):
    sim = Simulation()
    params = ContactDynamicsParameters()
    field = DepthField(4.0, 1.0, 2, 2.0, feed, 1 / 120 / steps)
    for position in (-1.1, 1.1):
        cell = CellInit()
        cell.length, cell.radius = 2.0, RADIUS
        cell.position = Vec3(position, 0, 0)
        cell.direction = Vec3(1, 0, 0)
        sim.add_cell(cell)
    if confine:
        params.growth.law = GrowthLoadLaw.LINEAR
        params.growth.stall_load = 0.001
        for sign in (-1, 1):
            wall = PlaneConstraintInit()
            wall.point = Vec3(sign * 2.36, 0, 0)
            wall.inward_normal = Vec3(-sign, 0, 0)
            sim.add_plane_constraint(wall)
    start = sum(biomass_volume(c.length, c.radius) for c in sim.cells())
    for _ in range(steps):
        old = sim
        previous = [(c.length, c.position.x) for c in old.cells()]
        sim, _ = advance(sim, params, field, sim.cells(), np.array([1, 1]))
        assert [(c.length, c.position.x) for c in old.cells()] == previous
    end = sum(biomass_volume(c.length, c.radius) for c in sim.cells())
    assert min(field.c) >= 0
    assert (end - start) == pytest.approx(field.consumed * YIELD, abs=1e-9)
    assert field.budget_error <= max(1.0, abs(field.supplied)) * 1e-10
    return end - start, sim.cells()


def test_two_contacting_rods_share_depleted_bin():
    coarse, _ = two_rods(200.0, 4)
    fine, cells = two_rods(200.0, 8)
    assert fine > 0
    assert abs(coarse - fine) < 0.05 * fine
    assert cells[1].position.x - cells[0].position.x > 2.2
    assert all(c.length > 2 for c in cells)


def test_limits_of_coupled_growth():
    dry, _ = two_rods(0.0, 2)
    poor, _ = two_rods(200.0, 4)
    rich, _ = two_rods(1e5, 4)
    stalled, _ = two_rods(1e5, 4, confine=True)
    assert dry == 0
    assert poor < rich
    assert stalled < 0.1 * rich


def test_field_returns_unused_nutrient_and_rejects_overdraft():
    field = DepthField(4.0, 1.0, 2, 2.0, 200.0, 1 / 120)
    bins = np.array([1, 1])
    c, reserve = field.reserve(bins, np.array([4000.0, 8000.0]))
    assert reserve[1] == pytest.approx(2 * reserve[0])
    with pytest.raises(RuntimeError, match="allocation"):
        field.settle(bins, c, reserve, reserve + 1)
    assert np.all(field.c == 200.0)
    field.settle(bins, c, reserve, np.zeros(2))
    assert np.allclose(field.c, 200.0)


def test_projected_uptake_conserves_each_rod_area_on_refinement():
    pytest.importorskip("scipy")
    pytest.importorskip("PIL")
    from hornung_chamber import PORT_LENGTH, cell_grid_weights

    cell = CellInit()
    cell.position = Vec3(0.15, PORT_LENGTH + 0.3, 0.5)
    cell.direction = Vec3(0.6, 0.8, 0)
    cell.radius, cell.length = 0.43, 2.7
    area = 2 * cell.radius * cell.length + np.pi * cell.radius**2
    for h in (2.0, 1.0, 0.5):
        nx, ny = round(50 / h), round(60 / h)
        sites, weights = cell_grid_weights([cell], h, nx, ny)
        assert weights.sum() == pytest.approx(area)
        assert np.all(weights >= 0)
        assert sites.min() >= 0 and sites.max() < nx * ny
