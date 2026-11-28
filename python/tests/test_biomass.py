"""The volume a cell's contents are diluted in, through division and through growth."""

from __future__ import annotations

import math
from pathlib import Path

import microsimulator as ms
import pytest


def _biomass_volume(length: float, radius: float) -> float:
    """pi r^2 (length + 2 r): the measure division conserves and species are diluted in."""

    return math.pi * radius * radius * (length + 2.0 * radius)


def _capsule_volume(length: float, radius: float) -> float:
    """The geometric volume of a capsule, which is not the biomass measure."""

    return _biomass_volume(length, radius) - (2.0 / 3.0) * math.pi * radius**3


@pytest.mark.parametrize("fraction", [0.2, 0.5, 0.8])
def test_division_preserves_biomass_and_intracellular_amount(fraction: float) -> None:
    simulation = ms.Simulation(species_count=1)
    cell = ms.CellInit()
    cell.length, cell.radius, cell.species = 6, 0.5, [3]
    parent = simulation.add_cell(cell)
    initial = _biomass_volume(cell.length, cell.radius)
    daughters = [simulation.cell(i) for i in simulation.divide(parent, fraction)]
    assert math.isclose(
        sum(_biomass_volume(c.length, c.radius) for c in daughters), initial, rel_tol=1e-6
    )
    assert math.isclose(
        sum(c.species[0] * _biomass_volume(c.length, c.radius) for c in daughters),
        3 * initial,
        rel_tol=1e-6,
    )
    assert sum(_capsule_volume(c.length, c.radius) for c in daughters) < _capsule_volume(
        cell.length, cell.radius
    )


@pytest.mark.parametrize("backend", list(ms.BackendKind))
@pytest.mark.parametrize("integration", list(ms.SignalIntegrationKind))
def test_realized_growth_consumes_exactly_its_yield_on_every_backend(
    backend: ms.BackendKind, integration: ms.SignalIntegrationKind, tmp_path: Path
) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    nutrient = ms.Signal("nutrient")
    marker = ms.Species("marker")
    # One voxel of medium, 4 on a side, that nothing enters or leaves.
    bath = (
        ms.Chamber(lattice=ms.Lattice(origin=(-2, -2, -2), shape=(1, 1, 1), spacing=(4, 4, 4)))
        .carrying(nutrient, ms.Medium(initial=10.0))
        .integrating(integration)
    )
    cell = (
        ms.Strain("cell")
        .grows(0.7)
        .consumes(nutrient, ms.growth_yield(0.4))
        .expresses(marker, 0.0)
        .starting_with(marker, 3.0)
    )
    model = (
        ms.Model.builder("biomass")
        .on(ms.Backend(backend))
        .inside(bath)
        .inoculate(cell, [ms.Founder(length=2.0, radius=0.5)])
        .without_mechanics()
        .build()
    )
    initial = _biomass_volume(2.0, 0.5)
    voxel_volume = 4.0**3
    for dt in [0, 0.03, 0.1, 0.2]:
        model.step(dt)
        volume = _biomass_volume(float(model.lengths()[0]), float(model.radii()[0]))
        consumed = (10 - float(model.field(nutrient)[0, 0, 0])) * voxel_volume
        assert math.isclose(0.4 * consumed, volume - initial, abs_tol=3e-5)
        # Growth dilutes a species that nothing makes: its amount stays.
        assert math.isclose(float(model.levels(marker)[0]) * volume, 3 * initial, rel_tol=2e-6)
    assert float(model.lengths()[0]) > 2.0

    model.save(tmp_path / "biomass.json")
    restored = ms.Model.load(tmp_path / "biomass.json", ms.Backend(backend))
    model.step(0.02)
    restored.step(0.02)
    assert restored.simulation.signal_levels == model.simulation.signal_levels
