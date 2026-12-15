"""Check division timing and the biomass reported alongside the cell count."""

import json
import math

import microsimulator as ms
import numpy as np


def test_compression_preserves_biomass_without_growth() -> None:
    walls = [
        ms.PlaneConstraintInit(inward_normal=(-side, 0, 0), point=(1.4 * side, 0, 0))
        for side in (-1, 1)
    ]
    model = (
        ms.Model.builder("compression")
        .inside(ms.Chamber(planes=walls))
        .mechanics(ms.Mechanics(axial_stiffness=100))
        .inoculate(ms.Strain("rod").grows(0), [ms.Founder(length=2, radius=0.5)])
        .build()
    )
    session = ms.Session(model.definition, time_step=0.1)
    before = json.loads(session.frame(growth=True)[0])
    session.step()
    after = json.loads(session.frame(growth=True)[0])
    assert after["scene"]["frame"]["cells"][0]["length"] < 2
    assert math.isclose(before["biomass"], 0.75 * math.pi, rel_tol=1e-6)
    assert math.isclose(after["biomass"], before["biomass"], rel_tol=1e-6)


def test_division_preserves_biomass_without_mechanics() -> None:
    strain = ms.Strain("rod").grows(0).divides_when(ms.cell.length >= 3)
    model = (
        ms.Model.builder("division")
        .without_mechanics()
        .inoculate(strain, [ms.Founder(length=4)])
        .build()
    )
    session = ms.Session(model.definition, time_step=0.1)
    before = json.loads(session.frame(growth=True)[0])
    session.step()
    after = json.loads(session.frame(growth=True)[0])
    assert session.cell_count == 2
    assert "growth" not in after
    assert math.isclose(after["biomass"], before["biomass"], rel_tol=1e-6)


def test_growth_continues_between_synchronized_divisions() -> None:
    # Identical cells have identical cycle lengths. No special population
    # limit applies at a power of two, even when a whole generation divides.
    strain = ms.Strain("uniform").grows(1).divides_at(3)
    model = (
        ms.Model.builder("synchronous")
        .without_mechanics()
        .inoculate(strain, [ms.Founder(length=3)])
        .build()
    )
    while model.cell_count < 4096 and model.completed_steps < 300:
        model.step(0.1)
    assert model.cell_count == 4096
    lengths = model.lengths().copy()
    model.step(0.1)
    assert model.cell_count == 4096
    assert model.last_step.divisions == 0
    assert np.all(model.lengths() > lengths)
    for _ in range(20):
        model.step(0.1)
        if model.last_step.divisions:
            break
    assert model.last_step.divisions == 4096
    assert model.cell_count == 8192


def test_staggered_births_cross_a_capacity_boundary_one_at_a_time() -> None:
    strain = ms.Strain("staggered").grows(1).divides_when(ms.cell.length >= 3)
    founders = [ms.Founder(length=1.5)] * 4093
    founders.extend([ms.Founder(length=3), ms.Founder(length=2.9)])
    model = ms.Model.builder("staggered").without_mechanics().inoculate(strain, founders).build()
    assert model.cell_count == 4095
    for count in (4096, 4097):
        model.step(0.05)
        assert model.last_step.divisions == 1
        assert model.cell_count == count
        assert len(model.ids()) == count
