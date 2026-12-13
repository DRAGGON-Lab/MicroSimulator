"""Check population and biomass independently of contact forces and rendering."""

import microsimulator as ms
import numpy as np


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
