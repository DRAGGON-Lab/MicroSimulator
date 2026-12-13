"""Segregation of two incompatible plasmids held as whole copy numbers.

Every cell holds ``copies_per_cell`` plasmids in all, some of kind A and the
rest of kind B. Before a cell divides each copy is duplicated, and the copies
are dealt at random so that each daughter again holds ``copies_per_cell``.
Chance alone therefore drives lineages toward holding one kind only, and a
cell that has lost a kind never regains it.
"""

from __future__ import annotations

from collections.abc import Mapping

import microsimulator as ms
from microsimulator.checkpoint import JSONValue


def _copies(parameters: Mapping[str, JSONValue]) -> int:
    value = parameters.get("copies_per_cell", 10)
    if not isinstance(value, int) or isinstance(value, bool) or value < 2 or value > 1_000:
        raise ValueError("copies_per_cell must be an integer in [2, 1000]")
    return value


def build(context: ms.ModelContext) -> ms.Model:
    copies_per_cell = _copies(context.parameters)
    # The copy numbers are cell properties: whole counts that growth does not
    # dilute. The fractions are species, shown for inspection only.
    a = ms.Property("A copies")
    b = ms.Property("B copies")
    a_fraction = ms.Species("A fraction")
    b_fraction = ms.Species("B fraction")

    def strain(name: str) -> ms.Strain:
        return (
            ms.Strain(name)
            .with_radius(0.5)
            .grows(1.0)
            .divides_at(ms.uniform(3.5, 4.0))
            .partitioning([a, b])
            .reports(a_fraction, a / copies_per_cell)
            .reports(b_fraction, b / copies_per_cell)
        )

    # A cell's strain names what it holds, so that the colony's sectors show
    # by strain: both kinds, or one kind only.
    only_a = strain("A only")
    only_b = strain("B only")
    first_count = copies_per_cell // 2
    mixed = (
        strain("both plasmids")
        .starting_with(a, first_count)
        .starting_with(b, copies_per_cell - first_count)
        .becomes(only_a, ms.when(b == 0))
        .becomes(only_b, ms.when(a == 0))
    )
    return (
        ms.Model.builder("plasmid segregation")
        .on(context.on)
        .seed(context.seed)
        .division_orientation(ms.surface_colony_turn())
        .inoculate(mixed, [ms.Founder(length=3.5)])
        .inoculate(only_a)
        .inoculate(only_b)
        .reserving(100_000)
        .build()
    )
