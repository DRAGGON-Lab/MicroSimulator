"""Contact-dependent plasmid conjugation.

A recipient colony and a donor colony grow toward each other. Where they
meet, a recipient that touches a cell carrying the plasmid may receive it and
become a transconjugant, which passes the plasmid on in the same way. The
``transfer_probability`` model parameter is the chance of transfer per step
for each such neighbor.
"""

from __future__ import annotations

import math
from collections.abc import Mapping

import microsimulator as ms
from microsimulator.checkpoint import JSONValue


def _probability(parameters: Mapping[str, JSONValue]) -> float:
    value = parameters.get("transfer_probability", 0.1)
    if (
        not isinstance(value, int | float)
        or isinstance(value, bool)
        or not math.isfinite(value)
        or value < 0.0
        or value > 1.0
    ):
        raise ValueError("transfer_probability must be finite and in [0, 1]")
    return float(value)


def _strain(name: str) -> ms.Strain:
    # A cell divides once it has grown by a length drawn for it at birth:
    # 1.9 on average, and never less than 0.1.
    return (
        ms.Strain(name)
        .with_radius(0.4)
        .grows(1.0)
        .divides_after_adding(ms.normal(1.9, 0.45).at_least(0.1))
    )


def build(context: ms.ModelContext) -> ms.Model:
    transfer_probability = _probability(context.parameters)
    donor = _strain("donor")
    transconjugant = _strain("transconjugant")
    recipient = _strain("recipient").becomes(
        transconjugant, ms.on_contact_with([donor, transconjugant], transfer_probability)
    )
    return (
        ms.Model.builder("conjugation")
        .on(context.on)
        .seed(context.seed)
        .division_orientation(ms.surface_colony_turn())
        .inoculate(recipient, [ms.Founder(position=(-5.0, 0.0, 0.0), length=1.9)])
        .inoculate(donor, [ms.Founder(position=(5.0, 0.0, 0.0), length=1.9)])
        .inoculate(transconjugant)
        .reserving(50_000)
        .build()
    )
