"""One growing cell, for ``microsimulator run``.

The ``initial_length`` and ``growth_rate`` model parameters set the cell's
length and its elongation rate.
"""

from __future__ import annotations

import random

import microsimulator as ms


def _number(context: ms.ModelContext, name: str, default: float) -> float:
    value = context.parameters.get(name, default)
    if not isinstance(value, int | float) or isinstance(value, bool):
        raise ValueError(f"parameter {name!r} must be a number")
    return float(value)


def build(context: ms.ModelContext) -> ms.Model:
    # The founder's place is drawn once, from the run's seed.
    x = random.Random(context.seed).uniform(-0.1, 0.1)
    cell = ms.Strain("cell").grows(_number(context, "growth_rate", 0.2))
    founder = ms.Founder(position=(x, 0.0, 0.0), length=_number(context, "initial_length", 4.0))
    return (
        ms.Model.builder("batch model")
        .on(context.on)
        .seed(context.seed)
        .inoculate(cell, [founder])
        .without_mechanics()
        .build()
    )
