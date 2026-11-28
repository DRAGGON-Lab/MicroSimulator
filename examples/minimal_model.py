"""A minimal model: one strain that grows at a constant rate and divides.

The ``division_length`` model parameter is the length a cell divides at, and
``initial_length`` is the founder's length.
"""

from __future__ import annotations

import math
import random
from collections.abc import Mapping

import microsimulator as ms
from microsimulator.checkpoint import JSONValue


def _number(parameters: Mapping[str, JSONValue], name: str, default: float) -> float:
    value = parameters.get(name, default)
    if not isinstance(value, int | float) or isinstance(value, bool) or not math.isfinite(value):
        raise ValueError(f"parameter {name!r} must be finite")
    return float(value)


def build(context: ms.ModelContext) -> ms.Model:
    division_length = _number(context.parameters, "division_length", 4.0)
    initial_length = _number(context.parameters, "initial_length", 3.0)
    # The founder's place is drawn once, from the run's seed.
    x = random.Random(context.seed).uniform(-0.05, 0.05)

    # A small turn of each daughter's axis keeps the colony from growing as
    # one perfectly straight line.
    cell = (
        ms.Strain("cell").grows(0.2).divides_when(ms.cell.length >= division_length, ms.Jitter.XY)
    )
    return (
        ms.Model.builder("minimal model")
        .on(context.on)
        .seed(context.seed)
        .inoculate(cell, [ms.Founder(position=(x, 0.0, 0.0), length=initial_length)])
        .build()
    )
