"""One cell whose daughters stay joined, growing into a filament that folds.

Time is in minutes and length in micrometers. The cells lie in one plane in a
medium a thousand times as viscous as water. A filament grows along its whole
length, so its ends move faster the longer it is. The drag on them presses it
together until it buckles and folds up on itself.

The ``strength`` parameter, 500 unless stated, is the pull in piconewtons that
parts two daughters. At zero they part as they divide, and the cells make a
round patch.
"""

from __future__ import annotations

import math

import microsimulator as ms

DOUBLING_TIME = 30.0
VISCOSITY = 1.0


def build(context: ms.ModelContext) -> ms.Model:
    strength = context.parameters.get("strength", 500.0)
    if isinstance(strength, bool) or not isinstance(strength, int | float) or strength < 0:
        raise ValueError("strength must not be negative")

    cell = (
        ms.Strain("cell").grows(math.log(2.0) / DOUBLING_TIME).divides_at(ms.uniform(3.2, 3.8))
    )
    if strength > 0:
        cell = cell.chains(strength)

    return (
        ms.Model.builder("filament")
        .on(context.on)
        .seed(context.seed)
        .time_unit("min")
        .stepping_by(0.5)
        .inside(ms.Environment(ms.Chamber()).with_fluid(ms.Fluid(VISCOSITY)))
        .inoculate(cell, [ms.Founder(length=2.0)])
        .build()
    )
