"""A short deterministic recording of growth, division, and removal.

One cell grows, divides once it is longer than 4.2, and the daughter on the
low-x side then leaves the model. At a time step of 0.2 the division happens
on the second step and the removal on the third, so five steps record every
kind of event a replay shows.
"""

from __future__ import annotations

import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    reporter = ms.Species("Reporter")
    cell = (
        ms.Strain("cell")
        .grows(0.5)
        .divides_when(ms.cell.length > 4.2)
        # The founder sits at the origin, so its daughters lie either side of
        # it along x and only the lower one is past this line.
        .dies_when(ms.cell.x < -1.0)
        .starting_with(reporter, 0.25)
    )
    return (
        ms.Model.builder("replay demo")
        .on(context.on)
        .seed(context.seed)
        .inoculate(cell, [ms.Founder(length=4.0)])
        .without_mechanics()
        .build()
    )
