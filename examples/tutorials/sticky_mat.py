"""A patch of cells that hold on to each other in a stream.

Time is in minutes and length in micrometers. Sixteen cells are fixed to the
floor of a channel and grow. At each division one daughter stays where its
lineage was fixed and the other is free, in a medium thick with polymers that
flows by. Alone, a free cell is carried off. Cells that hold on to each other
keep it, and the patch grows into a mat that sheds clumps where the stream
pulls harder than its cells hold.

The ``force`` parameter, 100 unless stated, is the pull in piconewtons that it
takes to part two cells. At zero they do not hold on.
"""

from __future__ import annotations

import math

import microsimulator as ms

LENGTH = 120.0
WIDTH = 40.0
HEIGHT = 4.0
DOUBLING_TIME = 30.0

# A thousand times the viscosity of water, and a stream of 10 µm per minute.
VISCOSITY = 1.0
SPEED = 10.0

ROWS = 4
SPACING = 6.0


def build(context: ms.ModelContext) -> ms.Model:
    force = context.parameters.get("force", 100.0)
    if isinstance(force, bool) or not isinstance(force, int | float) or force < 0:
        raise ValueError("force must not be negative")

    cell = (
        ms.Strain("cell")
        .grows(math.log(2.0) / DOUBLING_TIME)
        .divides_at(ms.uniform(3.2, 3.8))
        .anchoring()
    )
    if force > 0:
        cell = cell.sticks_to(cell, force)

    channel = (
        ms.Layout(
            boxes=[((0, 0, 0), (LENGTH, WIDTH, HEIGHT))],
            size=(LENGTH, WIDTH),
            ports=[
                ms.Port(ms.GridFace.X_LOWER, speed=SPEED),
                ms.Port(ms.GridFace.X_UPPER),
            ],
        )
        .resolved_at((4.0, 4.0, 4.0))
        .carrying(ms.Signal("dye"), ms.Medium(diffusion=100.0))
        .with_fluid(ms.Fluid(VISCOSITY))
        .removing_cells_where(ms.cell.x > LENGTH - 5.0)
    )
    founders = [
        ms.Founder(
            position=(
                20.0 + SPACING * column,
                0.5 * (WIDTH - SPACING * (ROWS - 1)) + SPACING * row,
                1.0,
            ),
            direction=(0.6, 0.8, 0.0) if (column + row) % 2 else (0.0, 1.0, 0.0),
            length=2.0,
            fixed=True,
        )
        for column in range(ROWS)
        for row in range(ROWS)
    ]
    return (
        ms.Model.builder("sticky mat")
        .on(context.on)
        .seed(context.seed)
        .time_unit("min")
        .stepping_by(0.5)
        .inside(channel)
        .inoculate(cell, founders)
        .build()
    )
