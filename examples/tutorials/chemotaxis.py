"""Swimming cells that climb a gradient of attractant between two reservoirs.

Time is in seconds and length in micrometers. Media holding the attractant
stands at the right end of a shallow channel and fresh media at the left, so
its concentration comes to rise evenly from one end to the other. Cells swim
in runs and tumble to a new direction about once a second. The ``senses``
parameter, true unless stated, lets a cell compare what it meets with what it
met a few seconds before, and put a tumble off while things get better.
"""

from __future__ import annotations

import microsimulator as ms

LENGTH = 200.0
WIDTH = 60.0
HEIGHT = 4.0

# A run of E. coli: about 20 µm/s for about a second (Berg, 1993).
SPEED = 20.0
TUMBLE_RATE = 1.0

# The attractant at the right end, and the concentration at which half of a
# cell's receptors are bound.
ATTRACTANT = 10.0
HALF_BOUND = 5.0
# How strongly a change in the bound receptors acts on tumbling, and the time
# over which a cell forgets what it met.
GAIN = 15.0
MEMORY_TIME = 3.0


def build(context: ms.ModelContext) -> ms.Model:
    senses = context.parameters.get("senses", True)
    if not isinstance(senses, bool):
        raise ValueError("senses must be true or false")
    attractant = ms.Signal("attractant")
    memory = ms.Species("remembered")

    bound = attractant / (HALF_BOUND + attractant)
    rate = TUMBLE_RATE * ms.exp(-GAIN * (bound - memory)) if senses else TUMBLE_RATE
    swimmer = (
        ms.Strain("swimmer")
        .swims(SPEED)
        .tumbles_in_plane(rate)
        .expresses(memory, (bound - memory) / MEMORY_TIME)
    )

    # The left side of the channel opens onto fresh media, the right onto
    # media with the attractant. Both hold the same pressure, so nothing flows.
    channel = (
        ms.Layout(
            boxes=[((0, 0, 0), (LENGTH, WIDTH, HEIGHT))],
            size=(LENGTH, WIDTH),
            ports=[
                ms.Port(ms.GridFace.X_LOWER, media={attractant: 0.0}),
                ms.Port(ms.GridFace.X_UPPER, media={attractant: ATTRACTANT}),
            ],
        )
        .resolved_at((4.0, 4.0, 4.0))
        .carrying(attractant, ms.Medium(diffusion=800.0))
        .with_fluid(ms.Fluid(viscosity=1.0e-3))
    )
    founders = [
        ms.Founder(
            position=(10.0 + 10.0 * column, 5.0 + 10.0 * row, 0.5 * HEIGHT),
            direction=(1.0 if (column + row) % 2 == 0 else -1.0, 0.0, 0.0),
            length=1.0,
        )
        for column in range(19)
        for row in range(6)
    ]
    return (
        ms.Model.builder("chemotaxis")
        .on(context.on)
        .seed(context.seed)
        .time_unit("s")
        .inside(channel)
        .inoculate(swimmer, founders)
        .build()
    )
