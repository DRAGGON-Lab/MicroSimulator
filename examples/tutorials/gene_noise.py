"""One gene in two colors, in a colony that grows from a single cell.

Time is in minutes and length in micrometers. A cell carries the same gene
twice, once for a cyan protein and once for a yellow one. Each copy is read at
random into a few messages, and each message into some proteins before it
decays. Were gene expression exact, every cell would hold as much of one
color as of the other. How far the two differ is the noise that comes from
the molecules themselves (Elowitz and others, 2002).

The ``burst`` parameter, 20 unless stated, is how many proteins a message
makes on average. The colony makes as many proteins whatever it is, so a small
burst takes more messages, and its cells are more alike.
"""

from __future__ import annotations

import math

import microsimulator as ms

DOUBLING_TIME = 30.0
GROWTH_RATE = math.log(2.0) / DOUBLING_TIME

# How fast a message decays, and how many proteins of each color a cell makes
# per minute.
MESSAGE_DECAY = 0.3
PROTEINS_MADE = 5.0


def build(context: ms.ModelContext) -> ms.Model:
    burst = context.parameters.get("burst", 20.0)
    if isinstance(burst, bool) or not isinstance(burst, int | float) or burst <= 0:
        raise ValueError("burst must be a positive number")

    cell = ms.Strain("cell").grows(GROWTH_RATE).divides_at(ms.uniform(3.2, 3.8))
    for color in ("cyan", "yellow"):
        message = ms.Property(f"{color} messages")
        protein = ms.Property(f"{color} proteins")
        cell = (
            cell.starting_with(protein, PROTEINS_MADE / GROWTH_RATE)
            .reacts({message: 1}, PROTEINS_MADE / burst)
            .reacts({message: -1}, MESSAGE_DECAY * message)
            .reacts({protein: 1}, burst * MESSAGE_DECAY * message)
            .sharing([message, protein])
            # What a microscope sees is the concentration.
            .reports(ms.Species(color), protein / ms.cell.volume)
        )
    return (
        ms.Model.builder("gene noise")
        .on(context.on)
        .seed(context.seed)
        .time_unit("min")
        .stepping_by(0.5)
        .inoculate(cell, [ms.Founder()])
        .build()
    )
