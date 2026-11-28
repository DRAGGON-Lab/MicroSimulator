"""Colony growth confined to a round culture dish.

The dish is a cylinder that holds the cells inside it: its barrel is the
circular dish wall and its caps hold the colony in a shallow layer. The caps
leave a cell diameter of play, so the colony stays essentially planar but is
free to relieve crowding in z rather than being pinned to one plane.
"""

from __future__ import annotations

import math
import random

import microsimulator as ms

DISH_RADIUS = 30.0
DISH_HEIGHT = 2.0
CELL_RADIUS = 0.5
FOUNDER_COUNT = 5


def build(context: ms.ModelContext) -> ms.Model:
    # The founders are scattered once, from the run's seed.
    rng = random.Random(context.seed)
    founders: list[ms.Founder] = []
    for index in range(FOUNDER_COUNT):
        placement = rng.uniform(0.0, 2.0 * math.pi)
        # The square root spreads founders uniformly over the seeded area
        # rather than crowding them toward the middle.
        distance = DISH_RADIUS * 0.5 * math.sqrt(rng.uniform(0.0, 1.0))
        angle = rng.uniform(0.0, 2.0 * math.pi)
        founders.append(
            ms.Founder(
                position=(distance * math.cos(placement), distance * math.sin(placement), 0.0),
                direction=(math.cos(angle), math.sin(angle), 0.0),
                length=3.0 + 0.2 * index,
            )
        )

    ecoli = (
        ms.Strain("E. coli")
        .with_radius(CELL_RADIUS)
        .grows(1.0)
        .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
    )
    return (
        ms.Model.builder("culture dish")
        .on(context.on)
        .seed(context.seed)
        .inside(ms.Dish(radius=DISH_RADIUS, height=DISH_HEIGHT))
        .inoculate(ecoli, founders)
        .reserving(20_000)
        .build()
    )
