"""Colonies seeded on a pillar array in a flowing channel.

The device is a monolayer channel crossed by a staggered array of cylindrical
pillars - geometry with no analytic flow profile, so the field comes from the
numerical solve, which routes the media around every pillar with per-site mass
conservation, and the same solve re-runs at a fixed cadence with attached-cell
resistance. The three anchors illustrate prescribed shedding; they do not
establish a quantitative biofilm blockage or detachment model. Founder cells
are adhered (fixed) in pillar wakes; each division keeps the mother attached
and releases the daughter into the stream, which carries it between the
pillars and washes it out at the end of the channel - a biofilm shedding cells
into flow.
"""

from __future__ import annotations

import microsimulator as ms

CHANNEL_HALF_WIDTH = 40.0
CHANNEL_HALF_LENGTH = 120.0
CHANNEL_HALF_HEIGHT = 3.0
PILLAR_RADIUS = 10.0
PILLARS = ((-20.0, -60.0), (20.0, -60.0), (0.0, 0.0), (-20.0, 60.0), (20.0, 60.0))
# The lattice reaches one site past the side walls, the floor, and the roof,
# and its end faces along y are the channel's inlet and outlet.
LATTICE = ms.Lattice(origin=(-42.0, -118.0, -4.5), shape=(22, 60, 4), spacing=(4.0, 4.0, 3.0))

FLOW_SPEED = 20.0
CELL_RADIUS = 0.5
WASHOUT_Y = CHANNEL_HALF_LENGTH - 10.0
# Adhesion sites in pillar wakes; the anchored cell of each lineage stays
# within a cell length of its site.
FOUNDER_SITES = ((-20.0, -46.0), (20.0, -46.0), (0.0, 14.0))

NUTRIENT_DIFFUSION = 40.0
NUTRIENT_INLET = 10.0
BASE_GROWTH_RATE = 1.0
NUTRIENT_K = 5.0
# Nutrient uses arbitrary concentration units. Each step consumes the actual
# increase of B = pi*r^2*(length + 2*r), divided by this yield.
# The value is illustrative; penetration and growth require refinement checks.
NUTRIENT_YIELD = 0.5

# Resistance feedback uses only fixed (attached) cells, with a physical
# smoothing radius independent of the lattice. Free cells do not form a matrix.
RESOLVE_INTERVAL = 100
DRAG_COEFFICIENT = 100.0


def _device() -> ms.Chamber:
    """The channel as a box that holds the cells in, and the pillars that keep them out.

    The same walls are solid to the medium: a lattice site outside the channel
    or inside a pillar carries no signal and no flow.
    """

    channel = ms.BoxConstraintInit()
    channel.center = ms.Vec3(0.0, 0.0, 0.0)
    channel.half_extents = ms.Vec3(CHANNEL_HALF_WIDTH, CHANNEL_HALF_LENGTH, CHANNEL_HALF_HEIGHT)
    channel.coefficient = 1.0
    channel.allowed_region = ms.ConstraintRegion.INSIDE

    pillars: list[ms.CylinderConstraintInit] = []
    for x, y in PILLARS:
        pillar = ms.CylinderConstraintInit()
        pillar.center = ms.Vec3(x, y, 0.0)
        pillar.radius = PILLAR_RADIUS
        pillar.half_height = CHANNEL_HALF_HEIGHT + 1.0
        pillar.coefficient = 1.0
        pillar.allowed_region = ms.ConstraintRegion.OUTSIDE
        pillars.append(pillar)
    return ms.Chamber(
        boxes=[channel],
        cylinders=pillars,
        lattice=LATTICE,
        walls_block_signals=True,
        y_flow_faces=True,
    )


def build(context: ms.ModelContext) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    # Daughters inherit adhesion. The daughter nearer the adhesion site stays
    # attached and the other is released into the stream; anchoring by site,
    # not by daughter order, keeps the attached lineage at its wake instead of
    # random-walking with every division (fixed cells are never moved by
    # mechanics, so a walking anchor would end up inside a pillar).
    biofilm = (
        ms.Strain("biofilm")
        .with_radius(CELL_RADIUS)
        .grows(ms.monod(nutrient, rate=BASE_GROWTH_RATE, half=NUTRIENT_K))
        .consumes(nutrient, ms.growth_yield(NUTRIENT_YIELD))
        .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
        .anchoring()
    )
    # The device is loaded flooded with fresh media before flow starts.
    channel = (
        _device()
        .flowing(FLOW_SPEED)
        .carrying(
            nutrient,
            ms.Medium(diffusion=NUTRIENT_DIFFUSION, inlet=NUTRIENT_INLET, initial=NUTRIENT_INLET),
        )
        .washing_out_beyond(WASHOUT_Y)
    )
    founders = [
        ms.Founder(position=(x, y, 0.0), direction=(0.0, 1.0, 0.0), length=3.5, fixed=True)
        for x, y in FOUNDER_SITES
    ]
    return (
        ms.Model.builder("pillar channel")
        .on(context.on)
        .seed(context.seed)
        .inside(channel)
        .inoculate(biofilm, founders)
        .mechanics(ms.Mechanics(flow_drift=True))
        .resolving_flow_every(
            RESOLVE_INTERVAL, ms.FlowFeedback(drag=DRAG_COEFFICIENT, fixed_cells_only=True)
        )
        .reserving(10_000)
        .build()
    )
