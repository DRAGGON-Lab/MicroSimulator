"""A cell trap fed by a flowing channel.

Fresh nutrient enters at the channel inlet, is carried past the trap mouth by
the numerically solved steady device flow, and reaches the colony by diffusion
through the open trap face. Cells exchange drag with the medium according to
their translation relative to it, including when contacts stall or push them. Cell
growth follows Monod kinetics on the local nutrient level and consumes
nutrient at a fixed yield, so the colony's growth pattern reflects the balance
between flow supply, diffusion into the trap, and consumption by the cells
already there.

The trap is a monolayer that a few hundred cells fill. Growth and contact are
solved together: cells push each other toward the trap mouth with contact
forces. The trap is half again as deep as a cell is wide, so its floor and
roof do not press on the cells, and only the medium resists their motion. The
cells at the mouth spill into the channel and are carried to the outlet, and
the population settles at a steady turnover. A cell elongates more slowly the
larger the axial load its contacts put on it, which matters where cells are
held: here the loads stay far below the load that stalls growth.
"""

from __future__ import annotations

import microsimulator as ms

FLOW_SPEED = 20.0
# Lengths are micrometers. A channel runs along y, and the trap opens off its
# side halfway along. The device is 1.5 deep, half again a cell's
# diameter, so the colony is a monolayer, and the trap is 40 long by 20 wide,
# which a few hundred cells fill. From then on growth pushes cells out of the
# trap mouth into the 20-wide channel, where the flow carries them away.
TRAP = (40.0, 20.0, 1.5)
CHANNEL_WIDTH = 20.0
CHANNEL_LENGTH = 120.0
# Every wall lies midway between two planes of lattice sites, so the fluid
# sites span exactly the device: ten across the channel, twenty along the
# trap, and two through the depth.
SPACING = (2.0, 2.0, 0.75)
NUTRIENT_DIFFUSION = 40.0
NUTRIENT_INLET = 10.0
NUTRIENT_K = 5.0
# Nutrient uses arbitrary concentration units. Each step consumes the actual
# increase of B = pi*r^2*(length + 2*r), divided by this yield.
# The value is illustrative; penetration and growth require refinement checks.
NUTRIENT_YIELD = 0.5
# Growth slows under load: elongation falls linearly with the axial load on a
# cell and stops at this load, in piconewtons. The value is a model choice,
# not a measured mechanical response.
GROWTH_STALL_LOAD = 200.0
# Cells carried this far along the channel from the trap leave the model, ten
# micrometers short of the channel's ends.
WASHOUT_Y = CHANNEL_LENGTH * 0.5 - 10.0

# At a time step of 0.02, medium at the mean channel speed travels one lattice
# spacing between solves. Each cell and the medium exert equal and opposite
# forces on each other, and crowding raises the drag on a cell up to the
# volume fraction capped here.
RESOLVE_INTERVAL = 5
MAX_VOLUME_FRACTION = 0.5


def _layout() -> ms.Layout:
    """The channel along y, and the trap off its side halfway along."""

    middle = CHANNEL_LENGTH * 0.5
    channel = ((0.0, 0.0, 0.0), (CHANNEL_WIDTH, CHANNEL_LENGTH, TRAP[2]))
    trap = (
        (CHANNEL_WIDTH, middle - TRAP[1] * 0.5, 0.0),
        (CHANNEL_WIDTH + TRAP[0], middle + TRAP[1] * 0.5, TRAP[2]),
    )
    # Media enters across the lower end of the channel and leaves across the
    # upper end.
    return ms.Layout(
        boxes=[channel, trap],
        size=(CHANNEL_WIDTH + TRAP[0], CHANNEL_LENGTH),
        ports=[ms.Port(ms.GridFace.Y_LOWER, speed=FLOW_SPEED), ms.Port(ms.GridFace.Y_UPPER)],
    )


def build(context: ms.ModelContext) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    ecoli = (
        ms.Strain("E. coli")
        .grows(ms.monod(nutrient, half=NUTRIENT_K))
        .consumes(nutrient, ms.growth_yield(NUTRIENT_YIELD))
        .divides_at(ms.uniform(3.2, 3.8))
    )
    # The device is loaded flooded with fresh media before flow starts.
    chip = (
        _layout()
        .carrying(
            nutrient,
            ms.Medium(diffusion=NUTRIENT_DIFFUSION, inlet=NUTRIENT_INLET, initial=NUTRIENT_INLET),
        )
        .removing_cells_where(ms.abs(ms.cell.y - CHANNEL_LENGTH * 0.5) > WASHOUT_Y)
        .resolved_at(SPACING)
    )
    # The founder sits five micrometers in front of the trap's back wall,
    # halfway up it.
    founder = ms.Founder(
        position=(CHANNEL_WIDTH + TRAP[0] - 5.0, CHANNEL_LENGTH * 0.5, TRAP[2] * 0.5)
    )
    return (
        ms.Model.builder("microfluidic trap")
        .on(context.on)
        .seed(context.seed)
        .inside(chip)
        .inoculate(ecoli, [founder])
        .mechanics(ms.Mechanics(load=ms.linear_load(GROWTH_STALL_LOAD)))
        .resolving_flow_every(
            RESOLVE_INTERVAL,
            ms.FlowFeedback(max_volume_fraction=MAX_VOLUME_FRACTION),
        )
        .build()
    )
