"""SimBOL's Danino quorum-sensing clock in a flow-fed microfluidic trap.

Each cell makes LuxI, which makes the signal AHL, and AiiA, which removes it,
and reports the same activation with GFP; all three respond to the AHL around
the cell. Media flows along the channel with the numerically solved steady
device flow: it delivers nutrient, carries secreted AHL downstream, and washes
out cells that escape the trap. At a fixed cadence the model re-solves the
flow against the drag of the cells attached to the device.
"""

from __future__ import annotations

import microsimulator as ms

FLOW_SPEED = 20.0
# The trap is 120 deep, 30 wide, and 6 high, and opens halfway along the side
# of a channel 40 wide and 240 long.
TRAP = (120.0, 30.0, 6.0)
CHANNEL_WIDTH = 40.0
CHANNEL_LENGTH = 240.0
# Two lattice layers span the trap's six-micrometer depth exactly, so its
# fluid volume is the device's.
SPACING = (4.0, 4.0, 3.0)
# Cells leave the analysis region well before the channel's end. Flow here is
# compressed relative to growth, so a cell swept the full channel length would
# divide several times on the way out and the downstream population would grow
# without bound; the trap itself spans only the first fifteen micrometers.
WASHOUT_Y = 40.0

# The clock's rate constants share one scale. Growth sets the model's unit of
# time, so the scale is what places the clock's period relative to a doubling:
# this value gives a period of about one doubling time, the order Danino et al.
# report.
CLOCK_RATE = 25.0
# AiiA's removal of AHL, per unit of each. This is a loss proportional to the
# AHL already there, so the strain declares it as degradation: the cells'
# AiiA is spread over the lattice as a first-order loss of the AHL field,
# which transport takes into its implicit diagonal. That stays positive while
# the loss times the step is under two, where taking the same amount from the
# medium cell by cell needs half that step. The loss a synchronized pulse
# reaches in a packed trap is what sets the time step this model runs at.
AHL_REMOVAL = 1.0
# The AHL concentration at which the Hill response is half activated. LuxI and
# AiiA respond to the same activation, so their ratio - and with it the AHL
# where production balances removal - is fixed by their decay constants at
# 8 / AHL_REMOVAL times 0.3 / 1.2. A threshold above that is unreachable at any
# cell density, for any run length, and the clock never starts; this one sits
# where the response is steep enough to oscillate.
AHL_THRESHOLD = 4.0
# AHL crosses the trap in about the square of its width over this coefficient.
# Below roughly ten thousand that exchange is slower than the clock's period
# and the trap oscillates in independent patches instead of as one quorum.
AHL_DIFFUSION = 10_000.0

NUTRIENT_DIFFUSION = 20.0
NUTRIENT_INLET = 10.0
NUTRIENT_K = 5.0
# Nutrient uses arbitrary concentration units. Each step consumes the actual
# increase of B = pi*r^2*(length + 2*r), divided by this yield.
# The value is illustrative; penetration and growth require refinement checks.
NUTRIENT_YIELD = 0.5

# Every cell exchanges force with the medium, spread over a physical radius
# independent of the lattice. A cell that moves with the medium exerts none on
# it, so the attached cells are what resist the flow.
RESOLVE_INTERVAL = 400
# How often AiiA is spread into the lattice's AHL loss. The field follows the
# clock, so refreshing it a few dozen times a period keeps it current while
# leaving the per-step cost of building it in the noise.
REMOVAL_INTERVAL = 10


def _layout() -> ms.Layout:
    """The channel along y, and the trap off its side halfway along."""

    middle = CHANNEL_LENGTH * 0.5
    channel = ((0.0, 0.0, 0.0), (CHANNEL_WIDTH, CHANNEL_LENGTH, TRAP[2]))
    trap = (
        (CHANNEL_WIDTH, middle - TRAP[1] * 0.5, 0.0),
        (CHANNEL_WIDTH + TRAP[0], middle + TRAP[1] * 0.5, TRAP[2]),
    )
    return ms.Layout(
        boxes=[channel, trap],
        size=(CHANNEL_WIDTH + TRAP[0], CHANNEL_LENGTH),
        ports=[ms.Port(ms.GridFace.Y_LOWER, speed=FLOW_SPEED), ms.Port(ms.GridFace.Y_UPPER)],
    )


def build(context: ms.ModelContext) -> ms.Model:
    ahl = ms.Signal("AHL")
    nutrient = ms.Signal("nutrient")
    luxi = ms.Species("LuxI")
    aiia = ms.Species("AiiA")
    gfp = ms.Species("GFP")

    # Negative levels, which a large step can leave behind, count as none.
    signal = ms.max(ahl, 0.0)
    signal_cubed = signal**3.0
    hill = signal_cubed / (AHL_THRESHOLD**3.0 + signal_cubed)
    activated = CLOCK_RATE * (0.02 + 8.0 * hill)

    clock = (
        ms.Strain("clock")
        .grows(ms.monod(nutrient, half=NUTRIENT_K))
        .consumes(nutrient, ms.growth_yield(NUTRIENT_YIELD))
        .expresses(luxi, activated - CLOCK_RATE * 1.2 * ms.max(luxi, 0.0))
        .expresses(aiia, activated - CLOCK_RATE * 0.3 * ms.max(aiia, 0.0))
        .expresses(gfp, activated - CLOCK_RATE * 0.5 * ms.max(gfp, 0.0))
        .secretes(ahl, CLOCK_RATE * 8.0 * ms.max(luxi, 0.0) * ms.cell.volume)
        .degrades(ahl, CLOCK_RATE * AHL_REMOVAL * ms.max(aiia, 0.0))
        .divides_at(ms.uniform(3.2, 3.8))
        # Each daughter's share of every protein is its parent's level, give
        # or take a tenth.
        .inheriting([luxi, aiia, gfp], ms.noisy(0.9, 1.1))
        .starting_with(luxi, ms.uniform(0.0, 0.2))
        .starting_with(aiia, ms.uniform(0.0, 0.2))
        .starting_with(gfp, 0.0)
    )

    # The device is loaded flooded with fresh media before flow starts; AHL
    # starts at zero everywhere.
    chip = (
        _layout()
        .carrying(ahl, ms.Medium(diffusion=AHL_DIFFUSION))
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
        ms.Model.builder("danino clock")
        .on(context.on)
        .seed(context.seed)
        .inside(chip)
        .inoculate(clock, [founder])
        .resolving_flow_every(RESOLVE_INTERVAL)
        .refreshing_degradation_every(REMOVAL_INTERVAL)
        .build()
    )
