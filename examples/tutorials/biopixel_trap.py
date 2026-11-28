"""One modeled biopixel from the Prindle sensing-array study.

The supplied CAD contains 496 matching Layer-2 outlines in a 16 by 31 layout;
the Nature article describes a nominal 500-biopixel device. The supplemental
methods, rather than an inferred CAD wall inset, supply this model's 100 by 85
by 1.65 micrometer trapping region. Loading the DXF validates its layout and a
source-specific unit conversion but does not determine the cavity walls.

The adjacent 100 by 10 by 300 micrometer channel, mean flow speed, numerical
wall thickness, transport parameters, and Brinkman feedback are explicit model
choices. The example simulates one trap under one chosen local boundary
condition; it does not model hydraulic variation or coupling across the array.
"""

from __future__ import annotations

from pathlib import Path

import microsimulator as ms
from microsimulator.masks import (
    MaskError,
    MaskRectangle,
    extract_rectangles,
    load_mask_polylines,
    match_rectangles,
)

_MASK = Path(__file__).resolve().parents[2] / "docs" / "tutorials" / "devices" / "prindle.dxf"
_MASK_UNIT_SCALE = 1000.0
_MASK_OUTLINE = (110.0, 100.0)
FLOW_SPEED = 20.0


def _load_prindle_layout() -> tuple[MaskRectangle, ...]:
    polylines = load_mask_polylines(_MASK)
    rectangles = extract_rectangles(
        polylines,
        layer="Layer-2",
        unit_scale=_MASK_UNIT_SCALE,
    )
    traps = match_rectangles(rectangles, *_MASK_OUTLINE, tolerance=1.0)
    if len(traps) != 496:
        raise MaskError(f"expected 496 Prindle layout outlines, found {len(traps)}")
    return traps


TRAP_OUTLINES = _load_prindle_layout()
TRAP_DEPTH = 85.0
TRAP_WIDTH = 100.0
TRAP_HEIGHT = 1.65
CHANNEL_WIDTH = 100.0
CHANNEL_HEIGHT = 10.0
CHANNEL_LENGTH = 300.0
WALL_THICKNESS = 10.0
# Two lattice layers span the cavity's height exactly; the resulting
# gap-height mobility ratio belongs to this model geometry.
SPACING = (5.0, 5.0, 0.825)
CELL_RADIUS = 0.5
# Cells carried this far along the channel from the trap leave the model, ten
# micrometers short of the channel's ends.
WASHOUT_Y = CHANNEL_LENGTH * 0.5 - 10.0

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


def build(context: ms.ModelContext) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    ecoli = (
        ms.Strain("E. coli")
        .with_radius(CELL_RADIUS)
        .grows(ms.monod(nutrient, rate=BASE_GROWTH_RATE, half=NUTRIENT_K))
        .consumes(nutrient, ms.growth_yield(NUTRIENT_YIELD))
        .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
    )

    # Fine depth spacing at concentration 10 gives single-precision residual
    # noise above 1e-6, so the absolute tolerance is stated for this scale.
    solver = ms.SignalSolveParameters()
    solver.absolute_tolerance = 1.0e-5
    # The device is loaded flooded with fresh media before flow starts.
    chip = (
        ms.BiopixelTrap(
            trap_depth=TRAP_DEPTH,
            trap_width=TRAP_WIDTH,
            trap_height=TRAP_HEIGHT,
            channel_width=CHANNEL_WIDTH,
            channel_height=CHANNEL_HEIGHT,
            channel_length=CHANNEL_LENGTH,
            wall_thickness=WALL_THICKNESS,
        )
        .flowing(FLOW_SPEED)
        .carrying(
            nutrient,
            ms.Medium(diffusion=NUTRIENT_DIFFUSION, inlet=NUTRIENT_INLET, initial=NUTRIENT_INLET),
        )
        .washing_out_beyond(WASHOUT_Y)
        .resolved_at(SPACING)
        .solving(solver)
    )
    # The founder sits at the middle of the cavity, halfway up it.
    founder = ms.Founder(position=(TRAP_DEPTH * 0.5, 0.0, TRAP_HEIGHT * 0.5), length=3.5)
    return (
        ms.Model.builder("biopixel trap")
        .on(context.on)
        .seed(context.seed)
        .inside(chip)
        .inoculate(ecoli, [founder])
        .mechanics(ms.Mechanics(flow_drift=True))
        .resolving_flow_every(
            RESOLVE_INTERVAL, ms.FlowFeedback(drag=DRAG_COEFFICIENT, fixed_cells_only=True)
        )
        .reserving(20_000)
        .build()
    )
