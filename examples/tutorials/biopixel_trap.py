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

_MASK = Path(__file__).resolve().parents[2] / "docs" / "assets" / "devices" / "prindle.dxf"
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
    traps = match_rectangles(rectangles, *_MASK_OUTLINE)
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
# Cells carried this far along the channel from the trap leave the model, ten
# micrometers short of the channel's ends.
WASHOUT_Y = CHANNEL_LENGTH * 0.5 - 10.0

NUTRIENT_DIFFUSION = 40.0
NUTRIENT_INLET = 10.0
NUTRIENT_K = 5.0
# Nutrient uses arbitrary concentration units. Each step consumes the actual
# increase of B = pi*r^2*(length + 2*r), divided by this yield.
# The value is illustrative; penetration and growth require refinement checks.
NUTRIENT_YIELD = 0.5

# Every cell exchanges force with the medium, spread over a physical radius
# independent of the lattice. A cell that moves with the medium exerts none on
# it, so the attached cells are what resist the flow.
RESOLVE_INTERVAL = 100


def _layout() -> ms.Layout:
    """The tall channel along y, and the shallow cavity off its side halfway along."""

    middle = CHANNEL_LENGTH * 0.5
    channel = ((0.0, 0.0, 0.0), (CHANNEL_WIDTH, CHANNEL_LENGTH, CHANNEL_HEIGHT))
    cavity = (
        (CHANNEL_WIDTH, middle - TRAP_WIDTH * 0.5, 0.0),
        (CHANNEL_WIDTH + TRAP_DEPTH, middle + TRAP_WIDTH * 0.5, TRAP_HEIGHT),
    )
    return ms.Layout(
        boxes=[channel, cavity],
        size=(CHANNEL_WIDTH + TRAP_DEPTH, CHANNEL_LENGTH),
        wall_thickness=WALL_THICKNESS,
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

    # Fine depth spacing at concentration 10 gives single-precision residual
    # noise above 1e-6, so the absolute tolerance is stated for this scale.
    solver = ms.SignalSolveParameters()
    solver.absolute_tolerance = 1.0e-5
    # The device is loaded flooded with fresh media before flow starts.
    chip = (
        _layout()
        .carrying(
            nutrient,
            ms.Medium(diffusion=NUTRIENT_DIFFUSION, inlet=NUTRIENT_INLET, initial=NUTRIENT_INLET),
        )
        .removing_cells_where(ms.abs(ms.cell.y - CHANNEL_LENGTH * 0.5) > WASHOUT_Y)
        .resolved_at(SPACING)
        .solving(solver)
    )
    # The founder sits at the middle of the cavity, halfway up it.
    founder = ms.Founder(
        position=(CHANNEL_WIDTH + TRAP_DEPTH * 0.5, CHANNEL_LENGTH * 0.5, TRAP_HEIGHT * 0.5)
    )
    return (
        ms.Model.builder("biopixel trap")
        .on(context.on)
        .seed(context.seed)
        .inside(chip)
        .inoculate(ecoli, [founder])
        .resolving_flow_every(RESOLVE_INTERVAL)
        .build()
    )
