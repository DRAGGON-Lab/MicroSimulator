"""Reading a chip design's scene into device geometry.

The `microfluidics` design tool describes a chip as rectangles drawn on layers
of stated height, solves the flow through it, and writes the result as one JSON
document, its scene. The native core reads that document as plain data and cuts
a window out of it: the fluid boxes of one part of the chip, in coordinates
local to the window. A `Layout` device takes those boxes and projects them into
the engine's inputs.

Scene lengths are micrometers, which are also model lengths. Flow is reported
in physical units (millimeters per second, microliters per minute); a model
converts them with its own choice of seconds per model time unit.
"""

from __future__ import annotations

from ._core import (  # pyright: ignore[reportMissingModuleSource]
    DESIGN_SCENE_MINIMUM_PATCH,
    DESIGN_SCENE_VERSION,
    MAX_DESIGN_SCENE_BYTES,
    DesignCrossing,
    DesignFlow,
    DesignInstance,
    DesignLayer,
    DesignPort,
    DesignRectangle,
    DesignRow,
    DesignScene,
    DesignSceneError,
    DesignWindow,
    load_design_scene,
    parse_design_scene,
)

# A fluid box as (low corner, high corner) in micrometers.
Box = tuple[tuple[float, float, float], tuple[float, float, float]]

__all__ = [
    "DESIGN_SCENE_MINIMUM_PATCH",
    "DESIGN_SCENE_VERSION",
    "MAX_DESIGN_SCENE_BYTES",
    "Box",
    "DesignCrossing",
    "DesignFlow",
    "DesignInstance",
    "DesignLayer",
    "DesignPort",
    "DesignRectangle",
    "DesignRow",
    "DesignScene",
    "DesignSceneError",
    "DesignWindow",
    "load_design_scene",
    "parse_design_scene",
]
