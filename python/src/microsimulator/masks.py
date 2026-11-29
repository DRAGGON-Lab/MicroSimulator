"""Extraction of device geometry from photomask CAD.

A mask DXF is authoring input: geometry is read once into plain data and a
running model never touches CAD. The native core reads `LWPOLYLINE` outlines
from the `ENTITIES` section of an ASCII DXF, and on request from block
definitions, and passes over every other entity kind. Files are size-bounded
and nothing is executed. Coordinates remain in drawing units unless the caller
gives ``extract_rectangles`` a ``unit_scale``; the reader does not infer
physical units from a DXF header or file convention.
"""

from __future__ import annotations

from ._core import (  # pyright: ignore[reportMissingModuleSource]
    MAX_MASK_BYTES,
    MaskError,
    MaskPolyline,
    MaskRectangle,
    extract_rectangles,
    load_mask_polylines,
    match_rectangles,
)

__all__ = [
    "MAX_MASK_BYTES",
    "MaskError",
    "MaskPolyline",
    "MaskRectangle",
    "extract_rectangles",
    "load_mask_polylines",
    "match_rectangles",
]
