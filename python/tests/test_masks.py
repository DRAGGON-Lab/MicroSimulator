from __future__ import annotations

import math
from pathlib import Path

import pytest
from microsimulator.masks import (
    MaskError,
    MaskPolyline,
    extract_rectangles,
    load_mask_polylines,
    match_rectangles,
)

_PRINDLE = Path(__file__).resolve().parents[2] / "docs" / "assets" / "devices" / "prindle.dxf"


def test_a_drawing_gives_its_matching_rectangles(tmp_path: Path) -> None:
    polylines = load_mask_polylines(_PRINDLE)
    assert all(polyline.block is None for polyline in polylines)
    rectangles = extract_rectangles(polylines, layer="Layer-2", unit_scale=1000.0)
    traps = match_rectangles(rectangles, 110.0, 100.0, tolerance=1.0)
    assert len(traps) == 496
    assert all(math.isclose(trap.width, 110.0, abs_tol=1.0) for trap in traps)

    with_blocks = load_mask_polylines(_PRINDLE, include_blocks=True)
    assert len({polyline.block for polyline in with_blocks}) > 2

    outline = MaskPolyline("A", True, ((0.0, 0.0), (2.0, 0.0), (2.0, 1.0), (0.0, 1.0)))
    (rectangle,) = extract_rectangles((outline,))
    assert (rectangle.center, rectangle.width, rectangle.height) == ((1.0, 0.5), 2.0, 1.0)

    empty = tmp_path / "empty.dxf"
    empty.write_text("")
    with pytest.raises(MaskError, match="empty"):
        load_mask_polylines(empty)
