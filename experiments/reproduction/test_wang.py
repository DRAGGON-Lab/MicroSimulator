import numpy as np
import pytest
from wang import PIXEL_UM, cycles


def test_division_flags_identify_the_new_daughter_and_end_censoring():
    rows = np.array(
        [
            [0, 0, 90],
            [1, 1, 40],
            [2, 0, 75],
            [3, 1, 35],
            [4, 0, 50],
            [5, 0, 70],
            [6, 1, 38],
            [7, 0, 46],
        ]
    )
    records, counts = cycles(rows, 1)
    assert counts == {"included": 1}
    assert records[0] == pytest.approx([35 * PIXEL_UM, 70 * PIXEL_UM, 3])


def test_incomplete_or_nonpositive_cycles_cannot_enter_wang_scores():
    rows = np.array(
        [
            [0, 1, 4],
            [2, 0, 5],
            [3, 1, 3],
            [4, 0, 2],
            [5, 1, 1],
        ]
    )
    records, counts = cycles(rows, 0)
    assert records == []
    assert counts == {"included": 0, "nonpositive": 1, "gap_or_nonfinite": 1}
