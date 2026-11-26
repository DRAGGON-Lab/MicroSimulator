import numpy as np
import pytest
from mother_machine_transfer import LineageCycle
from wang import PIXEL_UM, cycles, measure_cycle
from wang_camera import camera_frames, daughter_shares, empirical_partition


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


@pytest.mark.parametrize(
    "phase, birth_time, expected",
    [(0, 1, [1, 2, 3]), (0, 1.25, [2, 3, 4]), (0.5, 1.25, [1.5, 2.5, 3.5])],
)
def test_camera_uses_global_clock_and_excludes_parent_at_division(phase, birth_time, expected):
    cycle = LineageCycle(0, 9, birth_time, 3, 2, 4)
    frames, next_time = camera_frames(cycle, phase)
    assert list(frames[:, 0]) == expected
    row, reason = measure_cycle(frames, next_time)
    assert reason is None
    mu = np.log(2) / 3
    assert row == pytest.approx(
        [
            2 * np.exp(mu * (expected[0] - birth_time)),
            2 * np.exp(mu * (expected[-1] - birth_time)),
            3,
            mu,
        ]
    )
    # The archive parser sees precisely this daughter on its flagged exposure.
    data = np.vstack((frames, [next_time, 1, 40]))
    assert cycles(data, 0)[0][0] == pytest.approx(row[:3])


def test_camera_preserves_fractional_pixels_and_phase_across_divisions():
    a = LineageCycle(0, 9, 0.5, 3.25, 1.75, 3)
    b = LineageCycle(0, 10, 3.75, 2.75, 1.5, 2.25)
    first, next_flag = camera_frames(a, 0.25)
    second, _ = camera_frames(b, 0.25)
    assert first[-1, 0] + 1 == next_flag == second[0, 0]
    assert first[0, 2] != round(first[0, 2])


def test_paired_daughters_require_unique_newborn_and_adjacent_parent():
    from collections import Counter

    mother = np.array(
        [
            [0, 0, 100],
            [1, 1, 55],
            [2, 0, 100],
            [3, 1, 55],
            [4, 0, 100],
            [6, 1, 55],
            [7, 0, 100],
            [8, 1, 55],
        ]
    )
    daughter = np.array([[1, 0, 79], [1, 1, 45], [3, 1, 45], [3, 1, 44], [6, 1, 45], [8, 1, 4]])
    audit = Counter()
    assert daughter_shares(mother, daughter, audit) == [(1, 0.55)]
    assert audit == {
        "paired": 1,
        "missing_or_ambiguous_sister": 1,
        "missing_parent_frame": 1,
        "failed_family_length_check": 1,
    }


def test_empirical_partition_preserves_pole_share_and_uses_newborn_age():
    from types import SimpleNamespace

    parent = SimpleNamespace(length=5, radius=0.5)
    sample = empirical_partition(np.array([[12, 0.55], [52, 0.62]]))
    for gen, share in [(49, 0.55), (50, 0.62)]:
        fraction = sample(gen, parent)
        assert (1 + 4 * fraction) / 6 == pytest.approx(share)
