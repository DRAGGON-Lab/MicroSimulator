"""Offline checks on synthetic tracks for the mechanics comparison."""

from __future__ import annotations

import csv
import runpy
from pathlib import Path
from typing import Any

import numpy as np

BENCH = runpy.run_path(
    str(Path(__file__).resolve().parents[2] / "scripts" / "compare_sister_mechanics.py")
)

# One unambiguous split with a missing intermediate minute, reordered rows,
# opposite endpoint conventions and the beginning of the next division.
TRACK = np.array(
    [
        [1, 1, 0, 0, 5, 0],
        [3, 2, 1.5, 0, -3, 0],
        [2, 2, -1.5, 0, 3, 0],
        [2, 4, 0, 0.5, 3.2, 0],
        [3, 4, 0, -0.5, 3.3, 0],
        [3, 5, 0, -0.5, 3.3, 0],
        [4, 5, -1, 0.5, 1.6, 0],
        [5, 5, 1, 0.5, 1.6, 0],
    ],
    dtype=float,
)


def test_isolated_pair_uses_actual_time_and_unoriented_axes() -> None:
    pair = BENCH["pair_window"](1, TRACK)
    assert not pair.reason
    np.testing.assert_array_equal(pair.times, [0, 2])
    np.testing.assert_allclose(pair.observed(), [[3, 1, 0], [1, 0, 0]])
    assert pair.frames[1, 0, 0] == pair.frames[0, 0, 0] == 2
    changed = TRACK.copy()
    changed[3, 0] = 99
    assert BENCH["pair_window"](1, changed).reason == "track identity changed"
    assert BENCH["pair_window"](1, TRACK[1:]).reason == "already paired"


def test_pair_replay_is_invariant_to_endpoint_labels() -> None:
    reverse = TRACK.copy()
    reverse[:, 4:] *= -1
    a, b = (BENCH["pair_window"](1, rows) for rows in (TRACK, reverse))
    assert BENCH["inner_cap_gap"](a, 1) == 0
    overlap = TRACK.copy()
    overlap[1:3, 2] *= 0.75
    assert BENCH["inner_cap_gap"](BENCH["pair_window"](1, overlap), 1) == -0.75
    case = BENCH["Case"]("outer", 0.0002, 18)
    np.testing.assert_array_equal(BENCH["replay"](a, case), BENCH["replay"](b, case))
    assert BENCH["replay"](a, BENCH["Case"]("free"))[-1, 0] > 3
    unloaded = BENCH["Case"]("control")
    for fresh in (False, True):
        held, final = BENCH["history"](a, unloaded, 1, fresh)
        assert held == 0
        assert final[0] > 3


def test_selection_does_not_use_the_held_colony() -> None:
    truth = {k: np.zeros((2, 3)) for k in [1, 2]}
    predictions = {
        f"split-10-{k:g}": {1: np.ones((2, 3)) * k, 2: np.ones((2, 3)) * (1 - k)}
        for k in BENCH["STIFFNESS"]
    }
    select = BENCH["choose"]
    assert select(predictions, truth, 1, (10,)) == "split-10-0.01"
    truth[1][:] = 1e3
    assert select(predictions, truth, 1, (10,)) == "split-10-0.01"


def test_source_manifest_identifies_the_32_distinct_colonies() -> None:
    with Path(BENCH["__file__"]).with_name("colony_tracks.csv").open() as f:
        items = list(csv.DictReader(f))
    assert [int(row["name"].split("_")[1]) for row in items] == list(range(1, 33))
    assert len({row["bitstream"] for row in items}) == 32
    assert len({row["sha256"] for row in items}) == 32


def test_relative_tip_motion_ignores_slide_drift_and_pole_relabeling() -> None:
    track = TRACK.copy()
    # Both rods grow inward by one unit while the image translates by (10, 5).
    track[3:5, 2:] = [[9, 5, -4, 0], [11, 5, 4, 0]]
    pair = BENCH["pair_window"](1, track)
    np.testing.assert_allclose(BENCH["relative_tip_motion"](pair), [[0, 0], [0, 2]])


def test_new_links_preserve_force_in_the_fresh_reference_control() -> None:
    from types import SimpleNamespace

    import microsimulator as ms

    link = ms.Link()
    link.cell, link.pole, link.count = 1, -1, 2
    link.point = ms.Vec3(1, 0, 0)
    rod = SimpleNamespace(position=ms.Vec3(4, 0, 0), direction=ms.Vec3(1, 0, 0), length=2)

    class Recruitment:
        def links(self) -> list[ms.Link]:
            return [link]

        def step(self, dt: float, parameters: None) -> None:
            link.count = 5

        def cell(self, cell_id: int) -> SimpleNamespace:
            return rod

        def set_links(self, links: list[ms.Link]) -> None:
            assert links == [link]

    sim = Recruitment()
    BENCH["step_with_new_anchors"](sim, 0.1, None)
    # The negative pole is at x=3. Two stretched links carry the initial load.
    np.testing.assert_allclose(5 * (3 - link.point.x), 2 * (3 - 1), atol=1e-6)


def test_second_moment_axis_matches_area_quadrature_and_round_trips() -> None:
    # Integrate the rectangle and circular ends in thin vertical slices.
    x = np.linspace(-2, 2, 100001)
    half_height = np.sqrt(0.25 - np.maximum(np.abs(x) - 1.5, 0) ** 2)
    expected = 4 * np.sqrt(np.average(x * x, weights=half_height))
    major = BENCH["ellipse_axis"]
    np.testing.assert_allclose(major(4, 1), expected, rtol=1e-6)
    np.testing.assert_allclose(major(1, 1), 1)
    full = np.array([1.0, 1.1, 3.0, 8.0])
    np.testing.assert_allclose(BENCH["invert_axis"](major(full, 1), 1), full, atol=1e-10)


def test_angle_score_ignores_axis_signs_and_daughter_order() -> None:
    pairs: list[Any] = []
    for i, dy in enumerate((0.1, -0.3, 0.5, 0.8)):
        track = TRACK.copy()
        track[1, 5] = dy
        track[2, 5] = 0.2
        pairs.append(BENCH["pair_window"](i, track))
    scores = BENCH["angle_scores"](pairs)
    pairs[0].frames[:, :, 4:] *= -1
    pairs[1].mother_axis *= -1
    pairs[2].frames = pairs[2].frames[:, ::-1]
    np.testing.assert_allclose(BENCH["angle_scores"](pairs), scores, atol=1e-12)


def test_pivots_agree_when_collinear_and_diverge_on_a_common_turn() -> None:
    pair = BENCH["pair_window"](1, TRACK)
    full = np.array([3.0, 3.0])
    errors = BENCH["pivot_errors"]
    np.testing.assert_allclose(errors(pair, full, 1), 0)
    # A common 60 degree turn moves either endpoint by one on each rod.
    pair.frames[0, :, 4:] = 3 * np.array([0.5, np.sqrt(0.75)])
    np.testing.assert_allclose(errors(pair, full, 1), [0, 2, 2])
