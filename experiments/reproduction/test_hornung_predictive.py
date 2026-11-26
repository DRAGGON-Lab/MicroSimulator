"""Founder geometry and dimensional checks for the PCA transfer study."""

import math

import numpy as np
import pytest

pytest.importorskip("PIL")
pytest.importorskip("scipy")

from hornung_early import intensity_length, track_masks
from hornung_founders import RADIUS, fit_capsules, segment_distance
from hornung_predictive import chamber_grid, inferred_yield


def test_crossed_parallel_and_touching_rods():
    horizontal = (3.0, 3.0, 0.0, 2.0)
    assert segment_distance(horizontal, (3.0, 3.0, math.pi / 2, 2.0)) == 0
    assert segment_distance(horizontal, (3.0, 4.5, 0, 2.0)) == pytest.approx(1.5)
    assert segment_distance(horizontal, (5.0, 3.0, 0, 2.0)) == 0


def test_reconstruction_recovers_two_parallel_capsules():
    h = 0.1
    y, x = (np.mgrid[:80, :80] + 0.5) * h
    mask = np.zeros_like(x, dtype=bool)
    for cy in (2.95, 4.15):
        dx = x - 3.05
        mask |= (dx - np.clip(dx, -0.7, 0.7)) ** 2 + (y - cy) ** 2 <= RADIUS**2
    fit = fit_capsules(mask, h, (0, 0))
    assert len(fit["xy_theta_length"]) == 2
    assert fit["intersection_over_union"] > 0.98
    assert fit["maximum_overlap_um"] == 0


def test_chamber_boundaries_and_yield_preserve_channel_scaling():
    spec = chamber_grid(2.0, 19.5, 1.8e6)
    rx = spec.reaction
    loss = np.array(rx.loss_rates).reshape(spec.shape.x, spec.shape.y)
    assert (loss[:, 0] > 0).sum() * spec.spacing.x == 10
    assert np.array_equal(loss[:, 0], loss[:, -1])
    assert not np.any(loss[:, 1:-1])
    assert np.allclose(rx.source_rates, loss.ravel() * 19.5)
    fit = {"rate_per_h": 0.2, "affinity_uM": 10.0, "scale_um": 3.0}
    assert inferred_yield(fit, 2e6) == pytest.approx(inferred_yield(fit, 1e6) / 2)


def test_guided_pole_estimate_interpolates_raw_pixels():
    y, x = np.mgrid[:30, :50]
    # A dark rod against a bright surround with an edge transition at each pole.
    profile = np.clip(np.maximum(12.5 - x, x - 35.5) + 0.5, 0, 1)
    frame = np.where(np.abs(y - 15) < 3, profile, 1)
    length, poles = intensity_length(frame, (2, 15, 46, 15), 0.1, 0.5)
    assert length == pytest.approx(2.3)
    assert np.allclose(poles, [(12.5, 15), (35.5, 15)])


def test_silhouette_tracking_rejects_a_merge_as_elongation():
    y, x = np.mgrid[:45, :70]
    mask = (np.abs(y - 18) <= 4) & (((x >= 10) & (x <= 23)) | ((x >= 27) & (x <= 40)))
    joined = mask | ((np.abs(y - 18) <= 4) & (x >= 24) & (x <= 26))
    tracks = track_masks([mask, mask, joined], 0.1, 0.5)
    assert tracks["components"] == [2, 2, 1]
    assert tracks["track_slopes_per_h"] == []
    stable = track_masks([mask, mask, mask], 0.1, 0.5)
    assert stable["track_slopes_per_h"] == pytest.approx([0, 0], abs=1e-12)
