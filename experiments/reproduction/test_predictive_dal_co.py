import numpy as np
import pytest
from predictive_dal_co import weighted_profile
from scipy.stats import t


def test_published_count_and_variance_weighting():
    values = np.array([[0.0, 1.0, 2.0], [0.5, np.nan, 2.0], [1.0, np.nan, np.nan]])
    counts = np.array([[1, 2, 4], [25, 0, 25], [10, 0, 0]])
    sems = np.array([[0.1, 0.2, 0.3], [0.1, np.nan, 0.1], [0.1, np.nan, np.nan]])
    avg, lo, hi, n = weighted_profile(values, counts, sems)
    np.testing.assert_equal(n, [3, 2, 1])
    np.testing.assert_allclose(avg, [10 / 7, 1.25, np.nan], equal_nan=True)
    expected_halfwidth = t.ppf(0.975, 2) / np.sqrt(3) * np.sqrt(0.01 + 0.32 + 5.76) / 7
    assert hi[0] - avg[0] == pytest.approx(expected_halfwidth)
    assert avg[0] - lo[0] == pytest.approx(expected_halfwidth)
    assert np.isnan(lo[2]) and np.isnan(hi[2])


def test_invalid_counts_are_rejected():
    with pytest.raises(ValueError, match="sample count"):
        weighted_profile(np.ones((1, 2)), np.array([[1, 1.5]]), np.zeros((1, 2)))
