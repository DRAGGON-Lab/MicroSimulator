"""Run the ADR 0040 diagnostics without making observed defects regression targets."""

from __future__ import annotations

import math
import runpy
from pathlib import Path

import microsimulator as ms
import numpy as np
import pytest

BENCH = runpy.run_path(str(Path(__file__).resolve().parents[2] / "scripts" / "assess_mechanics.py"))


def test_symmetric_load_reference_balances_extension_growth_and_compression() -> None:
    for dt in (0.1, 0.05, 0.025):
        _, force, _ = BENCH["restrained_growth"](ms.BackendKind.CPU, dt)
        increase = 0.2 * dt * (1 - force / 5)
        assert math.isclose(2 * force / 100 + 2 * force / 100, increase)


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_mechanics_diagnostics_are_finite_and_comparable(backend: ms.BackendKind) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    measure = BENCH["measurements"]
    reference = {key: value for key, _, value, _ in measure(ms.BackendKind.CPU)}
    actual = {key: value for key, _, value, _ in measure(backend)}
    assert reference.keys() == actual.keys()
    assert math.isclose(actual["tension_0deg"], 1.0, abs_tol=1e-5)
    for key, value in actual.items():
        assert math.isfinite(value)
        np.testing.assert_allclose(value, reference[key], rtol=2e-3, atol=1e-4, err_msg=key)
