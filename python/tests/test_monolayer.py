"""Check the extent of entire capsules in the shallow teaching chambers."""

from pathlib import Path

import microsimulator as ms
import numpy as np
import pytest

_TUTORIALS = Path(__file__).resolve().parents[2] / "examples" / "tutorials"


def _check_layer(model: ms.Model) -> None:
    planes = model.simulation._checkpoint().constraints.planes  # pyright: ignore[reportPrivateUsage]
    assert sorted((p.point.z, p.inward_normal.z) for p in planes) == [(0, 1), (1.25, -1)]
    half = np.abs(model.directions()[:, 2]) * model.lengths() / 2 + model.radii()
    z = model.positions()[:, 2]
    assert (z - half).min() >= -0.001
    assert (z + half).max() <= 1.251


@pytest.mark.parametrize(
    ("scenario", "steps", "dt"),
    [
        ("constitutive", 550, 0.01),
        ("unit_rate_constitutive", 300, 0.01),
        ("dilution", 300, 0.01),
        ("derepression", 300, 0.01),
        ("oscillator", 1800, 0.005),
    ],
)
def test_expression_colonies_stay_in_one_layer(scenario: str, steps: int, dt: float) -> None:
    model, _ = ms.build_model(
        _TUTORIALS / "gene_expression.py",
        ms.ModelContext(ms.BackendKind.CPU, 0, seed=42, parameters={"scenario": scenario}),
    )
    _check_layer(model)
    model.run(steps=steps, dt=dt)
    assert model.cell_count > 16
    _check_layer(model)


def test_one_strain_grows_in_a_layer_above_the_floor() -> None:
    model, _ = ms.build_model(
        _TUTORIALS / "biophysics.py", ms.ModelContext(ms.BackendKind.CPU, 0, seed=0)
    )
    _check_layer(model)
    model.run(steps=125, dt=0.05)
    assert model.cell_count > 50
    _check_layer(model)
