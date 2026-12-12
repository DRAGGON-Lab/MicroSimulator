"""Check the extent of entire capsules in the shallow teaching chambers."""

from pathlib import Path

import microsimulator as ms
import numpy as np

_TUTORIALS = Path(__file__).resolve().parents[2] / "examples" / "tutorials"


def _check_layer(model: ms.Model) -> None:
    planes = model.simulation._checkpoint().constraints.planes  # pyright: ignore[reportPrivateUsage]
    assert sorted((p.point.z, p.inward_normal.z) for p in planes) == [(0, 1), (1.25, -1)]
    half = np.abs(model.directions()[:, 2]) * model.lengths() / 2 + model.radii()
    z = model.positions()[:, 2]
    assert (z - half).min() >= -0.001
    assert (z + half).max() <= 1.251


def test_one_strain_grows_in_a_layer_above_the_floor() -> None:
    model, _ = ms.build_model(
        _TUTORIALS / "biophysics.py", ms.ModelContext(ms.BackendKind.CPU, 0, seed=0)
    )
    _check_layer(model)
    model.run(steps=125, dt=0.05)
    assert model.cell_count > 50
    _check_layer(model)


def test_two_types_meet_in_the_same_layer() -> None:
    model, _ = ms.build_model(
        _TUTORIALS / "biophysics.py",
        ms.ModelContext(ms.BackendKind.CPU, 0, seed=0, parameters={"scenario": "two_types"}),
    )
    _check_layer(model)
    model.run(steps=170, dt=0.02)
    _check_layer(model)
    strains = model.strains()
    assert any(
        strains[contact.first_slot] != strains[contact.second_slot]
        for contact in model.simulation.find_cell_contacts().contacts
    )
