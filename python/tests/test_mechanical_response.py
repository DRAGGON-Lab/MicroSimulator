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


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_material_growth_excludes_reversible_deformation(backend: ms.BackendKind) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    for release in (False, True):
        assert BENCH["elastic_exchange"](backend, release) == 0
    sim = ms.Simulation(backend, species_count=1)
    rod = BENCH["rod"]()
    rod.species, rod.compression = [1.0], 0.2
    cell = sim.add_cell(rod)
    p = ms.ContactDynamicsParameters()
    result = sim.step(0.1, p)
    assert result.rest_length_increments == [0]
    assert result.length_increments == pytest.approx([0.2])
    assert sim.cell(cell).species == [1]
    sim.set_cell_attributes(cell, 1.0, 0)
    p.max_growth_fraction = 0.03
    result = sim.step(0.1, p)
    assert result.report.substeps > 1
    assert result.rest_length_increments == pytest.approx([0.22])
    assert sim.cell(cell).species == pytest.approx([3.2 / 3.42])


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_pole_work_and_rotation_invariant_strength(backend: ms.BackendKind) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    for dt in (0.1, 0.05, 0.025):
        load, expected, imbalance = BENCH["restrained_growth"](backend, dt)
        assert load == pytest.approx(expected, abs=5e-5)
        assert imbalance == pytest.approx(0, abs=1e-5)
    for angle in (0, 17, 30, 45, 90, 130):
        assert BENCH["rupture"](backend, angle) == pytest.approx(1, abs=2e-6)

    # Cross reduction boundaries and exercise the large-system dispatch.
    sim = ms.Simulation(backend)
    links = []
    for i in range(1025):
        cell = BENCH["rod"]()
        cell.fixed = True
        cell.position = ms.Vec3(0, 5 * (i % 32), 5 * (i // 32))
        cid = sim.add_cell(cell)
        for pole in (-1, 1):
            link = BENCH["tether"](cid, pole, 0)
            link.point = ms.Vec3(pole, cell.position.y + 1, cell.position.z + 1)
            links.append(link)
    sim.set_links(links)
    p = ms.ContactDynamicsParameters()
    p.adhesion = ms.Adhesion(stiffness=2, strength=1)
    result = sim.step(0.1, p)
    np.testing.assert_allclose(result.link_tensions, np.ones(len(links)), atol=2e-6)
