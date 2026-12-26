"""Signals that diffuse more slowly where cells are."""

from __future__ import annotations

import math

import microsimulator as ms
import numpy as np
import pytest
from engine import simulation_of
from numpy.typing import NDArray

BACKENDS = [backend for backend in ms.BackendKind if ms.backend_available(backend)]
SPACING = 2.0


def _share(model: ms.Model) -> NDArray[np.float64]:
    grid = simulation_of(model)._checkpoint().signal_grid
    assert grid is not None
    return np.asarray(grid.spec.diffusion_share, dtype=np.float64)


def _model(strain: ms.Strain, founders: list[ms.Founder], backend: ms.BackendKind) -> ms.Model:
    dish = ms.Dish(radius=14.0, height=14.0, center=(0.0, 0.0, 7.0))
    return (
        ms.Model.builder("slowed")
        .on(ms.Backend(backend))
        .inside(
            dish.carrying(ms.Signal("food"), ms.Medium(diffusion=10.0, initial=1.0)).resolved_at(
                (SPACING, SPACING, SPACING)
            )
        )
        .inoculate(strain, founders)
        .build()
    )


@pytest.mark.parametrize("backend", BACKENDS)
@pytest.mark.parametrize("inside", [0.1, 0.4])
def test_sites_keep_what_maxwell_gives_their_cells(backend: ms.BackendKind, inside: float) -> None:
    founders = [
        ms.Founder(position=(x, y, 7.0), length=2.0, fixed=True)
        for x in (-4.0, 0.0, 4.0)
        for y in (-3.0, 0.0, 3.0)
    ]
    strain = ms.Strain("cell").slows_diffusion(inside)
    model = _model(strain, founders, backend)
    model.step(0.1)
    share = _share(model)
    assert share.min() < 0.99
    assert share.max() == 1.0
    # Maxwell's formula, solved for the volume fraction behind each share. The
    # sites hold the whole volume of the cells between them.
    fraction = (1.0 - share) / (2.0 + share) * (2.0 + inside) / (1.0 - inside)
    radius = model.cells()[0].radius
    volume = len(founders) * math.pi * radius**2 * (2.0 + 4.0 * radius / 3.0)
    assert math.isclose(fraction.sum() * SPACING**3, volume, rel_tol=1.0e-4)


def test_cells_leave_diffusion_as_it_is_unless_they_say() -> None:
    for strain in (ms.Strain("cell"), ms.Strain("cell").slows_diffusion(1.0)):
        model = _model(strain, [ms.Founder(position=(0.0, 0.0, 7.0))], ms.BackendKind.CPU)
        model.step(0.1)
        assert _share(model).size == 0


def test_the_diffusivity_inside_a_cell_is_a_share() -> None:
    for inside in (-0.1, 0.0, 1.1, math.nan):
        with pytest.raises(ms.ModelError, match="diffusivity inside a cell"):
            ms.Strain("cell").slows_diffusion(inside)
