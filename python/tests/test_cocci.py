"""Cells that are born spheres, and the axes their daughters take."""

from __future__ import annotations

import math

import microsimulator as ms
import numpy as np
import pytest

BACKENDS = [backend for backend in ms.BackendKind if ms.backend_available(backend)]
_RADIUS = 0.5


def _coccus(axis: ms.DivisionAxis, jitter: ms.Jitter, rate: float = 1.0) -> ms.Strain:
    return ms.Strain("coccus").grows(rate).divides_at(2 * _RADIUS, jitter).reorienting(axis)


def _colony(
    backend: ms.BackendKind, axis: ms.DivisionAxis, jitter: ms.Jitter, founders: int = 1
) -> ms.Model:
    # Founders this far apart never touch.
    places = [
        ms.Founder(position=(10.0 * index, 0.0, 0.0), length=0.0) for index in range(founders)
    ]
    return (
        ms.Model.builder("cocci")
        .on(ms.Backend(backend))
        .seed(5)
        .inside(ms.Chamber())
        .inoculate(_coccus(axis, jitter), places)
        .build()
    )


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_sphere_doubles_its_biomass_in_the_doubling_time(backend: ms.BackendKind) -> None:
    model = _colony(backend, ms.DivisionAxis.SAME, ms.Jitter.NONE)
    steps = 100
    dt = math.log(2.0) / steps
    for _ in range(steps):
        model.step(dt)
    # Each step multiplies the full length, caps included, by 1 + dt.
    expected = 2 * _RADIUS * ((1.0 + dt) ** steps - 1.0)
    assert model.cell_count == 1
    assert math.isclose(float(model.lengths()[0]), expected, rel_tol=1e-5)
    # The explicit step falls short of the exact doubling by half of ln(2) dt.
    assert math.isclose(expected, 2 * _RADIUS, rel_tol=math.log(2.0) * dt * 1.1)


@pytest.mark.parametrize("backend", BACKENDS)
@pytest.mark.parametrize("jitter", [ms.Jitter.XY, ms.Jitter.XYZ])
@pytest.mark.parametrize("axis", list(ms.DivisionAxis))
def test_daughters_take_the_axis_their_strain_states(
    backend: ms.BackendKind, jitter: ms.Jitter, axis: ms.DivisionAxis
) -> None:
    founders = 200
    model = _colony(backend, axis, jitter, founders)
    for _ in range(12):
        model.step(0.1)
        if model.cell_count > founders:
            break
    assert model.cell_count == 2 * founders
    directions = np.asarray(model.directions())
    along = np.abs(directions[:, 0])
    if axis == ms.DivisionAxis.SAME:
        assert along.min() > 0.999
        return
    if axis == ms.DivisionAxis.ACROSS:
        # The jitter turns an axis by about a thousandth.
        assert along.max() < 0.01
    else:
        # The mean of |cos| is 2 / pi over a circle and 1 / 2 over a sphere.
        mean = 2.0 / math.pi if jitter == ms.Jitter.XY else 0.5
        assert math.isclose(along.mean(), mean, abs_tol=0.06)
    if jitter == ms.Jitter.XY:
        assert np.abs(directions[:, 2]).max() < 1e-6
    else:
        assert np.abs(directions[:, 2]).max() > 0.9


def test_cocci_that_turn_heap_up_and_cocci_that_do_not_make_chains() -> None:
    def spread(axis: ms.DivisionAxis) -> float:
        model = _colony(ms.BackendKind.CPU, axis, ms.Jitter.XYZ)
        for _ in range(220):
            model.step(0.02)
        assert model.cell_count >= 32
        centers = np.asarray(model.positions())
        widths = np.linalg.eigvalsh(np.cov(centers.T))
        return float(widths[2] / widths[0])

    assert spread(ms.DivisionAxis.SAME) > 5.0 * spread(ms.DivisionAxis.ANY)
