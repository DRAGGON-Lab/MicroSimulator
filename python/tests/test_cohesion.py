"""Cells that hold on to each other, against forces that are known."""

from __future__ import annotations

import math

import microsimulator as ms
import pytest

BACKENDS = [backend for backend in ms.BackendKind if ms.backend_available(backend)]

# Time in seconds, lengths in µm, forces in pN.
VISCOSITY = 1.0
SPEED = 2.0
RADIUS = 0.5
STEP = 0.02
# How far apart the surfaces of two cells are where they no longer pull.
REACH = 0.1


def _model(
    strains: list[tuple[ms.Strain, list[ms.Founder]]],
    backend: ms.BackendKind = ms.BackendKind.CPU,
) -> ms.Model:
    builder = (
        ms.Model.builder("stuck")
        .on(ms.Backend(backend))
        .time_unit("s")
        .inside(ms.Environment(ms.Chamber()).with_fluid(ms.Fluid(VISCOSITY)))
    )
    for strain, founders in strains:
        builder = builder.inoculate(strain, founders)
    return builder.build()


def _thrust(length: float) -> float:
    """The force of a swimmer: the drag of the fluid along the spheroid of its
    length and width, at its speed, in pN."""
    half = 0.5 * length + RADIUS
    e = math.sqrt(1.0 - (RADIUS / half) ** 2)
    shape = (8.0 / 3.0) * e**3 / (-2.0 * e + (1.0 + e**2) * math.log((1.0 + e) / (1.0 - e)))
    return 6.0 * math.pi * VISCOSITY * half * shape * SPEED


def _pulled(force: float | None, backend: ms.BackendKind) -> float:
    """How far a cell swims from a fixed cell that it starts in touch with."""
    held = ms.Strain("held")
    swimmer = ms.Strain("swimmer").swims(SPEED)
    if force is not None:
        swimmer = swimmer.sticks_to(held, force)
    start = 2.0 + 2.0 * RADIUS
    model = _model(
        [
            (held, [ms.Founder(length=2.0, fixed=True)]),
            (swimmer, [ms.Founder(position=(start, 0.0, 0.0), length=2.0)]),
        ],
        backend,
    )
    for _ in range(50):
        model.step(STEP)
    return float(model.positions()[:, 0].max()) - start


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_pair_holds_up_to_its_force(backend: ms.BackendKind) -> None:
    thrust = _thrust(2.0)
    assert abs(_pulled(None, backend) - SPEED) < 1.0e-3 * SPEED
    # The spring of the contact stretches by the thrust over its stiffness.
    stretch = thrust / 1.0e4
    assert abs(_pulled(1.02 * thrust, backend) - stretch) < 1.0e-3
    # Past its force the pair parts. The pull falls to nothing in a straight
    # line, so the swimmer gains speed until it is out of reach.
    share = 0.5
    parting = REACH / SPEED * math.log(1.0 / (1.0 - share)) / share
    alone = REACH + SPEED * (1.0 - parting)
    assert abs(_pulled(share * thrust, backend) - alone) < SPEED * STEP


@pytest.mark.parametrize("backend", BACKENDS)
def test_the_pull_has_no_jump(backend: ms.BackendKind) -> None:
    # Two cells at rest draw together at a speed that is in proportion to the
    # gap that is left, so that at the end of their reach they stay.
    def drawn(gap: float, step: float) -> float:
        held = ms.Strain("held")
        cell = ms.Strain("cell").sticks_to(held, 20.0)
        start = 2.0 + 2.0 * RADIUS + gap
        model = _model(
            [
                (held, [ms.Founder(length=2.0, fixed=True)]),
                (cell, [ms.Founder(position=(start, 0.0, 0.0), length=2.0)]),
            ],
            backend,
        )
        model.step(step)
        return start - float(model.positions()[:, 0].max())

    step = 1.0e-3
    speed = 20.0 / _thrust(2.0) * SPEED
    for gap in (0.05, 0.08, 0.099, 0.101):
        left = max(REACH - gap, 0.0) / (REACH - 20.0 / 1.0e4)
        assert abs(drawn(gap, step) / step - speed * left) < 0.02 * speed


@pytest.mark.parametrize("backend", BACKENDS)
def test_either_strain_states_the_force_for_both(backend: ms.BackendKind) -> None:
    places = {"a": (0.0, 0.0, 0.0), "b": (3.0, 0.0, 0.0)}

    def drift(first: ms.Strain, second: ms.Strain) -> float:
        model = _model(
            [
                (first, [ms.Founder(position=places[first.name], length=2.0)]),
                (second, [ms.Founder(position=places[second.name], length=2.0)]),
            ],
            backend,
        )
        for _ in range(50):
            model.step(STEP)
        low, high = sorted(model.positions()[:, 0].tolist())
        return float(high - low)

    def strains() -> tuple[ms.Strain, ms.Strain]:
        return ms.Strain("a"), ms.Strain("b").swims(SPEED)

    still, leaving = strains()
    assert abs(drift(still.sticks_to(leaving, 100.0), leaving) - 3.0) < 0.01
    still, leaving = strains()
    assert abs(drift(still, leaving.sticks_to(still, 100.0)) - 3.0) < 0.01
    # A strain that holds on to its own kind lets go of the other.
    still, leaving = strains()
    assert drift(still.sticks_to(still, 100.0), leaving) > 4.0


def test_what_a_model_cannot_hold_is_refused() -> None:
    a, b = ms.Strain("a"), ms.Strain("b")
    with pytest.raises(ValueError, match="positive and finite"):
        a.sticks_to(b, 0.0)
    with pytest.raises(ValueError, match="does not inoculate"):
        _model([(a.sticks_to(b, 1.0), [ms.Founder()])])
    with pytest.raises(ValueError, match="both state how hard"):
        _model([(a.sticks_to(b, 1.0), [ms.Founder()]), (b.sticks_to(a, 1.0), [])])
