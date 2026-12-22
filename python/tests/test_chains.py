"""Cells that stay joined after they divide, and what it takes to part them."""

from __future__ import annotations

import math

import microsimulator as ms
import numpy as np
import pytest

BACKENDS = [backend for backend in ms.BackendKind if ms.backend_available(backend)]

# Time in seconds, lengths in µm, forces in pN.
VISCOSITY = 1.0
SPEED = 2.0
RADIUS = 0.5


def _thrust(length: float) -> float:
    """The force of a swimmer: the drag of the fluid along the spheroid of its
    length and width, at its speed, in pN."""
    half = 0.5 * length + RADIUS
    e = math.sqrt(1.0 - (RADIUS / half) ** 2)
    shape = (8.0 / 3.0) * e**3 / (-2.0 * e + (1.0 + e**2) * math.log((1.0 + e) / (1.0 - e)))
    return 6.0 * math.pi * VISCOSITY * half * shape * SPEED


def _tip_gaps(model: ms.Model) -> list[float]:
    """How far apart the two tips of every joint are."""
    cells = {cell.id: cell for cell in model.cells()}

    def tip(cell: int, side: float) -> tuple[float, float, float]:
        held = cells[cell]
        reach = side * (0.5 * held.length + held.radius)
        place, axis = held.position, held.direction
        return (
            place.x + reach * axis.x,
            place.y + reach * axis.y,
            place.z + reach * axis.z,
        )

    return [math.dist(tip(j.cell, 1.0), tip(j.next, -1.0)) for j in model.joints()]


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_joint_holds_up_to_its_strength(backend: ms.BackendKind) -> None:
    # A division leaves the lower daughter fixed and lets the upper one swim
    # off along the axis of both.
    thrust = _thrust(2.0)

    def swum(strength: float) -> tuple[float, int]:
        strain = (
            ms.Strain("cell")
            .divides_when(ms.cell.length > 4.0, ms.Jitter.NONE)
            .anchoring()
            .swims(SPEED)
            .chains(strength)
        )
        model = (
            ms.Model.builder("pulled")
            .on(ms.Backend(backend))
            .time_unit("s")
            .inside(ms.Environment(ms.Chamber()).with_fluid(ms.Fluid(VISCOSITY)))
            .inoculate(strain, [ms.Founder(length=5.0, fixed=True)])
            .build()
        )
        model.step(0.0)
        start = float(model.positions()[:, 0].max())
        for _ in range(20):
            model.step(0.05)
        return float(model.positions()[:, 0].max()) - start, len(model.joints())

    distance, joints = swum(1.02 * thrust)
    # The spring of the joint, a tenth as stiff as a contact, stretches by the
    # thrust over its stiffness.
    assert abs(distance - thrust / 1.0e3) < 0.02 * thrust / 1.0e3
    assert joints == 1
    distance, joints = swum(0.98 * thrust)
    assert distance > 0.8 * SPEED
    assert joints == 0


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_growing_chain_stays_whole(backend: ms.BackendKind) -> None:
    strain = ms.Strain("cell").grows(1.0).divides_at(ms.uniform(3.2, 3.8)).chains(1.0e3)
    model = (
        ms.Model.builder("chain")
        .on(ms.Backend(backend))
        .seed(5)
        .inside(ms.Chamber())
        .inoculate(strain, [ms.Founder(length=2.0)])
        .build()
    )
    for _ in range(170):
        model.step(0.02)
    joints = model.joints()
    assert model.cell_count >= 16
    assert len(joints) == model.cell_count - 1
    # Every cell but the last is followed by one other, in one line.
    follows = {joint.cell: joint.next for joint in joints}
    (first,) = {cell.id for cell in model.cells()} - set(follows.values())
    length = 1
    while first in follows:
        first = follows[first]
        length += 1
    assert length == model.cell_count
    assert max(_tip_gaps(model)) < 0.02


def test_a_strain_change_lets_go_of_a_joint() -> None:
    free = ms.Strain("free")
    chained = (
        ms.Strain("chained")
        .divides_when(ms.cell.length > 4.0)
        .chains(1.0e3)
        .becomes(free, ms.when((ms.cell.length < 4.0) & (ms.cell.x > 0.0)))
    )
    model = (
        ms.Model.builder("parting")
        .inside(ms.Chamber())
        .inoculate(chained, [ms.Founder(length=5.0)])
        .inoculate(free, [])
        .build()
    )
    model.step(0.01)
    assert len(model.joints()) == 1
    model.step(0.01)
    assert model.count(free) == 1
    assert model.joints() == []


def test_chains_of_turning_cells_are_refused() -> None:
    cell = ms.Strain("cell").divides_at(4.0).chains(100.0)
    with pytest.raises(ValueError, match="keep their parent's axis"):
        ms.Model.builder("chain").inoculate(cell.reorienting(ms.DivisionAxis.ANY)).build()
    with pytest.raises(ValueError, match="cannot tumble"):
        tumbler = ms.Strain("cell").chains(100.0).tumbles(1.0)
        ms.Model.builder("chain").inoculate(tumbler).build()
    with pytest.raises(ValueError, match="positive and finite"):
        ms.Strain("cell").chains(0.0)


def test_a_chain_is_saved_and_resumed(tmp_path: pytest.TempPathFactory) -> None:
    strain = ms.Strain("cell").grows(1.0).divides_at(3.5).chains(1.0e3)
    model = ms.Model.builder("chain").inside(ms.Chamber()).inoculate(strain, [ms.Founder()]).build()
    model.run(steps=60, dt=0.02)
    path = f"{tmp_path}/chain.json"
    model.save(path)
    resumed = ms.Model.load(path)
    for each in (model, resumed):
        each.run(steps=20, dt=0.02)
    assert len(model.joints()) == model.cell_count - 1
    np.testing.assert_array_equal(resumed.positions(), model.positions())
