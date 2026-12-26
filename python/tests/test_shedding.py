"""Particles of matrix that cells shed around themselves."""

from __future__ import annotations

import math

import microsimulator as ms
import pytest

BACKENDS = [backend for backend in ms.BackendKind if ms.backend_available(backend)]
PARTICLE = 0.25


def _biomass(cell: ms.CellSnapshot) -> float:
    return math.pi * cell.radius**2 * (cell.length + 2.0 * cell.radius)


def _shedding(rate: float, jitter: ms.Jitter = ms.Jitter.XYZ) -> tuple[ms.Strain, ms.Strain]:
    slime = ms.Strain("slime").with_radius(PARTICLE)
    cell = ms.Strain("cell").divides_at(100.0, jitter).sheds(slime, rate)
    return cell, slime


def test_matrix_comes_at_the_stated_rate() -> None:
    cell, slime = _shedding(0.05)
    founders = [
        ms.Founder(position=(20.0 * column, 20.0 * row, 0.0), length=2.0, fixed=True)
        for column in range(10)
        for row in range(10)
    ]
    model = (
        ms.Model.builder("shedding")
        .seed(4)
        .inside(ms.Chamber())
        .inoculate(cell, founders)
        .inoculate(slime, [])
        .build()
    )
    for _ in range(40):
        model.step(0.5)
    cells = model.cells()
    own = sum(_biomass(each) for each in cells if each.cell_type == 0)
    matrix = sum(_biomass(each) for each in cells if each.cell_type == 1)
    # Each step rounds what a cell owes to a whole number at random, so the sum
    # over the 4,000 steps of single cells is off by about one part in a
    # hundred.
    assert model.count(cell) == 100
    assert abs(matrix / (own * 0.05 * 20.0) - 1.0) < 0.03


@pytest.mark.parametrize("backend", BACKENDS)
def test_matrix_starts_where_it_touches_its_cell(backend: ms.BackendKind) -> None:
    cell, slime = _shedding(0.2)
    model = (
        ms.Model.builder("touching")
        .on(ms.Backend(backend))
        .seed(8)
        .inside(ms.Chamber())
        .inoculate(cell, [ms.Founder(length=4.0, fixed=True)])
        .inoculate(slime, [])
        .build()
    )
    model.step(1.0)
    (parent,) = (each for each in model.cells() if each.cell_type == 0)
    particles = [each for each in model.cells() if each.cell_type == 1]
    assert len(particles) > 5
    for particle in particles:
        assert particle.length == 0.0
        beyond = max(abs(particle.position.x - parent.position.x) - 0.5 * parent.length, 0.0)
        distance = math.hypot(beyond, particle.position.y, particle.position.z)
        # Particles that start on one another push each other outward.
        assert distance > parent.radius + PARTICLE - 2.0e-3
    nearest = min(
        math.hypot(
            max(abs(each.position.x - parent.position.x) - 0.5 * parent.length, 0.0),
            each.position.y,
            each.position.z,
        )
        for each in particles
    )
    assert abs(nearest - parent.radius - PARTICLE) < 2.0e-3


def test_matrix_stays_in_the_plane_and_out_of_walls() -> None:
    planar, slime = _shedding(0.2, ms.Jitter.XY)
    solid, _ = _shedding(0.2)
    for cell, flat in ((planar, True), (solid, False)):
        model = (
            ms.Model.builder("floor")
            .seed(2)
            .inoculate(cell, [ms.Founder(length=3.0, fixed=True)])
            .inoculate(slime, [])
            .build()
        )
        for _ in range(5):
            model.step(0.5)
        heights = [each.position.z for each in model.cells() if each.cell_type == 1]
        assert len(heights) > 8
        if flat:
            assert max(abs(height - 0.5) for height in heights) < 1.0e-3
        else:
            assert min(heights) > PARTICLE - 2.0e-3
            assert max(heights) > 0.8


def test_a_run_that_sheds_repeats_and_resumes(tmp_path: pytest.TempPathFactory) -> None:
    def run() -> ms.Model:
        cell, slime = _shedding(0.1)
        cell = cell.grows(0.5).divides_at(3.5)
        builder = ms.Model.builder("again").seed(3).inside(ms.Chamber())
        return builder.inoculate(cell, [ms.Founder()]).inoculate(slime, []).build()

    first, second = run(), run()
    for _ in range(20):
        first.step(0.1)
        second.step(0.1)
    assert (first.positions() == second.positions()).all()
    path = f"{tmp_path}/shed.json"
    second.save(path)
    resumed = ms.Model.load(path)
    for _ in range(10):
        first.step(0.1)
        resumed.step(0.1)
    assert (first.positions() == resumed.positions()).all()


def test_matrix_has_to_be_another_strain_of_the_model() -> None:
    cell, slime = _shedding(0.1)
    with pytest.raises(ValueError, match="does not inoculate"):
        ms.Model.builder("missing").inoculate(cell, [ms.Founder()]).build()
    with pytest.raises(ValueError, match="of its own kind"):
        slime.sheds(slime, 0.1)
    with pytest.raises(ValueError, match="needs the model's mechanics"):
        builder = ms.Model.builder("still").inoculate(cell, [ms.Founder()]).inoculate(slime, [])
        builder.without_mechanics().build()
