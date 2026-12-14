"""Daughter placement is a seeded event distinct from mechanical relaxation."""

from __future__ import annotations

import math
from pathlib import Path
from typing import Any, cast

import microsimulator as ms
import numpy as np
import pytest

Vector = tuple[float, float, float]
Z: Vector = (0, 0, 1)


def _place(
    law: ms.DivisionOrientation | None,
    direction: Vector = (1, 0, 0),
    count: int = 1,
    override: ms.DivisionOrientation | None = None,
) -> ms.Model:
    strain = ms.Strain("rod").divides_when(ms.cell.length >= 3)
    if override is not None:
        strain.division_orientation(override)
    builder = ms.Model.builder("placement").seed(17).inside(ms.Chamber()).without_mechanics()
    if law is not None:
        builder.division_orientation(law)
    founders = [
        ms.Founder(position=(8 * i, 0, 0), length=4, direction=direction) for i in range(count)
    ]
    model = builder.inoculate(strain, founders).build()
    restored = ms.Model.from_definition(model.run_definition)
    restored.step(0)
    return restored


def test_default_turn_and_overrides() -> None:
    law = ms.planar_turn(0.4, Z)
    direction: Vector = (3, 1, 2)
    inherited = np.tile(direction, (2, 1)) / math.sqrt(14)
    # A model that states no rule turns each daughter about z by at most 0.001 rad.
    default = _place(None, direction).directions()
    np.testing.assert_array_equal(default, _place(ms.surface_colony_turn(), direction).directions())
    np.testing.assert_array_equal(default[:, 2], np.float32(inherited[:, 2]))
    turned = np.linalg.norm(default - inherited, axis=1)
    assert np.all((turned > 0) & (turned < 0.001))
    for model in (
        _place(ms.exact_orientation(), direction),
        _place(ms.planar_turn(0, Z), direction),
        _place(ms.isotropic_turn(0), direction),
        _place(law, direction, override=ms.exact_orientation()),
    ):
        np.testing.assert_allclose(model.directions(), inherited, rtol=0, atol=1e-7)
    rotated = _place(ms.exact_orientation(), override=law).directions()
    np.testing.assert_allclose(rotated, [[math.cos(0.4), math.sin(0.4), 0]] * 2, atol=1e-7)


def test_default_spread_does_not_depend_on_the_heading_of_the_founders() -> None:
    def spread(heading: float) -> float:
        along = (math.cos(heading), math.sin(heading), 0.0)
        strain = ms.Strain("rod").with_radius(0.4).grows(1.0).divides_at(ms.uniform(3.5, 4.0))
        model = (
            ms.Model.builder("heading")
            .seed(5)
            .inoculate(strain, [ms.Founder(direction=along, length=3.5)])
            .build()
        )
        model.run(steps=200, dt=0.02)
        positions = model.positions().astype(float)
        return float(np.ptp(positions[:, 1] * along[0] - positions[:, 0] * along[1]))

    assert spread(0.0) > 1
    assert math.isclose(spread(0.3), spread(0.0), rel_tol=0.02)


def test_reject_impossible_rules() -> None:
    for axis in ((0, 0, 0), (0, math.inf, 1), (math.nan, 0, 0)):
        with pytest.raises(ms.ModelError, match="axis"):
            ms.planar_turn(0.1, axis)
    document = cast(dict[str, Any], _place(None).definition)
    document["spec"]["divisionOrientation"] = {"type": "Planar", "axis": [0, 0, 1]}
    with pytest.raises(ValueError, match="angle"):
        ms.Model.from_definition(document)


def test_rotating_parent_and_normal_together_rotates_each_draw() -> None:
    draws = ms.normal(0, 0.1).at_least(-0.2).at_most(0.2)
    first = _place(ms.planar_turn(draws, (0, 0, 2)), (3, 0, 4), 20)
    rotated = _place(ms.planar_turn(draws, (1, 0, 0)), (4, 3, 0), 20)
    np.testing.assert_allclose(first.directions()[:, [2, 0, 1]], rotated.directions(), atol=2e-7)
    np.testing.assert_allclose(first.directions()[:, 2], 0.8, atol=1e-7)
    np.testing.assert_allclose(np.max(np.abs(first.directions()[:, 1])), 0.6 * math.sin(0.2))


def test_independent_uniform_turns_have_triangular_sister_opening() -> None:
    model = _place(ms.surface_colony_turn(), count=2048)
    placed = np.asarray([event.placed_directions for event in model.last_step.division_events])
    angles = np.arctan2(placed[:, :, 1], placed[:, :, 0])
    a = 0.001
    assert np.max(np.abs(angles)) <= a + 1e-9
    assert abs(float(np.mean(angles))) < a * 0.04
    assert abs(float(np.corrcoef(angles.T)[0, 1])) < 0.08
    opening = angles[:, 1] - angles[:, 0]
    np.testing.assert_allclose(np.std(opening), a * math.sqrt(2 / 3), rtol=0.06)
    np.testing.assert_allclose(np.mean(np.abs(opening) > a), 0.25, atol=0.04)
    np.testing.assert_allclose(np.std(angles.mean(axis=1)), a / math.sqrt(6), rtol=0.06)


@pytest.mark.parametrize("axis", [0, 2])
def test_isotropic_azimuth_has_no_preferred_transverse_direction(axis: int) -> None:
    direction: Vector = Z if axis == 2 else (1, 0, 0)
    # Normal sampling uses two random numbers. Its magnitude must be independent of azimuth.
    model = _place(ms.isotropic_turn(ms.normal(0.4, 0.05)), direction, 1536)
    u = model.directions()
    theta = np.arccos(u[:, axis])
    transverse = np.delete(u, axis, axis=1) / np.sin(theta[:, None])
    np.testing.assert_allclose(np.mean(theta), 0.4, atol=0.005)
    np.testing.assert_allclose(np.std(theta), 0.05, atol=0.004)
    np.testing.assert_allclose(transverse.mean(axis=0), 0, atol=0.05)
    np.testing.assert_allclose(transverse.T @ transverse / len(u), np.eye(2) * 0.5, atol=0.04)
    for channel in transverse.T:
        assert abs(float(np.corrcoef(theta, channel)[0, 1])) < 0.08


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_equivalent_floor_and_checkpoint_replay(backend: ms.BackendKind, tmp_path: Path) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    plane = ms.PlaneConstraintInit(inward_normal=Z)
    builder = (
        ms.Model.builder("floor")
        .on(ms.Backend(backend))
        .seed(42)
        .division_orientation(ms.surface_colony_turn())
        .inoculate(
            ms.Strain("rod").grows(1).divides_at(3.5), [ms.Founder(position=(0, 0, 0.5), length=2)]
        )
    )
    floor = builder.inside(ms.Substrate()).build()
    chamber = builder.inside(ms.Chamber(planes=[plane])).build()
    floor.run(steps=25, dt=0.05)
    path = tmp_path / "resume.json"
    floor.save(path)
    resumed = ms.Model.load(path, ms.Backend(backend))
    chamber.run(steps=25, dt=0.05)
    moved = False
    seen = 0
    for _ in range(50):
        for model in (floor, chamber, resumed):
            model.step(0.05)
            np.testing.assert_array_equal(model.ids(), floor.ids())
            np.testing.assert_array_equal(model.positions(), floor.positions())
            np.testing.assert_array_equal(model.directions(), floor.directions())
        by_id = dict(zip(floor.ids().tolist(), floor.directions(), strict=True))
        events = floor.last_step.division_events
        assert len(events) == floor.last_step.divisions
        for event in events:
            seen += 1
            assert event.parent_id not in by_id
            np.testing.assert_array_equal(
                event.final_directions, [by_id[i] for i in event.daughter_ids]
            )
            moved |= event.placed_directions != event.final_directions
    assert moved and seen > 2


@pytest.mark.parametrize("axis", [Z, (0, 1, 0)])
def test_turn_preserves_capsule_clearance_at_a_floor(axis: Vector) -> None:
    m = (
        ms.Model.builder("tilt")
        .division_orientation(ms.planar_turn(-0.35, axis))
        .inoculate(
            ms.Strain("rod").divides_when(ms.cell.length >= 3),
            [ms.Founder(length=4, direction=(3, 0, 4))],
        )
        .build()
    )
    parent = m.directions()[0].copy()
    m.step(0)
    (event,) = m.last_step.division_events
    np.testing.assert_array_equal(event.parent_direction, parent)
    clearance = m.positions()[:, 2] - m.radii() - 0.5 * m.lengths() * np.abs(m.directions()[:, 2])
    assert np.min(clearance) >= -2e-6


@pytest.mark.parametrize("backend", list(ms.BackendKind))
@pytest.mark.parametrize("dt", [0.0, 0.05])
def test_turn_is_invariant_under_equivalent_flat_boundaries(
    backend: ms.BackendKind, dt: float
) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    floor = ms.PlaneConstraintInit(inward_normal=Z)
    lower = ms.PlaneConstraintInit(point=(0, 0, -100), inward_normal=Z)
    upper = ms.PlaneConstraintInit(point=(0, 0, 100), inward_normal=(0, 0, -1))
    box = ms.BoxConstraintInit(
        center=(0, 0, 10), half_extents=(10, 10, 10), allowed_region=ms.ConstraintRegion.INSIDE
    )
    tube = ms.CylinderConstraintInit(
        center=(0, 0, 10), radius=10, half_height=10, allowed_region=ms.ConstraintRegion.INSIDE
    )
    builder = (
        ms.Model.builder("equivalent supports")
        .on(ms.Backend(backend))
        .division_orientation(ms.planar_turn(0.35, (0, 1, 0)))
        .inoculate(
            ms.Strain("rod").divides_when(ms.cell.length >= 3),
            [ms.Founder(length=4, position=(0, 0, 0.5))],
        )
    )
    reference = builder.inside(ms.Chamber(planes=[floor])).build()
    reference.step(dt)
    for chamber in (
        ms.Chamber(planes=[floor, lower]),
        ms.Chamber(planes=[upper, lower, floor]),
        ms.Chamber(boxes=[box]),
        ms.Chamber(cylinders=[tube]),
    ):
        model = builder.inside(chamber).build()
        model.step(dt)
        np.testing.assert_allclose(model.positions(), reference.positions(), atol=1e-6)
        np.testing.assert_allclose(model.directions(), reference.directions(), atol=1e-6)
        reach = model.radii() + 0.5 * model.lengths() * np.abs(model.directions()[:, 2])
        np.testing.assert_allclose(model.positions()[:, 2], reach, atol=1e-6)


def test_turn_respects_joint_support_and_leaves_a_blocked_turn_for_relaxation() -> None:
    floor = ms.PlaneConstraintInit(inward_normal=Z)
    side = ms.PlaneConstraintInit(inward_normal=(0, 1, 0))
    ceiling = ms.PlaneConstraintInit(point=(0, 0, 1), inward_normal=(0, 0, -1))
    builder = (
        ms.Model.builder("corner")
        .division_orientation(ms.planar_turn(0.35, (0, -1, 1)))
        .inoculate(
            ms.Strain("rod").divides_when(ms.cell.length >= 3),
            [ms.Founder(length=4, position=(0, 0.5, 0.5))],
        )
    )
    for planes in ([floor, side], [side, floor]):
        model = builder.inside(ms.Chamber(planes=planes)).build()
        model.step(0)
        for axis in (1, 2):
            reach = model.radii() + 0.5 * model.lengths() * np.abs(model.directions()[:, axis])
            np.testing.assert_allclose(model.positions()[:, axis], reach, atol=1e-6)
    # An almost closed wedge has a mathematical solution far outside the
    # motion of the tips. A turn must not move the daughter down the channel.
    wedge = ms.PlaneConstraintInit(
        point=(0, 0.5 - 0.5 * math.sin(0.1), 0.5 + 0.5 * math.cos(0.1)),
        inward_normal=(0, math.sin(0.1), -math.cos(0.1)),
    )
    for planes in ([floor, side, ceiling], [ceiling, floor, side], [wedge, floor], [floor, wedge]):
        model = builder.inside(ms.Chamber(planes=planes)).build()
        model.step(0)
        np.testing.assert_allclose(model.positions()[:, 1:], 0.5, atol=1e-6)


def test_placement_records_work_at_inherited_poles() -> None:
    model = (
        ms.Model.builder("work")
        .inside(
            ms.Substrate().with_surface(ms.Surface(adhesion=ms.Adhesion(strength=1, stiffness=10)))
        )
        .division_orientation(ms.planar_turn(0.4, Z))
        .inoculate(
            ms.Strain("rod").with_radius(0.5).divides_when(ms.cell.length >= 3),
            [ms.Founder(length=4, direction=(1, 0, 0))],
        )
        .build()
    )
    links: list[ms.Link] = []
    for pole in (-1, 1):
        link = ms.Link()
        link.cell, link.pole, link.surface = int(model.ids()[0]), pole, 1
        link.point = ms.Vec3(2 * pole, 0, 0.5)
        links.append(link)
    model.simulation.set_links(links)
    model.step(0)
    (event,) = model.last_step.division_events
    assert event.split_time == 0
    assert event.parent_length == 4
    assert event.radius == 0.5
    np.testing.assert_allclose(event.parent_position, [0, 0, 0.5])
    np.testing.assert_allclose(event.placed_lengths, [1.5, 1.5])
    np.testing.assert_allclose(event.final_positions, event.placed_positions)
    np.testing.assert_allclose(event.final_lengths, event.placed_lengths)
    assert len(event.inherited_springs) == len(model.simulation.links()) == 2
    for spring in event.inherited_springs:
        i = event.daughter_ids.index(spring.daughter_id)
        assert spring.surface == 1 and spring.count == 1
        assert spring.pole == (-1, 1)[i]
        arm = spring.pole * 0.75 * np.array(event.placed_directions[i])
        displacement = np.array(event.placed_positions[i]) + arm - spring.anchor
        np.testing.assert_allclose(spring.displacement, displacement, atol=2e-7)
        np.testing.assert_allclose(spring.energy_change, 5 * displacement @ displacement, atol=2e-7)
        assert spring.energy_change > 0
    model.step(0.01)
    assert not model.simulation.links()
