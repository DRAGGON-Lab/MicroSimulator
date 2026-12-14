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
    np.testing.assert_allclose(result.length_increments, [0.2], atol=1e-6)
    assert sim.cell(cell).species == [1]
    sim.set_cell_attributes(cell, 1.0, 0)
    p.max_growth_fraction = 0.03
    result = sim.step(0.1, p)
    assert result.report.substeps > 1
    np.testing.assert_allclose(result.rest_length_increments, [0.22])
    np.testing.assert_allclose(sim.cell(cell).species, [3.2 / 3.42])


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_pole_work_and_rotation_invariant_strength(backend: ms.BackendKind) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    for dt in (0.1, 0.05, 0.025):
        load, expected, imbalance = BENCH["restrained_growth"](backend, dt)
        np.testing.assert_allclose(load, expected, atol=5e-5)
        np.testing.assert_allclose(imbalance, 0, atol=1e-5)
    for angle in (0, 17, 30, 45, 90, 130):
        np.testing.assert_allclose(BENCH["rupture"](backend, angle), 1, atol=2e-6)

    # Cross reduction boundaries and exercise the large-system dispatch.
    sim = ms.Simulation(backend)
    links: list[ms.Link] = []
    for i in range(1025):
        cell = BENCH["rod"]()
        cell.fixed = True
        cell.growth_rate = 1
        cell.direction = ms.Vec3(0.6, 0.8, 0)
        cell.position = ms.Vec3(0, 5 * (i % 32), 5 * (i // 32))
        cid = sim.add_cell(cell)
        for pole in (-1, 1):
            link = BENCH["tether"](cid, pole, 0)
            link.point = ms.Vec3(pole * 0.6, cell.position.y + pole * 0.8, cell.position.z)
            links.append(link)
    sim.set_links(links)
    p = ms.ContactDynamicsParameters()
    p.adhesion = ms.Adhesion(stiffness=20, strength=1)
    result = sim.step(0.1, p)
    np.testing.assert_allclose(result.link_tensions, np.ones(len(links)), atol=2e-6)
    assert not sim.links()


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_loaded_slip_and_normal_recovery(backend: ms.BackendKind) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    wall = BENCH["wall_recovery"]
    np.testing.assert_allclose(wall(backend, 1.0), wall(backend, 0.0), atol=1e-7)

    # The moving rod slips against a fixed neighbour. No slip row survives a gap.
    rod = BENCH["rod"]()
    rod.growth_rate = 1
    p = ms.ContactDynamicsParameters()
    growth = p.growth
    growth.law, growth.stall_load = ms.GrowthLoadLaw.LINEAR, 4
    p.growth = growth
    for distance, expected in ((0.99, True), (1.02, False)):
        sim = ms.Simulation(backend)
        fixed = BENCH["rod"]()
        fixed.fixed = True
        fixed.position = ms.Vec3(0, distance, 0)
        sim.add_cell(fixed)
        sim.add_cell(rod)
        p.pair_resistance = 1
        p.surface_friction = 0
        p.viscosity = 1
        result = sim.step(0.01, p)
        assert (result.axial_loads[1] > 0) == expected


@pytest.mark.parametrize("backend", list(ms.BackendKind))
@pytest.mark.parametrize("stiffness", [1e4, 1e6])
@pytest.mark.parametrize("law", [ms.GrowthLoadLaw.LINEAR, ms.GrowthLoadLaw.EXPONENTIAL])
def test_plate_drag_balances_elongation_and_elastic_strain(
    backend: ms.BackendKind, stiffness: float, law: ms.GrowthLoadLaw
) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    # A centered, growing rod between two pressed plates. Four tangential
    # forces of zeta * length_rate/2 each contribute a half-length lever.
    sim = ms.Simulation(backend)
    rod = BENCH["rod"]()
    rod.growth_rate = 1
    cell = sim.add_cell(rod)
    for sign in (-1.0, 1.0):
        sim.add_plane_constraint(
            ms.PlaneConstraintInit(point=(0, 0, sign * 0.495), inward_normal=(0, 0, -sign))
        )
    p = ms.ContactDynamicsParameters()
    p.surface_friction = 0.01
    p.wall_stiffness = stiffness
    growth = p.growth
    growth.law, growth.stall_load, growth.sensitivity = law, 4, 0.25
    p.growth = growth
    dt = 0.05
    normal = stiffness * (rod.radius - 0.495)
    for _ in range(3):
        before = sim.cell(cell)
        rest = before.length + before.compression
        zeta = p.surface_friction * (before.length + 2 * rod.radius) * normal / 2
        result = sim.step(dt, p)
        assert result.report.substeps == 1
        load = result.axial_loads[0]
        if law == ms.GrowthLoadLaw.LINEAR:
            factor = max(0.0, 1 - load / growth.stall_load)
        else:
            factor = math.exp(-growth.sensitivity * load)
        material = dt * rest * rod.growth_rate * factor
        compression = rest * load / p.axial_stiffness
        extension = material + before.compression - compression
        np.testing.assert_allclose(result.rest_length_increments[0], material, rtol=2e-5)
        np.testing.assert_allclose(load, zeta * extension / dt, rtol=2e-5)


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_roof_integrates_its_self_term_and_transmits_load_reciprocally(
    backend: ms.BackendKind,
) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    for modulus in (100, math.inf):
        for loaded in (0, 1):
            sim = ms.Simulation(backend)
            sim.add_plane_constraint(
                ms.PlaneConstraintInit(point=(0, 0, 0), inward_normal=(0, 0, -1))
            )
            for i in range(2):
                rod = BENCH["rod"]()
                rod.fixed = True
                rod.direction = ms.Vec3(0, 0, 1)
                rod.position = ms.Vec3(2 * i, 0, -1.49 if i == loaded else -1.55)
                sim.add_cell(rod)
            p = ms.ContactDynamicsParameters()
            p.axial_stiffness = math.inf
            p.roof_modulus, p.roof_footprint = modulus, 0.25
            result = sim.step(0.01, p)
            scale = 0.75 / (2 * math.sqrt(math.pi) * p.roof_footprint * modulus)
            force = 0.01 / (scale + 1 / p.wall_stiffness)
            np.testing.assert_allclose(result.roof_forces[loaded], force, rtol=1e-4)
            assert result.roof_forces[1 - loaded] == 0
            np.testing.assert_allclose(result.roof_displacements[loaded], force * scale, rtol=1e-4)
            q = 2**2 / (8 * p.roof_footprint**2)
            expected = force * scale * math.exp(-q) * np.i0(q)
            np.testing.assert_allclose(result.roof_displacements[1 - loaded], expected, rtol=1e-4)


def _stationary_links(
    backend: ms.BackendKind,
) -> tuple[ms.Simulation, ms.ContactDynamicsParameters]:
    sim = ms.Simulation(backend)
    for z, normal in [(-0.5, 1), (0.5, -1)]:
        sim.add_plane_constraint(
            ms.PlaneConstraintInit(inward_normal=(0, 0, normal), point=(0, 0, z))
        )
    cell = BENCH["rod"]()
    cell.fixed = True
    sim.add_cell(cell)
    p = ms.ContactDynamicsParameters()
    p.adhesion = ms.Adhesion(
        sites=3, strength=10, stiffness=10, binding_rate=3, unbinding_rate=1, seed=712
    )
    return sim, p


def _events(sim: ms.Simulation) -> list[tuple[int, int, int, int, int, int]]:
    return [
        (link.cell, link.pole, link.surface, link.count, link.binding.events, link.release.events)
        for link in sim.links()
    ]


def _confined_rod(backend: ms.BackendKind, geometry: str) -> ms.Simulation:
    sim = ms.Simulation(backend)
    if geometry == "planes":
        for axis, extent in enumerate((10.0, 10.0, 0.5)):
            for sign in (-1, 1):
                point, inward = [0.0] * 3, [0.0] * 3
                point[axis] = sign * extent
                inward[axis] = -sign
                plane = ms.PlaneConstraintInit()
                plane.point, plane.inward_normal = ms.Vec3(*point), ms.Vec3(*inward)
                sim.add_plane_constraint(plane)
    elif geometry == "box":
        sim.add_box_constraint(
            ms.BoxConstraintInit(
                half_extents=(10, 10, 0.5), allowed_region=ms.ConstraintRegion.INSIDE
            )
        )
    else:
        sim.add_cylinder_constraint(
            ms.CylinderConstraintInit(
                radius=10, half_height=0.5, allowed_region=ms.ConstraintRegion.INSIDE
            )
        )
    rod = BENCH["rod"]()
    rod.fixed = True
    sim.add_cell(rod)
    return sim


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_container_faces_match_separate_supports(backend: ms.BackendKind, tmp_path: Path) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    responses: list[list[float]] = []
    reference: list[float] = []
    for geometry, faces in (
        ("planes", [(5, 0), (6, 0)]),
        ("box", [(1, 4), (1, 5)]),
        ("cylinder", [(1, 1), (1, 2)]),
    ):
        sim = _confined_rod(backend, geometry)
        p = ms.ContactDynamicsParameters()
        p.adhesion = ms.Adhesion(sites=3, strength=10, stiffness=10, binding_rate=10, seed=712)
        # Each pole sees two supports. Even empty groups have independent clocks.
        sim.step(1e-5, p)
        pending = sim._checkpoint().world.links
        assert [(g.pole, g.surface, g.face) for g in pending] == [
            (pole, surface, face) for pole in (-1, 1) for surface, face in faces
        ]
        draws = [g.binding.threshold for g in pending]
        assert len(set(draws)) == 4
        if geometry == "planes":
            reference = draws
        elif geometry == "box":
            assert draws == reference
        path = tmp_path / "pending.json"
        ms.save_checkpoint(sim, path)
        resumed = ms.load_checkpoint(path, backend=backend)
        assert [g.binding.threshold for g in resumed._checkpoint().world.links] == draws
        resumed.step(2, p)
        assert [g.count for g in resumed.links()] == [3] * 4
        cell = resumed.cells()[0].id
        resumed.set_cell_attributes(cell, 0.1, 0)
        growth = p.growth
        growth.law, growth.stall_load = ms.GrowthLoadLaw.LINEAR, 5
        p.growth = growth
        step = resumed.step(0.1, p)
        responses.append([step.axial_loads[0], step.rest_length_increments[0]])
        left, right = resumed.divide(cell, 0.5)
        assert [(g.cell, g.pole, g.surface, g.face) for g in resumed.links()] == [
            (daughter, pole, surface, face)
            for daughter, pole in ((left, -1), (right, 1))
            for surface, face in faces
        ]
    assert responses[0][0] > 0
    for response in responses[1:]:
        np.testing.assert_allclose(response, responses[0], rtol=1e-4)


def test_link_face_must_belong_to_its_support() -> None:
    sim = _confined_rod(ms.BackendKind.CPU, "box")
    link = BENCH["tether"](sim.cells()[0].id, 1, 1)
    link.surface, link.face = 1, 6
    sim.set_links([link])
    with pytest.raises(ValueError, match="face"):
        sim._checkpoint().validate()
    p = ms.ContactDynamicsParameters()
    p.adhesion = ms.Adhesion(strength=1)
    with pytest.raises(ValueError, match="face"):
        sim.step(0.01, p)
    link.surface = 0
    with pytest.raises(ValueError, match="face"):
        sim.set_links([link])


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_attachment_resolves_small_extensions_far_from_origin(
    backend: ms.BackendKind, tmp_path: Path
) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    for x in (0, 2000):
        sim = ms.Simulation(backend)
        sim.add_plane_constraint(
            ms.PlaneConstraintInit(point=(0, 0, -0.5), inward_normal=(0, 0, 1))
        )
        rod = BENCH["rod"]()
        rod.fixed, rod.length, rod.position = True, 2.1, ms.Vec3(x, 0, 0)
        cell = sim.add_cell(rod)
        p = ms.ContactDynamicsParameters()
        p.overlap_tolerance = 1e-7
        p.adhesion = ms.Adhesion(
            strength=0.002, stiffness=100, sites=3, binding_rate=20, unbinding_rate=0, seed=17
        )
        sim.step(1, p)
        for group in sim.links():
            assert (group.binding.events, group.release.events) == (3, 0)
        assert [(g.count, g.tension) for g in sim.links()] == [(3, 0), (3, 0)]

        path = tmp_path / "anchors.json"
        ms.save_checkpoint(sim, path)
        resumed = ms.load_checkpoint(path, backend=backend)
        p.adhesion = ms.Adhesion(
            strength=0.002, stiffness=100, sites=3, binding_rate=0, unbinding_rate=0, seed=17
        )
        # At x = 2000 both stretches are smaller than the spacing of adjacent
        # float coordinates. Only the second crosses the per-link strength.
        for stretch in (0, 1e-5, 3e-5):
            resumed.set_cell_geometry(cell, rod.position, rod.direction, rod.length + 2 * stretch)
            resumed.step(0.1, p)
            if stretch < 2e-5:
                force = 3 * 100 * (resumed.cell(cell).length - rod.length) / 2
                np.testing.assert_allclose(
                    [g.tension for g in resumed.links()], [force, force], atol=1e-6
                )
            else:
                assert resumed.links() == []


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_surface_clocks_and_restart(backend: ms.BackendKind, tmp_path: Path) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    np.testing.assert_allclose(BENCH["recruitment"](backend), 0, atol=1e-6)
    sim, p = _stationary_links(backend)
    sim.step(0, p)
    assert not sim.links()
    sim.step(0.01, p)
    checkpoint = tmp_path / "clocks.json"
    ms.save_checkpoint(sim, checkpoint)
    resumed = ms.load_checkpoint(checkpoint, backend=backend)
    sim.step(0.99, p)
    for _ in range(9):
        resumed.step(0.11, p)
    single, p = _stationary_links(ms.BackendKind.CPU)
    single.step(1, p)
    assert _events(sim) == _events(resumed) == _events(single)
    assert {link.surface for link in sim.links()} == {1, 2}
    assert any(link.release.events for link in sim.links())
    for link, other in zip(sim.links(), resumed.links(), strict=True):
        for clock, reference in [(link.binding, other.binding), (link.release, other.release)]:
            np.testing.assert_allclose(clock.hazard, reference.hazard, atol=2e-5)
            np.testing.assert_allclose(clock.threshold, reference.threshold, atol=2e-6)


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_rupture_precedes_motion_and_has_no_zero_time_side_effects(backend: ms.BackendKind) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    sim = ms.Simulation(backend)
    cell = sim.add_cell(BENCH["rod"]())
    sim.set_links([BENCH["tether"](cell, 1, 2)])
    p = ms.ContactDynamicsParameters()
    p.adhesion = ms.Adhesion(stiffness=2, strength=1)
    sim.step(0, p)
    assert len(sim.links()) == 1
    sim.step(0.05, p)
    assert not sim.links()
    assert sim.cell(cell).position.x == 0


def test_physical_parameters_round_trip(tmp_path: Path) -> None:
    chamber = ms.Chamber(
        planes=[
            ms.PlaneConstraintInit(inward_normal=(0, 0, 1)),
            ms.PlaneConstraintInit(inward_normal=(0, 0, -1), point=(0, 0, 1)),
        ]
    )
    model = (
        ms.Model.builder("elastic")
        .inside(chamber)
        .inoculate(ms.Strain("rod").with_radius(0.5), [ms.Founder(position=(0, 0, 0.5))])
        .mechanics(
            ms.Mechanics(
                roof_modulus=25,
                roof_footprint=0.5,
                roof_poisson_ratio=0.25,
                roof_friction=2,
                pair_resistance=1,
            )
        )
        .build()
    )
    definition = model.definition
    spec = definition["spec"]
    assert isinstance(spec, dict)
    mechanics = spec["mechanics"]
    assert isinstance(mechanics, dict)
    assert "version" not in mechanics
    assert mechanics["roofModulus"] == 25
    assert mechanics["pairResistance"] == 1
    assert ms.Model.from_definition(definition).definition == definition
    path = tmp_path / "elastic.json"
    model.save(path)
    resumed = ms.Model.load(path)
    assert resumed.definition == definition
    resumed.step(0.1)
    with pytest.raises(ms.ModelError, match="downward horizontal plane"):
        ms.Model.builder("floor").inoculate(ms.Strain("rod"), [ms.Founder()]).mechanics(
            ms.Mechanics(roof_modulus=25)
        ).build()
    with pytest.raises(ms.ModelError, match="pair resistance"):
        ms.Model.builder("pair").inoculate(ms.Strain("rod"), [ms.Founder()]).mechanics(
            ms.Mechanics(pair_resistance=-1)
        ).build()
    for version in (1, 2):
        mechanics["version"] = version
        with pytest.raises(ValueError, match=r"unknown keys.*version"):
            ms.Model.from_definition(definition)


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_rest_length_does_not_drift_over_small_substeps(backend: ms.BackendKind) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    sim = ms.Simulation(backend)
    rod = BENCH["rod"]()
    rod.length, rod.growth_rate = 10, 0.001
    cell = sim.add_cell(rod)
    p = ms.ContactDynamicsParameters()
    p.max_growth_fraction = 8e-6
    result = sim.step(0.1, p)
    assert result.report.substeps >= 125
    np.testing.assert_allclose(sim.cell(cell).length, 10.001, atol=1e-6)
    assert sim.cell(cell).compression == 0


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_rejected_chemistry_rolls_back_surface_clocks_and_material(backend: ms.BackendKind) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    sim = ms.Simulation(backend, species_count=1)
    rod = BENCH["rod"]()
    rod.species, rod.compression, rod.growth_rate = [1], 0.2, 0.1
    cell = sim.add_cell(rod)
    sim.add_plane_constraint(ms.PlaneConstraintInit(inward_normal=(0, 0, 1), point=(0, 0, -0.5)))
    p = ms.ContactDynamicsParameters()
    p.adhesion = ms.Adhesion(strength=10, stiffness=0.01, sites=2, binding_rate=10, seed=91)
    sim.step(0.01, p)
    before = sim._checkpoint().world
    zero = ms.RateInstruction()
    zero.operation = ms.RateOp.CONSTANT
    invalid = ms.RateInstruction()
    invalid.operation = ms.RateOp.DIVIDE
    invalid.first = invalid.second = 0
    sim.set_species_rate_plan(ms.SpeciesRatePlan(1, [zero, invalid], [1]))
    with pytest.raises((ValueError, RuntimeError), match="non-finite"):
        sim.step(0.5, p)
    after = sim._checkpoint().world
    assert sim.cell(cell).length == before.cells[0].length
    assert sim.cell(cell).compression == before.cells[0].compression
    assert sim.cell(cell).species == before.cells[0].species
    assert len(before.links) == len(after.links) == 2
    for a, b in zip(before.links, after.links, strict=True):
        assert a.count == b.count
        assert a.binding.hazard == b.binding.hazard
        assert a.binding.threshold == b.binding.threshold
        assert a.binding.events == b.binding.events


def test_unequal_division_conserves_material_and_outer_link_history() -> None:
    sim = ms.Simulation(species_count=1)
    rod = BENCH["rod"]()
    rod.length, rod.compression, rod.species = 6, 0.4, [3]
    parent = sim.add_cell(rod)
    sim.set_links([BENCH["tether"](parent, pole, 3 * pole) for pole in (-1, 1)])
    children = sim.divide(parent, 0.25)
    daughters = [sim.cell(i) for i in children]
    np.testing.assert_allclose([c.compression for c in daughters], [0.1, 0.3])
    amount = sum(c.species[0] * (c.length + c.compression + 2 * c.radius) for c in daughters)
    assert math.isclose(amount, 3 * (6 + 0.4 + 1), rel_tol=1e-7)
    assert [(a.cell, a.pole) for a in sim.links()] == [(children[0], -1), (children[1], 1)]
