"""Protein-mediated, load-sharing cell bonds on the CPU."""

import json
import math
from pathlib import Path

import microsimulator as ms
import pytest
from engine import simulation_of

EXPERIMENTAL_CPU = ms.cpu(experimental_cell_adhesion=True)


def protein(
    *,
    half_density: float = 0.25,
    binding_rate: float = 1e5,
    strength: float = 0.4,
    stiffness: float = 8,
    reach: float = 0.05,
    sites: int = 4,
    unbinding_rate: float = 0,
    force_scale: float = 0,
    basal_rate: float = 0,
) -> ms.Species:
    return ms.Species("A").with_cell_adhesion(
        half_density=half_density,
        binding_rate=binding_rate,
        strength=strength,
        stiffness=stiffness,
        reach=reach,
        sites=sites,
        unbinding_rate=unbinding_rate,
        force_scale=force_scale,
        basal_rate=basal_rate,
    )


def pair(
    a: ms.Species, left: float = 1.0, right: float | None = 1.0, gap: float = 0.0, rate: float = 0.0
) -> ms.Model:
    builder = ms.Model.builder("pair").on(EXPERIMENTAL_CPU).seed(43)
    for name, y, level in (("left", 0, left), ("right", 1 + gap, right)):
        strain = ms.Strain(name)
        if level is not None:
            strain.expresses(a, rate).starting_with(a, level)
        builder.inoculate(strain, [ms.Founder(position=(0, y, 2), length=2, radius=0.5)])
    return builder.build()


def test_pair_rate_and_single_group(tmp_path: Path) -> None:
    # B/S = r/2. For C = 1 and 1/3, activities are 1/2 and 1/4.
    sites = 20000
    model = pair(protein(sites=sites, binding_rate=10, unbinding_rate=2), right=1 / 3)
    model.step(0)
    assert not model.cell_bonds()
    model.step(0.1)
    (bond,) = model.cell_bonds()
    # The less abundant partner sets the association rate per free site.
    p = -math.expm1(-10 * 0.25 * 0.1)
    assert abs(bond.count - sites * p) < 5 * math.sqrt(sites * p * (1 - p))
    assert bond.species == "A"
    assert bond.first_id < bond.second_id
    assert bond.tension == 0
    path = tmp_path / "pair.json"
    model.save(path)
    replay = ms.Model.load(path, EXPERIMENTAL_CPU)
    for _ in range(4):
        assert replay.cell_bonds()[0].count == model.cell_bonds()[0].count
        model.step(0.1)
        replay.step(0.1)


def test_only_the_limiting_partner_controls_binding() -> None:
    a = protein(sites=4096, binding_rate=10)

    def count(left: float, right: float) -> int:
        model = pair(a, left, right)
        model.step(0.1)
        return model.cell_bonds()[0].count

    # Identical seed and pair IDs give the same site draws. Changing the
    # partner in excess or exchanging the two cells must leave them unchanged.
    baseline = count(0.25, 0.25)
    assert 0 < baseline < count(1, 1)
    assert count(0.25, 10) == count(10, 0.25) == baseline


def test_capture_rate_fades_across_the_gap() -> None:
    sites = 20000
    model = pair(protein(reach=0.125, binding_rate=10, sites=sites), gap=0.0625)
    model.step(0.1)
    # Half of the protein response and half of the contact rate.
    p = -math.expm1(-10 * 0.5 * 0.5 * 0.1)
    assert abs(model.cell_bonds()[0].count - sites * p) < 5 * math.sqrt(sites * p * (1 - p))


def test_expression_and_capture() -> None:
    for partner, gap in [(None, 0), (0.0, 0), (1.0, 0.06)]:
        model = pair(protein(), right=partner, gap=gap)
        model.step(0.01)
        assert not model.cell_bonds()
    model = pair(protein(), left=0, right=0, rate=100)
    model.step(0.01)
    assert not model.cell_bonds()
    model.step(0.01)
    assert model.cell_bonds()[0].count == 4


def test_invalid_density() -> None:
    with pytest.raises(ValueError, match="density"):
        pair(protein(half_density=0))


def test_density_changes_with_radius_and_not_length() -> None:
    a = protein(sites=20000, binding_rate=10)
    strain = ms.Strain("producer").expresses(a, 0).starting_with(a, 1)

    def count(radius: float, length: float) -> int:
        model = (
            ms.Model.builder("density")
            .on(EXPERIMENTAL_CPU)
            .seed(42)
            .inoculate(
                strain,
                [
                    ms.Founder(position=(0, y, 2), length=length, radius=radius)
                    for y in (0, 2 * radius)
                ],
            )
            .build()
        )
        model.step(0.1)
        return model.cell_bonds()[0].count

    for radius in (0.25, 0.5, 1):
        expected = -math.expm1(-radius / (radius + 0.5))
        n = count(radius, 1)
        assert abs(n / 20000 - expected) < 0.02
        assert n == count(radius, 4)


def test_basal_rate_and_zero_reach() -> None:
    a = protein(basal_rate=1e5, reach=0)
    model = pair(a, left=0, right=0)
    model.step(0.01)
    assert model.cell_bonds()[0].count == 4
    control = pair(a, left=0, right=None)
    control.step(0.01)
    assert not control.cell_bonds()


def test_force_per_link_controls_release() -> None:
    # Bind at rest, then impose a displacement with both cells fixed.
    # Remove all free protein so no replacement links can form.
    for sites in [1000, 4000]:
        a = protein(sites=sites, unbinding_rate=1, force_scale=0.125, stiffness=1)
        m = pair(a)
        m.step(0.01)
        sim = simulation_of(m)
        for cell in m.ids():
            sim.set_cell_fixed(int(cell), True)
            sim.set_species(int(cell), [0])
        sim.set_cell_geometry(int(m.ids()[1]), ms.Vec3(0, 1.125, 2), ms.Vec3(1, 0, 0), 2)
        m.step(0.1)
        (bond,) = m.cell_bonds()
        assert math.isclose(bond.tension, sites * 0.125, rel_tol=0.002)
        p = math.exp(-0.1 * math.e)
        assert abs(bond.count - sites * p) < 5 * math.sqrt(sites * p * (1 - p))


def test_rupture_does_not_recapture_until_next_step() -> None:
    m = pair(protein(reach=0.25))
    m.step(0.01)
    sim = simulation_of(m)
    for cell in m.ids():
        sim.set_cell_fixed(int(cell), True)
    sim.set_cell_geometry(int(m.ids()[1]), ms.Vec3(0, 1.125, 2), ms.Vec3(1, 0, 0), 2)
    m.step(0.01)
    assert not m.cell_bonds()
    m.step(0.01)
    assert math.isclose(m.cell_bonds()[0].rest, 1.125)


def test_division_and_removal() -> None:
    a = protein()
    parent = (
        ms.Strain("parent")
        .expresses(a, 1)
        .starting_with(a, 1)
        .divides_when((a > 1.005) & (ms.cell.length > 3), ms.Jitter.NONE)
    )
    other = ms.Strain("neighbor").expresses(a, 1).starting_with(a, 1).dies_when(a > 1.015)
    model = (
        ms.Model.builder("division")
        .on(EXPERIMENTAL_CPU)
        .inoculate(parent, [ms.Founder(length=4, position=(0, 0, 2))])
        .inoculate(other, [ms.Founder(length=2, position=(4, 0, 2))])
        .build()
    )
    model.step(0.01)
    (before,) = model.cell_bonds()
    assert math.isclose(before.first_fraction, 0.5)
    # A zero-duration step processes division without any capture trials.
    sim = simulation_of(model)
    model.step(0)
    (after,) = model.cell_bonds()
    assert after.first_id == before.second_id
    assert after.second_id != before.first_id
    assert math.isclose(after.second_fraction, 0.5)
    assert after.count == 4
    sim.set_species(before.second_id, [1.1])
    model.step(0)
    assert not model.cell_bonds()


def test_rule_consistency_and_backend() -> None:
    strain = ms.Strain("left").expresses(protein(), 1)

    def builder() -> ms.ModelBuilder:
        return ms.Model.builder("invalid").inoculate(strain, [ms.Founder()])

    with pytest.raises(ValueError, match="mechanics"):
        builder().without_mechanics().build()
    with pytest.raises(ValueError, match="CPU"):
        builder().on(ms.cuda()).build()
    with pytest.raises(ValueError, match="conflicting"):
        builder().inoculate(ms.Strain("right").expresses(protein(sites=2), 1)).build()


def pull(speed: float = 10, strength: float = 1, sites: int = 4) -> ms.Model:
    width, length, height = 12.0, 40.0, 4.0
    env = (
        ms.Environment(
            ms.Layout(
                boxes=[((0.0, 0.0, 0.0), (width, length, height))],
                size=(width, length),
                ports=[
                    ms.Port(ms.GridFace.Y_LOWER, 0.0, width, speed=speed),
                    ms.Port(ms.GridFace.Y_UPPER, 0.0, width),
                ],
                resolved_flow=True,
            )
        )
        .carrying(ms.Signal("dye"), ms.Medium(diffusion=400.0))
        .resolved_at((1.0, 1.0, 1.0))
    )
    a = ms.Species("A").with_cell_adhesion(
        half_density=0.25, binding_rate=1e6, sites=sites, strength=strength, stiffness=1, reach=0.1
    )
    strain = ms.Strain("cell").expresses(a, 0.0).starting_with(a, 1.0)
    m = (
        ms.Model.builder("pull")
        .on(EXPERIMENTAL_CPU)
        .inside(env)
        .inoculate(
            strain,
            [
                ms.Founder(position=(6.0, y, 2.0), length=2.0, fixed=fixed)
                for y, fixed in [(10.0, True), (11.0, False)]
            ],
        )
        .time_unit("s")
        .build()
    )
    m.step(0.001)
    m.run(steps=30, dt=0.01)
    return m


def test_flow_load_and_rupture() -> None:
    slow = pull(10)
    fast = pull(20)
    load = slow.cell_bonds()[0].tension
    assert load > 0
    assert math.isclose(fast.cell_bonds()[0].tension, 2 * load, rel_tol=0.002)
    strength = 1.5 * load / 4
    assert pull(10, strength, 4).cell_bonds()[0].count == 4
    for speed, sites in [(10, 2), (20, 4)]:
        free = pull(speed, strength, sites)
        assert not free.cell_bonds()
        assert free.positions()[1, 1] > fast.positions()[1, 1] + 1


def test_obstacle_blocks_capture() -> None:
    a = protein()
    wall = ms.BoxConstraintInit(center=(0, 0.52, 2), half_extents=(2, 0.01, 1))
    model = (
        ms.Model.builder("wall")
        .on(EXPERIMENTAL_CPU)
        .inside(ms.Chamber(boxes=[wall]))
        .inoculate(
            ms.Strain("producer").expresses(a, 0).starting_with(a, 1),
            [ms.Founder(length=2, position=(0, y, 2)) for y in (0, 1.04)],
        )
        .build()
    )
    model.step(0.01)
    assert not model.cell_bonds()


def test_independent_groups_and_compaction() -> None:
    a = protein()
    b = ms.Species("B").with_cell_adhesion(
        half_density=0.5, binding_rate=1e5, strength=0.1, sites=3
    )
    producer = (
        ms.Strain("producer")
        .expresses(a, 0)
        .expresses(b, 0)
        .starting_with(a, 1)
        .starting_with(b, 1)
    )
    model = (
        ms.Model.builder("compaction")
        .on(EXPERIMENTAL_CPU)
        .inoculate(ms.Strain("unrelated"), [ms.Founder(position=(20, 0, 2))])
        .inoculate(producer, [ms.Founder(length=2, position=(0, y, 2)) for y in (0, 1)])
        .build()
    )
    model.step(0.01)
    simulation_of(model).remove_cell(1)
    model.step(0.01)
    assert [(g.first_id, g.second_id, g.species, g.count) for g in model.cell_bonds()] == [
        (2, 3, "A", 4),
        (2, 3, "B", 3),
    ]


def test_failed_step_restores_groups(tmp_path: Path) -> None:
    a = protein()
    x = ms.Species("x")
    strain = (
        ms.Strain("producer")
        .expresses(a, 1)
        .starting_with(a, 1)
        # A finite linear reporter overflows binary32 only after the second step.
        .reports(x, 3.2e38 * a)
        .dies_when((a > 1.0005) & (ms.cell.y > 0.5))
    )
    model = (
        ms.Model.builder("retry")
        .on(EXPERIMENTAL_CPU)
        .inoculate(strain, [ms.Founder(length=2, position=(0, y, 2)) for y in (0, 1)])
        .build()
    )
    model.step(0.001)
    assert model.cell_bonds()
    before, after = tmp_path / "before.json", tmp_path / "after.json"
    model.save(before)
    with pytest.raises((ValueError, RuntimeError), match="not finite"):
        model.step(0.1)
    model.save(after)
    assert before.read_bytes() == after.read_bytes()


def test_neighbors_can_load_and_rupture_a_group() -> None:
    # Two symmetric neighbors push the free cell away from its fixed partner.
    # Both miss the fixed partner, and their transverse forces cancel.
    def pushed(strength: float) -> ms.Model:
        a = protein(strength=strength)
        producer = ms.Strain("cell").expresses(a, 0).starting_with(a, 1)
        model = (
            ms.Model.builder("push")
            .on(EXPERIMENTAL_CPU)
            .inoculate(
                producer,
                [
                    ms.Founder(position=(0, 0, 2), length=2, fixed=True),
                    ms.Founder(position=(0, 1, 2), length=2),
                ],
            )
            .inoculate(
                ms.Strain("neighbor"),
                [ms.Founder(position=(0, 0.55, z), length=2, fixed=True) for z in (0, 4)],
            )
            .build()
        )
        model.step(0.01)
        assert model.cell_bonds()[0].tension == 0
        sim = simulation_of(model)
        for i, z in [(3, 1.16), (4, 2.84)]:
            sim.set_cell_geometry(i, ms.Vec3(0, 0.55, z), ms.Vec3(1, 0, 0), 2)
        model.step(0.01)
        return model

    held = pushed(10)
    # The linearized contact normal has y component 0.45/d. Removing
    # overlap 1-d at both points takes this much translation in y.
    d = math.hypot(0.45, 0.84)
    expected = 4 * 8 * (1 - d) * d / 0.45
    assert math.isclose(held.cell_bonds()[0].tension, expected, rel_tol=0.02)
    assert not pushed(0.1).cell_bonds()


@pytest.mark.parametrize("reach", [0.0, 0.001])
@pytest.mark.parametrize("length", [4.0, 6.0])
def test_nearly_parallel_capture_uses_minimum_gap(reach: float, length: float) -> None:
    # The axes cross in projection. The surfaces touch halfway along each rod
    # even though the two mechanical witnesses are both outside capture range.
    a = protein(reach=reach)
    strain = ms.Strain("rod").expresses(a, 0).starting_with(a, 1)
    founders = [
        ms.Founder(length=length, position=(0, 0, z), direction=(1, y, 0), fixed=True)
        for y, z in [(0, 2), (0.05, 3)]
    ]
    model = ms.Model.builder("pair").on(EXPERIMENTAL_CPU).inoculate(strain, founders).build()
    contacts = model.find_cell_contacts().contacts
    assert len(contacts) == 2
    assert all(c.signed_separation > reach for c in contacts)
    model.step(0.01)
    (group,) = model.cell_bonds()
    assert group.count == 4
    assert math.isclose(group.rest, 1, abs_tol=1e-6)
    assert abs(group.first_fraction) < 1e-4
    assert abs(group.second_fraction) < 1e-4


def test_conflict_locates_second_strain() -> None:
    document = json.loads(json.dumps(pair(protein()).run_definition))
    strains = document["spec"]["model"]["spec"]["strains"]
    strains[1]["cellAdhesion"][0]["value"]["strength"] = 2
    (issue,) = ms.validate_document(document)
    assert issue.path == "$.spec.model.spec.strains[1].cellAdhesion[0].value"


def test_both_bond_endpoints_divide_in_the_same_step() -> None:
    a = protein()
    strain = (
        ms.Strain("rod")
        .expresses(a, 1)
        .starting_with(a, 1)
        .divides_when((a > 1.005) & (ms.cell.length > 3), ms.Jitter.NONE)
    )
    model = (
        ms.Model.builder("two divisions")
        .on(EXPERIMENTAL_CPU)
        .inoculate(strain, [ms.Founder(length=4, position=(x, 0, 2)) for x in (0, 5)])
        .build()
    )
    model.step(0.01)
    (before,) = model.cell_bonds()
    model.step(0)
    (after,) = model.cell_bonds()
    assert (after.first_id, after.second_id) == (4, 5)
    assert (after.first_fraction, after.second_fraction) == (0.5, -0.5)
    assert after.count == before.count


def test_adhesion_requires_local_opt_in_even_after_save(tmp_path: Path) -> None:
    model = pair(protein())
    model.step(0.01)
    for document in (model.definition, model.run_definition):
        (issue,) = ms.validate_document(document)
        assert issue.path.endswith(".strains[0].cellAdhesion")
        assert "outside the current proof" in issue.message
        with pytest.raises(ms.ModelError, match="outside the current proof"):
            ms.Model.from_definition(document)
        ms.Model.from_definition(document, EXPERIMENTAL_CPU)

    path = tmp_path / "experimental.json"
    model.save(path)
    with pytest.raises(ms.ModelError, match="outside the current proof"):
        ms.Model.load(path)
    assert ms.Model.load(path, EXPERIMENTAL_CPU).cell_bonds()[0].count == 4


def test_experimental_adhesion_keeps_unrelated_checks() -> None:
    with pytest.raises(ms.ModelError, match="may be negative"):
        pair(protein(), rate=-1)


@pytest.mark.parametrize(
    "member", ["bindingRate", "unbindingRate", "stiffness", "reach", "forceScale"]
)
def test_invalid_link_parameter_location(member: str) -> None:
    document = json.loads(json.dumps(pair(protein()).definition))
    document["spec"]["strains"][0]["cellAdhesion"][0]["value"][member] = -1
    (issue,) = ms.validate_document(document)
    assert issue.path == f"$.spec.strains[0].cellAdhesion[0].value.{member}"
