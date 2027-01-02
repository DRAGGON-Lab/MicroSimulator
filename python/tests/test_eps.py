"""Conservative surface exchange and mechanical response of EPS on CPU."""

from __future__ import annotations

import json
import math
from collections.abc import Callable
from pathlib import Path
from typing import Any, cast

import microsimulator as ms
import numpy as np
import pytest

CPU = ms.cpu(experimental_eps=True)
SAME = ms.MatrixPartners.SAME_COATING
ANY = ms.MatrixPartners.ANY_CELL


def adsorption(binding: float = 0, release: float = 0) -> ms.Adsorption:
    return ms.Adsorption(binding_rate=binding, release_rate=release, saturation_density=0.5)


def polymer(
    binding: float = 0, release: float = 0, decay: float = 0, *, extends_reach: bool = True
) -> ms.Signal:
    return ms.Signal("EPS").with_coating(
        density=2,
        half_density=0.05,
        decay_rate=decay,
        adsorption=adsorption(binding, release),
        extends_reach=extends_reach,
    )


def links(rate: float = 1e6, sites: int = 4) -> ms.Adhesion:
    return ms.Adhesion(binding_rate=rate, strength=1, stiffness=8, sites=sites)


def box(eps: ms.Signal, initial: float = 0) -> ms.Environment:
    return (
        ms.Layout(boxes=[((0, 0, 0), (10, 10, 2))], size=(10, 10))
        .carrying(eps, ms.Medium(diffusion=0.1, initial=initial))
        .resolved_at((1, 1, 1))
    )


def pair(eps: ms.Signal, right: float = 0, initial: float = 0) -> ms.Model:
    builder = ms.Model.builder("pair").on(CPU).inside(box(eps, initial))
    for name, x, rate in (("left", 3, 1.0), ("right", 6, right)):
        strain = ms.Strain(name)
        if rate:
            strain.secretes(eps, rate)
        builder.inoculate(strain, [ms.Founder(position=(x, 5, 0.5), length=2)])
    return builder.build()


def total(model: ms.Model, eps: ms.Signal) -> float:
    state = model.matrix_state(eps)
    return (
        sum(state["bound_amount"])
        + sum(state["wall_amount"])
        + state["mobile_amount"]
        + sum(p["amount"] for p in state["aggregates"])
    )


def test_coating_reach_defaults_on_and_preserves_explicit_false() -> None:
    default = ms.Signal("EPS").with_coating(
        density=2, half_density=0.05, decay_rate=0, adsorption=adsorption()
    )
    assert pair(default).definition == pair(polymer(extends_reach=True)).definition
    for enabled in (True, False):
        document = pair(polymer(extends_reach=enabled)).definition
        coating = cast(Any, document)["spec"]["environment"]["media"][0]["coating"]
        assert coating["extendsReach"] is enabled
        assert ms.normalize_document(ms.compact_document(document)) == document
        assert ms.Model.from_definition(document, CPU).definition == document


def test_coating_first_and_geometry() -> None:
    eps = polymer()
    model = pair(eps)
    model.step(0.1)
    state = model.matrix_state(eps)
    np.testing.assert_allclose(state["bound_amount"], [0.1, 0], rtol=1e-6)
    assert state["mobile_amount"] == 0
    density = 0.1 / (3 * math.pi)
    np.testing.assert_allclose(state["surface_density"], [density, 0], rtol=1e-6)
    np.testing.assert_allclose(state["activity"], [density / (0.05 + density), 0], rtol=1e-6)
    r = 0.5 + state["thickness"][0]
    assert math.isclose(
        2 * math.pi * (2 * (r**2 - 0.25) + 4 / 3 * (r**3 - 0.125)), 0.1, rel_tol=1e-6
    )
    model.run(steps=10, dt=1)
    assert model.matrix_state(eps)["surface_density"][0] > 0.5
    assert math.isclose(total(model, eps), 10.1, rel_tol=1e-6)


def test_closed_box_conservation_and_wall_deposition() -> None:
    eps = polymer(0.4, 1).with_wall_adhesion(links(), adsorption=adsorption(1, 0.2))
    model = pair(eps)
    model.step(0.01)
    assert sum(model.matrix_state(eps)["wall_amount"]) == 0
    model.run(steps=99, dt=0.01)
    state = model.matrix_state(eps)
    assert 0 < state["mobile_amount"] < 1
    assert sum(state["wall_amount"]) > 0
    assert state["bound_amount"][1] > 0
    assert math.isclose(total(model, eps), 1, abs_tol=2e-5, rel_tol=1e-6)
    assert np.min(model.field(eps)) >= 0


def test_shared_decay_and_competing_sinks() -> None:
    eps = polymer(1e6, 0, 0.2).with_wall_adhesion(links(), adsorption=adsorption(1e6))
    model = (
        ms.Model.builder("competition")
        .on(CPU)
        .inside(box(eps, 0.001))
        .inoculate(ms.Strain("receiver"), [ms.Founder(position=(5, 5, 0.5))])
        .build()
    )
    before = total(model, eps)
    model.step(0.1)
    assert math.isclose(total(model, eps), before * math.exp(-0.02), rel_tol=1e-5)
    assert model.matrix_state(eps)["bound_amount"][0] > 0
    assert min(model.matrix_state(eps)["wall_amount"]) >= 0
    assert np.min(model.field(eps)) >= 0


@pytest.mark.parametrize(("mode", "right", "expected"), [(SAME, 0, 0), (SAME, 1, 4), (ANY, 0, 4)])
def test_partner_mode(mode: ms.MatrixPartners, right: float, expected: int) -> None:
    eps = polymer().with_cell_adhesion(links(), partners=mode)
    model = pair(eps, right)
    model.step(0.1)
    assert not model.cell_bonds()
    model.step(0.1)
    assert sum(b.count for b in model.cell_bonds()) == expected


@pytest.mark.parametrize("mode", [SAME, ANY])
def test_capture_probability(mode: ms.MatrixPartners) -> None:
    eps = polymer().with_cell_adhesion(links(2, 20000), partners=mode)
    model = pair(eps, 0.3)
    model.step(0.2)
    a, b = model.matrix_state(eps)["activity"]
    rate = 2 * (min(a, b) if mode == SAME else max(a, b))
    model.step(0.2)
    assert math.isclose(
        model.cell_bonds()[0].count / 20000, -math.expm1(-rate * 0.2), abs_tol=0.01, rel_tol=1e-6
    )


@pytest.mark.parametrize(("mode", "captures"), [(SAME, False), (ANY, True)])
def test_deposit_binds_only_inclusive_bare_cell(mode: ms.MatrixPartners, captures: bool) -> None:
    eps = (
        polymer()
        .with_wall_adhesion(links(), adsorption=adsorption(1))
        .with_cell_adhesion(links(), partners=mode)
    )
    model = pair(eps, initial=0.2)
    model.run(steps=3, dt=0.05)
    assert model.matrix_state(eps)["bound_amount"][1] == 0
    assert any(link.cell == model.cells()[1].id for link in model.links()) is captures


def test_basal_wall_and_eps_links_resume(tmp_path: Path) -> None:
    eps = (
        polymer(0.1, 0.2)
        .with_wall_adhesion(links(), adsorption=adsorption(1))
        .with_cell_adhesion(links(), partners=SAME)
    )
    device = box(eps).with_surface(ms.Surface(adhesion=links()))
    model = (
        ms.Model.builder("basal")
        .on(CPU)
        .inside(device)
        .inoculate(
            ms.Strain("producer").secretes(eps, 1),
            [ms.Founder(position=(x, 5, 0.5), length=2) for x in (3, 6)],
        )
        .build()
    )
    model.run(steps=5, dt=0.02)
    assert {link.material for link in model.links()} == {0, 1}
    assert model.cell_bonds()
    path = tmp_path / "held.json"
    model.save(path)
    with pytest.raises(ValueError, match="EPS"):
        ms.Model.load(path)
    replay = ms.Model.load(path, CPU)
    for m in (model, replay):
        m.run(steps=3, dt=0.02)
    assert model.matrix_state(eps) == replay.matrix_state(eps)
    assert [link.count for link in model.links()] == [link.count for link in replay.links()]
    assert model.cell_bonds()[0].count == replay.cell_bonds()[0].count


def uniform_flow(
    eps: ms.Signal, level: float, fixed_speed: bool = True
) -> tuple[float, float, float]:
    port = ms.Port(speed=1) if fixed_speed else ms.Port(pressure=0.0001)
    device = (
        ms.Layout(
            boxes=[((0, 0, 0), (10, 20, 2))],
            size=(10, 20),
            ports=[port, ms.Port(side=ms.GridFace.Y_UPPER)],
        )
        .carrying(eps, ms.Medium(diffusion=0.1, initial=level, inlet=level, outlet=level))
        .resolved_at((1, 1, 1))
    )
    model = (
        ms.Model.builder("flow")
        .on(CPU)
        .time_unit("s")
        .inside(device)
        .inoculate(ms.Strain("fixed"), [ms.Founder(position=(5, 10, 1), fixed=True)])
        .build()
    )
    model.step(0.01)
    inlet = model.last_step.ports[0]
    return inlet.pressure, inlet.flux, model.last_step.fluid_force.y


def test_uniform_viscosity_changes_flow_and_drag() -> None:
    def run(slope: float, fixed_speed: bool) -> tuple[float, float, float]:
        eps = polymer().with_viscosity(lambda c: 1 + slope * c)
        return uniform_flow(eps, 602.214076, fixed_speed)

    pressure, _, force = run(0, True)
    thicker, _, drag = run(1, True)
    assert pressure != 0 and force != 0
    assert math.isclose(thicker / pressure, 2, rel_tol=0.002)
    assert math.isclose(drag / force, 2, rel_tol=0.002)
    assert math.isclose(run(1, False)[1] / run(0, False)[1], 0.5, rel_tol=0.002)


def test_viscosity_converts_molecules_to_micromolar_once_and_preserves_transport() -> None:
    calls = 0

    def law(c: ms.Expr) -> ms.Expr:
        nonlocal calls
        calls += 1
        return 1 + 4 * c * c

    eps = polymer().with_viscosity(law)
    # 301.107038 chains per µm³ = 0.5 µM. Both flow and drag should double.
    level = 301.107038
    normal = uniform_flow(polymer(), level)
    thick = uniform_flow(eps, level)
    assert math.isclose(thick[0] / normal[0], 2, rel_tol=0.002)
    assert math.isclose(thick[2] / normal[2], 2, rel_tol=0.002)
    flux = uniform_flow(eps, level, False)[1]
    assert math.isclose(flux / uniform_flow(polymer(), level, False)[1], 0.5, rel_tol=0.002)
    amount = pair(eps, initial=level).matrix_state(eps)["mobile_amount"]
    assert math.isclose(amount, 200 * level, rel_tol=1e-6)
    assert calls == 1


@pytest.mark.parametrize(
    ("law", "um", "ratio"),
    [
        (ms.viscosity.xanthan_jaafar_dilute, 0, 1),
        (ms.viscosity.xanthan_jaafar_dilute, 0.5, 20.67529),
        (ms.viscosity.xanthan_jaafar_dilute, 1, 273.8485),
        (ms.viscosity.xanthan_mrokowska, 0.5, 375.57446),
        # Interior reference points from SciPy PchipInterpolator on log ratios.
        (ms.viscosity.xanthan_jaafar, 0.05, 1.15580114),
        (ms.viscosity.xanthan_jaafar, 0.35, 8.70908033),
        (ms.viscosity.xanthan_jaafar, 6, 1207383.18),
        (ms.viscosity.xanthan_jaafar, 0.5, 19.7),
        (ms.viscosity.xanthan_jaafar, 1, 225),
        (ms.viscosity.xanthan_jaafar, 7.5, 1550000),
        (ms.viscosity.interpolate(math.exp, [0, 0.5, 1]), 0.25, math.exp(0.25)),
    ],
)
def test_molar_viscosity_presets(
    law: Callable[[ms.Expr], ms.Expr], um: float, ratio: float
) -> None:
    pressure = uniform_flow(polymer(), 0)[0]
    eps = polymer().with_viscosity(law)
    actual = uniform_flow(eps, um * ms.viscosity.MOLECULES_PER_UM3_PER_MICROMOLAR)[0]
    assert math.isclose(actual / pressure, ratio, rel_tol=0.002)


def test_viscosity_document_and_checkpoint(tmp_path: Path) -> None:
    eps = polymer().with_viscosity(ms.viscosity.xanthan_jaafar)
    model = pair(eps, initial=10)
    document = model.definition
    coating = cast(Any, document)["spec"]["environment"]["media"][0]["coating"]
    assert "relativeViscosity" in coating and "viscosityCoefficient" not in coating
    assert ms.Model.from_definition(document, CPU).definition == document
    model.step(0.01)
    path = tmp_path / "viscous.json"
    model.save(path)
    restored = ms.Model.load(path, CPU)
    assert restored.definition == document
    for m in (model, restored):
        m.step(0.01)
    assert model.matrix_state(eps) == restored.matrix_state(eps)
    coating["viscosityCoefficient"] = 1
    with pytest.raises(ValueError, match="viscosityCoefficient"):
        ms.Model.from_definition(document, CPU)


def test_viscosity_law_rejects_invalid_inputs_and_outputs() -> None:
    with pytest.raises(ValueError, match="zero concentration"):
        pair(polymer().with_viscosity(lambda c: 2 + c))
    with pytest.raises(ValueError, match="mobile concentration"):
        pair(polymer().with_viscosity(lambda c: 1 + c * ms.cell.volume))
    with pytest.raises(ValueError, match="other"):
        pair(polymer().with_viscosity(lambda c: 1 + c * ms.Signal("other")))
    with pytest.raises(ValueError, match="at least one"):
        uniform_flow(polymer().with_viscosity(lambda c: 1 - c), 10)
    with pytest.raises(ValueError, match="finite"):
        uniform_flow(polymer().with_viscosity(lambda c: ms.exp(c)), 60222)
    with pytest.raises(ValueError, match="range"):
        uniform_flow(polymer().with_viscosity(ms.viscosity.xanthan_jaafar_dilute), 610)
    with pytest.raises(ValueError, match="increasing"):
        ms.viscosity.interpolate(math.exp, [0, 1, 1])
    with pytest.raises(ValueError, match="relative viscosity"):
        ms.viscosity.interpolate(lambda c: 1 - c, [0, 1])


def test_viscosity_rejects_nan_hidden_by_a_comparison_at_zero() -> None:
    eps = polymer().with_viscosity(lambda c: 1 + (ms.log(c - 1) > 0))
    with pytest.raises(ValueError, match=r"EPS viscosity.*logarithm.*non-finite.*at 0 µM"):
        pair(eps)


def test_viscosity_rejects_overflow_in_unselected_flow_branch() -> None:
    eps = polymer().with_viscosity(lambda c: ms.select(c > 0, 1 + c, ms.exp(100 * c)))
    with pytest.raises(ValueError, match=r"EPS viscosity.*exponential.*non-finite.*at 1 µM"):
        uniform_flow(eps, ms.viscosity.MOLECULES_PER_UM3_PER_MICROMOLAR)


def test_viscosity_rejects_hidden_division_by_zero_and_rolls_back_drag(tmp_path: Path) -> None:
    eps = polymer().with_viscosity(lambda c: ms.select(c > 0, 1 + c, 1 / (1 - c)))
    model = pair(eps, initial=ms.viscosity.MOLECULES_PER_UM3_PER_MICROMOLAR)
    before, after = tmp_path / "before.json", tmp_path / "after.json"
    model.save(before)
    with pytest.raises(ValueError, match=r"EPS viscosity.*divide.*non-finite.*at 1 µM"):
        model.step(0.01)
    model.save(after)
    assert before.read_bytes() == after.read_bytes()


def test_linear_viscosity_rejects_overflow_before_the_flow_solver() -> None:
    with pytest.raises(ValueError, match=r"EPS viscosity.*finite"):
        uniform_flow(polymer().with_viscosity(lambda c: 1 + 2e38 * c), 1204.428152)


@pytest.mark.parametrize(
    "case",
    json.loads((Path(__file__).parents[2] / "tests/fixtures/eps-materials.json").read_text()),
)
def test_material_identity(case: dict[str, Any]) -> None:
    def signal(kind: str) -> ms.Signal:
        if kind == "plain":
            return ms.Signal("EPS")
        if kind == "shortReach":
            return polymer(extends_reach=False)
        if kind == "expression":
            return polymer().with_viscosity(lambda c: 1 + c)
        if kind == "differentExpression":
            return polymer().with_viscosity(lambda c: 1 + 2 * c)
        return polymer(release=1 if kind == "other" else 0)

    def build() -> ms.Model:
        device = box(signal(case["media"][0]))
        for kind in case["media"][1:]:
            device.carrying(signal(kind), ms.Medium(diffusion=2))
        source = ms.Strain("source")
        for rate, kind in enumerate(case["exchange"], 1):
            source.secretes(signal(kind), rate)
        return ms.Model.builder("identity").on(CPU).inoculate(source, []).inside(device).build()

    if not case["accepted"]:
        with pytest.raises(ValueError, match="conflicting coating definitions for 'EPS'"):
            build()
        return
    model = build()
    spec = cast(Any, model.definition)["spec"]
    (medium,) = spec["environment"]["media"]
    assert ("coating" in medium) == (case["media"] != ["plain"])
    assert math.isclose(medium["diffusion"], 2 if len(case["media"]) > 1 else 0.1, rel_tol=1e-6)
    assert spec["strains"][0]["exchange"] == [{"name": "EPS", "value": len(case["exchange"])}]
    assert ms.Model.from_definition(model.definition, CPU).definition == model.definition


def test_degradation_requires_the_same_material() -> None:
    strain = ms.Strain("sink").degrades(polymer(1), 0.1)
    with pytest.raises(ValueError, match="conflicting coating definitions for 'EPS'"):
        ms.Model.builder("sink").on(CPU).inside(box(polymer())).inoculate(strain, []).build()


def test_local_opt_in_and_roundtrip() -> None:
    eps = polymer(0.2, 0.1)
    model = pair(eps)
    assert ms.validate_document(model.definition)
    for backend in (ms.cpu(), ms.cpu(experimental_cell_adhesion=True)):
        with pytest.raises(ValueError, match="EPS"):
            ms.Model.from_definition(model.definition, backend)
    assert ms.Model.from_definition(model.definition, CPU).definition == model.definition
    with pytest.raises(ValueError, match="conflicting"):
        box(eps).carrying(polymer(), ms.Medium(diffusion=1))
    with pytest.raises(ValueError, match="adsorption"):
        pair(polymer(-1))


def test_example() -> None:
    path = Path(__file__).resolve().parents[2] / "examples" / "eps_same_coating.py"
    context = ms.ModelContext(ms.BackendKind.CPU, 0, 42, experimental_eps=True)
    model = ms.build_model(path, context)[0]
    model.run(steps=200, dt=0.02)
    state = model.matrix_state(ms.Signal("EPS"))
    assert state["bound_amount"][-1] > 0
    assert sum(state["wall_amount"]) > 0
    assert model.cell_bonds() and model.links()


def test_trail_persists_after_departure() -> None:
    path = Path(__file__).resolve().parents[2] / "examples" / "eps_trail.py"
    model = ms.build_model(path, ms.ModelContext(ms.BackendKind.CPU, 0, 42, experimental_eps=True))[
        0
    ]
    model.run(steps=150, dt=0.05)
    assert model.cell_count == 0
    eps = ms.Signal("EPS")
    state = model.matrix_state(eps)
    shape = model.field(eps).shape
    floor = np.zeros(shape[:2])
    for key, density in zip(state["wall_faces"], state["wall_density"], strict=True):
        voxel, side = divmod(key, 6)
        if side == 4:
            x, y, _ = np.unravel_index(voxel, shape)
            floor[x, y] = density
    assert floor[5:14, 4:6].min() > 0
    assert floor[:, 4:6].sum() > floor[:, 1:3].sum()
    before = total(model, eps)
    model.run(steps=20, dt=0.05)
    assert math.isclose(total(model, eps), before * math.exp(-0.01), rel_tol=1e-4)


def test_division_and_removal() -> None:
    eps = polymer()
    timer = ms.Species("timer")
    source = (
        ms.Strain("source")
        .secretes(eps, 1)
        .expresses(timer, 1)
        .divides_when((timer > 0.05) & (ms.cell.length > 3), ms.Jitter.NONE)
        .splitting_at(0.4)
        .dies_when(timer > 0.15)
    )
    model = (
        ms.Model.builder("division")
        .on(CPU)
        .inside(box(eps))
        .inoculate(source, [ms.Founder(position=(5, 5, 1), length=4)])
        .build()
    )
    model.step(0.1)
    model.step(0)
    # The split fraction applies to the cylinder. Each daughter also has two caps.
    volumes = [cell.radius**2 * (cell.length + 2 * cell.radius) for cell in model.cells()]
    assert len(volumes) == 2
    np.testing.assert_allclose(
        model.matrix_state(eps)["bound_amount"],
        [0.1 * v / sum(volumes) for v in volumes],
        rtol=1e-5,
    )
    model.step(0.1)
    model.step(0)
    assert model.cell_count == 0
    assert total(model, eps) == 0


def test_rejected_step_restores_all_pools(tmp_path: Path) -> None:
    eps = (
        polymer(0.1, 1)
        .with_wall_adhesion(links(), adsorption=adsorption(1), deposition_rate=1)
        .with_aggregation(0.0001, 0.5, adsorption=adsorption(0.2, 0.8))
    )
    timer = ms.Species("timer")
    strain = (
        ms.Strain("source")
        .expresses(timer, 1)
        .starting_with(timer, 1)
        .secretes(eps, 1)
        .reports(ms.Species("reporter"), 3.2e38 * timer)
    )
    m = (
        ms.Model.builder("rollback")
        .on(CPU)
        .inside(box(eps, 0.01))
        .inoculate(strain, [ms.Founder(position=(4, 5, 0.5))])
        .build()
    )
    m.step(0.01)
    assert m.matrix_state(eps)["aggregates"]
    before, after = tmp_path / "before.json", tmp_path / "after.json"
    m.save(before)
    scene = ms.dumps_scene(m)
    with pytest.raises((RuntimeError, ValueError), match="not finite"):
        m.step(0.1)
    m.save(after)
    assert before.read_bytes() == after.read_bytes()
    assert ms.dumps_scene(m) == scene


def test_protein_and_matrix_are_independent() -> None:
    eps = polymer().with_cell_adhesion(links(), partners=SAME)
    protein = ms.Species("EPS").with_cell_adhesion(
        half_density=0.1, binding_rate=1e6, strength=1, sites=2
    )
    strain = ms.Strain("both").secretes(eps, 1).expresses(protein, 0).starting_with(protein, 1)
    model = (
        ms.Model.builder("two bonds")
        .on(ms.cpu(experimental_cell_adhesion=True, experimental_eps=True))
        .inside(box(eps))
        .inoculate(strain, [ms.Founder(position=(x, 5, 1), length=2) for x in (3, 6)])
        .build()
    )
    model.run(steps=3, dt=0.01)
    assert {bond.species: bond.count for bond in model.cell_bonds()} == {"EPS": 2, "EPS:EPS": 4}


def test_constant_source_with_release_and_loss() -> None:
    eps = polymer(release=0.3, decay=0.1)
    for steps in (1, 20):
        model = pair(eps)
        model.run(steps=steps, dt=1 / steps)
        state = model.matrix_state(eps)
        assert math.isclose(state["bound_amount"][0], -math.expm1(-0.4) / 0.4, rel_tol=1e-6)
        assert math.isclose(total(model, eps), -math.expm1(-0.1) / 0.1, rel_tol=1e-5)


def test_matching_requires_the_same_material() -> None:
    a = polymer().with_cell_adhesion(links(), partners=SAME)
    b = (
        ms.Signal("other")
        .with_coating(density=1, half_density=1, decay_rate=0, adsorption=adsorption())
        .with_cell_adhesion(links(), partners=SAME)
    )
    model = (
        ms.Model.builder("different")
        .on(CPU)
        .inside(box(a).carrying(b, ms.Medium(diffusion=0.1)))
        .inoculate(ms.Strain("a").secretes(a, 1), [ms.Founder(position=(3, 5, 1), length=2)])
        .inoculate(ms.Strain("b").secretes(b, 1), [ms.Founder(position=(6, 5, 1), length=2)])
        .build()
    )
    model.run(steps=3, dt=0.1)
    assert not model.cell_bonds()
    assert model.matrix_state(a)["activity"][1] == 0
    assert model.matrix_state(b)["activity"][0] == 0


def test_eps_bonds_rupture_under_flow() -> None:
    def pull(strength: float) -> ms.Model:
        eps = polymer().with_cell_adhesion(
            ms.Adhesion(binding_rate=1e8, sites=4, reach=0.1, strength=strength, stiffness=1),
            partners=SAME,
        )
        device = (
            ms.Layout(
                boxes=[((0, 0, 0), (12, 40, 4))],
                size=(12, 40),
                ports=[ms.Port(speed=10), ms.Port(side=ms.GridFace.Y_UPPER)],
            )
            .carrying(eps, ms.Medium(diffusion=0.1))
            .resolved_at((1, 1, 1))
        )
        model = (
            ms.Model.builder("rupture")
            .on(CPU)
            .time_unit("s")
            .inside(device)
            .inoculate(
                ms.Strain("producer").secretes(eps, 1),
                [
                    ms.Founder(position=(6, y, 2), length=2, fixed=fixed)
                    for y, fixed in [(10, True), (11, False)]
                ],
            )
            .build()
        )
        model.run(steps=2, dt=0.001)
        assert model.cell_bonds()[0].count == 4
        model.run(steps=30, dt=0.01)
        return model

    held = pull(1)
    assert held.cell_bonds()[0].tension > 0
    released = pull(0.001)
    assert not released.cell_bonds()
    assert released.positions()[1, 1] > held.positions()[1, 1] + 1


@pytest.mark.parametrize("nonlinear", [False, True])
def test_lateral_viscosity_gradient_redirects_flow(nonlinear: bool) -> None:
    from engine import simulation_of

    eps = (
        polymer().with_viscosity(lambda c: 1 + c**2)
        if nonlinear
        else polymer().with_viscosity(1 + ms.Signal("EPS"))
    )
    device = (
        ms.Layout(
            boxes=[((0, 0, 0), (10, 20, 2))],
            size=(10, 20),
            ports=[ms.Port(pressure=0.0001), ms.Port(side=ms.GridFace.Y_UPPER)],
        )
        .carrying(eps, ms.Medium(diffusion=0.001))
        .resolved_at((1, 1, 1))
    )
    model = (
        ms.Model.builder("parallel")
        .on(CPU)
        .time_unit("s")
        .inside(device)
        .inoculate(ms.Strain("fixed"), [ms.Founder(position=(5, 10, 1), fixed=True)])
        .build()
    )
    sim = simulation_of(model)
    field = model.field(eps).copy()
    field[1:6, :, 1:3] = 602.214076
    sim.set_signal_levels(field.ravel().tolist())
    model.step(0.0001)
    saved = sim._checkpoint().signal_grid  # pyright: ignore[reportPrivateUsage]
    assert saved is not None
    flow = saved.spec.velocity_field
    assert flow is not None
    vy = np.array(flow.y_faces).reshape((12, 23, 4))
    assert vy[8, 10, 1] > 0
    assert math.isclose(vy[3, 10, 1] / vy[8, 10, 1], 0.5, rel_tol=0.01)


def test_trail_refines_with_the_signal_grid() -> None:
    path = Path(__file__).resolve().parents[2] / "examples" / "eps_trail.py"
    context = ms.ModelContext(ms.BackendKind.CPU, 0, 42, experimental_eps=True)
    document = ms.build_model(path, context)[0].run_definition
    run = cast(dict[str, Any], document["spec"])
    spec = run["model"]["spec"]
    deposits: list[float] = []
    for spacing in (1, 0.5, 0.25):
        spec["numerics"]["lattice"]["spacing"] = [spacing] * 3
        model = ms.Model.from_definition(document, CPU)
        model.run(steps=300, dt=0.025)
        deposits.append(sum(model.matrix_state(ms.Signal("EPS"))["wall_amount"]))
    coarse, middle, fine = deposits
    assert abs(fine - middle) < 0.5 * abs(middle - coarse)
    assert math.isclose(fine, middle, rel_tol=0.06)


@pytest.mark.parametrize(
    ("enabled", "gap", "binds"), [(False, 0.08, False), (True, 0.08, True), (True, 0.2, False)]
)
def test_shell_extends_only_eps_reach(enabled: bool, gap: float, binds: bool) -> None:
    eps = (
        polymer(extends_reach=enabled)
        .with_wall_adhesion(links(), adsorption=adsorption())
        .with_cell_adhesion(links(), partners=SAME)
    )
    model = (
        ms.Model.builder("unequal radii")
        .on(CPU)
        .inside(box(eps))
        .inoculate(
            ms.Strain("source").secretes(eps, 1),
            [
                ms.Founder(position=(3, 5, 0.5 + gap), radius=0.5, length=2),
                ms.Founder(position=(5.9 + gap, 5, 0.4 + gap), radius=0.4, length=2),
            ],
        )
        .build()
    )
    assert model.matrix_state(eps)["thickness"] == [0, 0]
    model.step(1)
    assert not model.links() and not model.cell_bonds()
    thick, thicker = model.matrix_state(eps)["thickness"]
    assert 0 < thick < thicker
    model.step(0.1)
    assert bool(model.links()) is binds
    assert bool(model.cell_bonds()) is binds
    np.testing.assert_allclose([cell.radius for cell in model.cells()], [0.5, 0.4])


@pytest.mark.parametrize(("speed", "z"), [(0, 0.5), (4, 0.5), (4, 1)])
def test_direct_footprint_without_release_or_bonds(speed: float, z: float) -> None:
    eps = polymer().with_wall_adhesion(links(0), adsorption=adsorption(), deposition_rate=1)
    model = (
        ms.Model.builder("sweep")
        .on(CPU)
        .inside(box(eps))
        .inoculate(
            ms.Strain("source").swims(speed).secretes(eps, 1),
            [ms.Founder(position=(3, 5, z), length=2)],
        )
        .build()
    )
    model.step(1)
    state = model.matrix_state(eps)
    assert not model.links() and state["mobile_amount"] == 0
    assert math.isclose(total(model, eps), 1, rel_tol=1e-12)
    touched = {
        key
        for key, value in zip(state["wall_faces"], state["wall_amount"], strict=True)
        if value > 0
    }
    if z == 1:
        assert not touched
    else:
        assert all(key % 6 == 4 for key in touched)
        # Both caps extend beyond the two-unit body. A single moving step
        # covers the full path, including the region behind the final cell.
        assert {np.unravel_index(key // 6, model.field(eps).shape)[0] for key in touched} == set(
            range(2, 6 + int(speed))  # Index zero is the solid halo.
        )


def test_shared_face_capacity_returns_excess_to_donors() -> None:
    wall = ms.Adsorption(binding_rate=0, release_rate=0, saturation_density=0.001)
    eps = polymer().with_wall_adhesion(links(0), adsorption=wall, deposition_rate=1e6)
    # Both cells feed the same coarse floor face.
    chamber = box(eps).resolved_at((10, 10, 1))
    model = (
        ms.Model.builder("capacity")
        .on(CPU)
        .inside(chamber)
        .inoculate(
            ms.Strain("source").secretes(eps, 1),
            [ms.Founder(position=(5, y, 0.5), length=2) for y in (3, 7)],
        )
        .build()
    )
    model.step(1)
    state = model.matrix_state(eps)
    assert math.isclose(sum(state["wall_amount"]), 0.1, rel_tol=1e-6)
    np.testing.assert_allclose(state["bound_amount"], [0.95, 0.95])
    model.step(1)
    assert math.isclose(sum(model.matrix_state(eps)["wall_amount"]), 0.1, rel_tol=1e-6)
    assert math.isclose(total(model, eps), 4, rel_tol=1e-12)


def test_shedding_threshold_and_time_refinement() -> None:
    eps = polymer().with_aggregation(shedding_thickness=0.01, shedding_fraction=0.5)
    # One unit per time, density two, radius 0.5 and cylindrical length two.
    crossing = 2 * math.pi * (2 * (0.51**2 - 0.5**2) + 4 / 3 * (0.51**3 - 0.5**3))
    for dt in (0.125, 0.0625, 0.03125, 0.015625, 0.0078125):
        model = pair(eps)
        steps = math.ceil(crossing / dt)
        model.run(steps=steps - 1, dt=dt)
        assert not model.matrix_state(eps)["aggregates"]
        model.step(dt)
        state = model.matrix_state(eps)
        (particle,) = state["aggregates"]
        assert particle["amount"] == state["bound_amount"][0] == steps * dt / 2
        assert math.isclose(8 * math.pi / 3 * particle["radius"] ** 3, particle["amount"])
        assert 0 < total(model, eps) - crossing <= dt


def test_blocked_shedding_does_not_debit_the_coat() -> None:
    eps = polymer().with_aggregation(0.01, 1)
    model = pair(eps)
    # A sphere of amount 40 at density 2 cannot fit in a chamber of height 2.
    model.step(40)
    model.step(0.5)
    state = model.matrix_state(eps)
    assert state["bound_amount"] == [40.5, 0]
    assert not state["aggregates"]


@pytest.mark.parametrize("decay", [0, 0.2])
def test_four_pool_balance_and_replay(tmp_path: Path, decay: float) -> None:
    eps = (
        polymer(0.2, 0.6, decay)
        .with_wall_adhesion(links(0), adsorption=adsorption(1, 0.1), deposition_rate=2)
        .with_aggregation(0.018, 0.5)
    )
    model = pair(eps)
    for step in range(1, 101):
        model.step(0.01)
        t = step / 100
        expected = -math.expm1(-decay * t) / decay if decay else t
        state = model.matrix_state(eps)
        assert math.isclose(total(model, eps), expected, abs_tol=2e-5)
        assert math.isclose(state["total_amount"], total(model, eps), abs_tol=1e-12)
        assert min(*state["wall_amount"], *state["bound_amount"], np.min(model.field(eps))) >= 0
    state = model.matrix_state(eps)
    assert (
        min(
            sum(state["bound_amount"]),
            sum(state["wall_amount"]),
            state["mobile_amount"],
            state["aggregate_amount"],
        )
        > 0
    )
    assert math.isclose(state["aggregate_amount"], sum(p["amount"] for p in state["aggregates"]))
    path = tmp_path / "four-pools.json"
    model.save(path)
    replay = ms.Model.load(path, CPU)
    assert replay.matrix_state(eps) == state
    for m in (model, replay):
        m.run(steps=50, dt=0.01)
    assert model.matrix_state(eps) == replay.matrix_state(eps)


@pytest.mark.parametrize(("h", "fraction"), [(0, 1), (-1, 1), (1, 0), (1, 1.1)])
def test_invalid_shedding(h: float, fraction: float) -> None:
    with pytest.raises((RuntimeError, ValueError), match="EPS shedding"):
        pair(polymer().with_aggregation(h, fraction))


def test_invalid_deposition() -> None:
    with pytest.raises((RuntimeError, ValueError), match="EPS deposition"):
        pair(polymer().with_wall_adhesion(links(), adsorption=adsorption(), deposition_rate=-1))


def test_eps_pulse_conserves_all_four_pools_after_production_stops() -> None:
    path = Path(__file__).resolve().parents[2] / "examples" / "eps_material_balance.py"
    context = ms.ModelContext(ms.BackendKind.CPU, 0, 42, experimental_eps=True)
    document = ms.build_model(path, context)[0].run_definition
    run = cast(dict[str, Any], document["spec"])
    spec = run["model"]["spec"]
    spec["numerics"]["signals"]["solver"].update(absoluteTolerance=1e-10, relativeTolerance=5e-7)
    # Fragment collisions change the path. Use elapsed time to deliver a
    # one-unit triangular pulse, integrated at the midpoint of each step.
    producer = spec["strains"][0]
    producer["expression"] = [{"name": "timer", "value": 1.0}]
    producer["exchange"][0]["value"] = ms.max(0, 1.99 - 2 * ms.Species("timer")).to_json()
    model = ms.Model.from_definition(document, CPU)
    eps = ms.Signal("EPS")
    model.run(steps=100, dt=0.01)
    initial = model.matrix_state(eps)
    assert math.isclose(total(model, eps), 1, abs_tol=3e-6)
    for _ in range(30):
        model.run(steps=10, dt=0.01)
        state = model.matrix_state(eps)
        # Independently integrate concentration over the 0.5 µm grid.
        mobile = float(np.sum(model.field(eps), dtype=np.float64)) * 0.5**3
        assert math.isclose(mobile, state["mobile_amount"], abs_tol=1e-12)
        assert math.isclose(total(model, eps), initial["total_amount"], abs_tol=3e-6)
    final = model.matrix_state(eps)
    assert 0 < sum(final["bound_amount"]) < sum(initial["bound_amount"])
    assert sum(final["wall_amount"]) > sum(initial["wall_amount"]) > 0
    assert final["mobile_amount"] > initial["mobile_amount"] > 0
    assert final["aggregate_amount"] == initial["aggregate_amount"] > 0


def fragment_pulse(eps: ms.Signal, chamber: ms.Environment, ys: tuple[float, ...]) -> ms.Model:
    # With dt=0.25 the first step gives each founder exactly 0.25 and
    # produces one fragment. No later step adds EPS.
    timer = ms.Species("timer")
    strain = ms.Strain("source").expresses(timer, 1).secretes(eps, ms.max(0, 1 - 4 * timer))
    model = (
        ms.Model.builder("pulse")
        .on(CPU)
        .time_unit("s")
        .seed(0)
        .inside(chamber)
        .inoculate(strain, [ms.Founder(position=(5, y, 0.5), length=2, fixed=True) for y in ys])
        .build()
    )
    model.step(0.25)
    assert len(model.matrix_state(eps)["aggregates"]) == len(ys)
    return model


def fragment_channel(eps: ms.Signal) -> ms.Environment:
    return (
        ms.Layout(
            boxes=[((0, 0, 0), (10, 30, 2))],
            size=(10, 30),
            ports=[ms.Port(speed=5), ms.Port(side=ms.GridFace.Y_UPPER)],
        )
        .carrying(eps, ms.Medium(diffusion=0.1))
        .resolved_at((1, 1, 1))
    )


@pytest.mark.parametrize("strength", [None, 1, 1e-5])
def test_fragment_drag_wall_capture_and_rupture(strength: float | None) -> None:
    eps = polymer().with_aggregation(0.01, 0.5)
    if strength is not None:
        eps = eps.with_wall_adhesion(
            ms.Adhesion(binding_rate=300, strength=strength, stiffness=1, sites=4, reach=0.35),
            adsorption=adsorption(),
        )
    model = fragment_pulse(eps, fragment_channel(eps), (8,))
    (start,) = model.matrix_state(eps)["aggregates"]
    model.step(0.01)
    (captured,) = model.matrix_state(eps)["aggregates"]
    assert (captured["wall_links"] > 0) == (strength is not None)
    model.step(0.001)
    (final,) = model.matrix_state(eps)["aggregates"]
    assert final["id"] == start["id"] and model.cell_count == 1
    assert final["amount"] == captured["amount"] == start["amount"] == 0.125
    assert total(model, eps) == 0.25
    assert math.isclose(captured["position"][1] - start["position"][1], 5 * 0.01, abs_tol=2e-5)
    if strength == 1:
        assert final["wall_links"] > 0 and final["wall_tension"] > 0
        assert final["position"][1] - captured["position"][1] < 0.004
    else:
        assert final["wall_links"] == 0
        assert math.isclose(final["position"][1] - captured["position"][1], 5 * 0.001, abs_tol=2e-5)


@pytest.mark.parametrize(
    ("mode", "fraction", "binds"), [(SAME, 0.5, True), (SAME, 1, False), (ANY, 1, True)]
)
def test_fragment_pair_affinity(mode: ms.MatrixPartners, fraction: float, binds: bool) -> None:
    eps = polymer().with_aggregation(0.01, fraction).with_cell_adhesion(links(), partners=mode)
    model = fragment_pulse(eps, box(eps), (5,))
    model.step(0.001)
    assert bool(model.cell_bonds()) is binds
    if binds:
        (bond,) = model.cell_bonds()
        (particle,) = model.matrix_state(eps)["aggregates"]
        assert bond.species == "EPS:EPS"
        assert bond.first_id == model.cells()[0].id and bond.second_id == particle["id"]
        assert bond.count == 4
    assert total(model, eps) == 0.25


def test_fragment_rejects_other_material_even_for_inclusive_rule() -> None:
    eps = polymer().with_aggregation(0.01, 0.5)
    other = (
        ms.Signal("other")
        .with_coating(density=2, half_density=0.05, decay_rate=0, adsorption=adsorption())
        .with_cell_adhesion(links(), partners=ANY)
        .with_wall_adhesion(
            ms.Adhesion(binding_rate=1e6, strength=1, reach=0.4), adsorption=adsorption()
        )
    )
    chamber = box(eps).carrying(other, ms.Medium(diffusion=0.1))
    model = (
        ms.Model.builder("two materials")
        .on(CPU)
        .inside(chamber)
        .inoculate(
            ms.Strain("producer").secretes(eps, 1).secretes(other, 1),
            [ms.Founder(position=(5, 5, 0.5), length=2)],
        )
        .build()
    )
    model.step(0.25)
    model.step(0.001)
    assert model.links() and not model.cell_bonds()
    (particle,) = model.matrix_state(eps)["aggregates"]
    assert not particle["wall_links"]
    assert math.isclose(total(model, eps), total(model, other))


def test_fragment_competition_and_growth_in_one_voxel() -> None:
    eps = polymer().with_aggregation(0.01, 0.5, adsorption=adsorption(1e7))
    chamber = box(eps, 0.0001).resolved_at((10, 10, 2))
    model = fragment_pulse(eps, chamber, (3, 7))
    before = model.matrix_state(eps)
    assert math.isclose(before["mobile_amount"], 0.02, rel_tol=1e-6)
    model.step(0.02)
    after = model.matrix_state(eps)
    assert after["mobile_amount"] == 0 and np.min(model.field(eps)) >= 0
    for old, new in zip(before["aggregates"], after["aggregates"], strict=True):
        assert math.isclose(new["amount"], 0.135, rel_tol=1e-6)
        assert new["radius"] > old["radius"]
        assert math.isclose(new["amount"], 8 * math.pi * new["radius"] ** 3 / 3)
    assert math.isclose(total(model, eps), before["total_amount"], abs_tol=1e-12)


def test_bound_fragment_dissolves_and_releases_links(tmp_path: Path) -> None:
    eps = (
        polymer()
        .with_aggregation(0.01, 0.5, adsorption=adsorption(0, 1000))
        .with_wall_adhesion(
            ms.Adhesion(binding_rate=1e6, strength=1, reach=0.35), adsorption=adsorption()
        )
        .with_cell_adhesion(links(), partners=SAME)
    )
    model = fragment_pulse(eps, box(eps), (5,))
    (old,) = model.matrix_state(eps)["aggregates"]
    model.step(0.001)
    (small,) = model.matrix_state(eps)["aggregates"]
    assert model.cell_bonds() and small["wall_links"] > 0
    assert math.isclose(small["amount"], old["amount"] * math.exp(-1), rel_tol=1e-6)
    assert small["radius"] < old["radius"]
    path = tmp_path / "bound.json"
    model.save(path)
    replay = ms.Model.load(path, CPU)
    assert replay.matrix_state(eps) == model.matrix_state(eps)
    assert replay.cell_bonds()[0].second_id == small["id"]
    for m in (model, replay):
        m.step(0.02)
        state = m.matrix_state(eps)
        assert not state["aggregates"] and not m.cell_bonds()
        assert state["aggregate_amount"] == 0 and sum(state["wall_amount"]) == 0
        assert math.isclose(state["mobile_amount"], 0.125, abs_tol=1e-6)
        assert math.isclose(total(m, eps), 0.25, abs_tol=1e-6)
    assert replay.matrix_state(eps) == model.matrix_state(eps)


def test_fragment_feedback_and_exchange_example(tmp_path: Path) -> None:
    path = Path(__file__).resolve().parents[2] / "examples" / "eps_fragments.py"
    model = ms.build_model(path, ms.ModelContext(ms.BackendKind.CPU, 0, 0, experimental_eps=True))[
        0
    ]
    eps = ms.Signal("EPS")
    model.run(steps=25, dt=0.01)
    state = model.matrix_state(eps)
    free, held = state["aggregates"]
    assert not free["wall_links"] and held["wall_links"] > 0
    assert min(state["mobile_amount"], sum(state["wall_amount"]), sum(state["bound_amount"])) > 0
    assert math.isclose(total(model, eps), 0.52, abs_tol=2e-5)
    saved = tmp_path / "flow.json"
    model.save(saved)
    replay = ms.Model.load(saved, CPU)
    for m in (model, replay):
        m.run(steps=25, dt=0.01)
        moved, attached = m.matrix_state(eps)["aggregates"]
        assert moved["position"][1] > free["position"][1] + 1
        assert abs(attached["position"][1] - held["position"][1]) < 0.01
        assert attached["amount"] < held["amount"] and moved["amount"] < free["amount"]
        assert m.cell_count == 2
        assert math.isclose(total(m, eps), 0.52, abs_tol=2e-5)
    assert replay.matrix_state(eps) == model.matrix_state(eps)


def test_invalid_fragment_adsorption() -> None:
    with pytest.raises(ValueError, match="adsorption needs"):
        pair(polymer().with_aggregation(0.01, 0.5, adsorption=adsorption(-1)))


def test_fragment_contacts_the_next_cell_in_flow() -> None:
    eps = polymer().with_aggregation(0.01, 0.5)
    model = fragment_pulse(eps, fragment_channel(eps), (8, 10))
    model.run(steps=5, dt=0.04)
    blocked, free = model.matrix_state(eps)["aggregates"]
    # The first sphere meets the cylindrical body of the second fixed cell.
    x, y, z = blocked["position"]
    assert 4 < x < 6 and y < 10
    assert math.isclose(math.hypot(y - 10, z - 0.5), 0.5 + blocked["radius"], abs_tol=1e-3)
    assert free["position"][1] > 11.7
    assert total(model, eps) == 0.5


def test_dissolution_returns_subgrid_remainder() -> None:
    eps = polymer().with_aggregation(0.01, 0.5, adsorption=adsorption(0, 750))
    model = fragment_pulse(eps, box(eps).resolved_at((10, 10, 2)), (5,))
    model.step(0.02)
    state = model.matrix_state(eps)
    assert not state["aggregates"]
    # Dropping the residue would lose 0.125 exp(-15), about 3.8e-8.
    assert math.isclose(state["mobile_amount"], 0.125, abs_tol=1e-8)
    assert math.isclose(total(model, eps), 0.25, abs_tol=1e-8)


def test_eps_trap_live_scene_checkpoint_and_recording(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from microsimulator.replay import export_replay

    context = ms.ModelContext(ms.BackendKind.CPU, 0, 0, experimental_eps=True)
    example = Path(__file__).parents[2] / "examples/microfluidic_trap_eps_fragments.py"
    model = ms.build_model(example, context)[0]
    monkeypatch.setenv("MICROSIMULATOR_EXPERIMENTAL_EPS", "1")
    session = ms.Session(model.run_definition)
    session.step(25)
    live = json.loads(session.frame(velocity=True)[0])["scene"]["matrix"]
    model.run(steps=25, dt=0.01)
    state = model.matrix_state(ms.Signal("EPS"))
    layers = json.loads(ms.dumps_scene(model))["frame"]["matrix"]
    assert live == layers
    (layer,) = layers
    assert layer["signal"] == 1
    assert layer["mobile_amount"] == state["mobile_amount"] > 0
    for c in layer["coatings"]:
        assert c["amount"] == state["bound_amount"][c["slot"]]
        assert c["thickness"] == state["thickness"][c["slot"]]
    assert {p["face"]: p["amount"] for p in layer["film"]} == {
        face: amount
        for face, amount in zip(state["wall_faces"], state["wall_amount"], strict=True)
        if amount
    }
    assert {f["wall_links"] > 0 for f in layer["fragments"]} == {True, False}
    for f, p in zip(layer["fragments"], state["aggregates"], strict=True):
        assert f["id"] == str(p["id"])
        for key in ("radius", "amount", "wall_links", "wall_tension"):
            assert f[key] == p[key]
    amounts = [sum(p["amount"] for p in layer[key]) for key in ("coatings", "film", "fragments")]
    assert min(amounts) > 0
    assert math.isclose(layer["mobile_amount"] + sum(amounts), state["total_amount"], rel_tol=1e-12)
    saved = tmp_path / "trap.json"
    model.save(saved)
    assert json.loads(ms.Session.load(saved).frame()[0])["scene"]["matrix"] == live
    monkeypatch.delenv("MICROSIMULATOR_EXPERIMENTAL_EPS")
    bundle = export_replay([saved], tmp_path / "recording").output
    entry = json.loads((bundle / "manifest.json").read_text())["recording"]["frames"][0]
    assert json.loads((bundle / entry["file"]).read_text())["frame"]["matrix"] == live
    session.reset()
    (empty,) = json.loads(session.frame()[0])["scene"]["matrix"]
    assert empty == dict(signal=1, mobile_amount=0, coatings=[], film=[], fragments=[])


def test_ordinary_scene_omits_matrix() -> None:
    model = ms.Model.builder("plain").inoculate(ms.Strain("a"), [ms.Founder()]).build()
    assert "matrix" not in json.loads(ms.dumps_scene(model))["frame"]
    assert (
        "matrix" not in json.loads(ms.Session(model.definition, time_step=0.01).frame()[0])["scene"]
    )


@pytest.mark.parametrize("missing", ["lastFragment", "id"])
def test_fragment_checkpoint_requires_stable_ids(tmp_path: Path, missing: str) -> None:
    import hashlib

    import rfc8785

    eps = polymer().with_aggregation(0.01, 0.5)
    model = pair(eps)
    model.run(steps=2, dt=0.125)
    saved = tmp_path / "missing-id.json"
    model.save(saved)
    doc = json.loads(saved.read_text())
    state = doc["model"]["matrix"]["EPS"]
    if missing == "id":
        del state["aggregates"][0]["id"]
    else:
        del state["lastFragment"]
    doc["integrity"]["model"] = hashlib.sha256(rfc8785.dumps(doc["model"])).hexdigest()
    saved.write_text(json.dumps(doc))
    with pytest.raises((ValueError, ms.CheckpointError), match=r"EPS state|id"):
        ms.Model.load(saved, CPU)
