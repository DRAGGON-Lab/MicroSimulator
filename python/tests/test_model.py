"""The model API as Python sees it: the bindings add names, not behaviour."""

from __future__ import annotations

import math
import threading
from pathlib import Path
from typing import Any, cast

import microsimulator as ms
import numpy as np
import pytest


def _trap(seed: int = 42) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    ecoli = (
        ms.Strain("E. coli")
        .grows(ms.monod(nutrient, rate=1.0, half=5.0))
        .consumes(nutrient, ms.growth_yield(0.5))
        .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
    )
    chip = (
        ms.TrapChannel(trap=(40, 20, 1.5), channel_width=20)
        .flowing(20.0)
        .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10))
        .washing_out_beyond(50.0)
    )
    return (
        ms.Model.builder("trap")
        .seed(seed)
        .inside(chip)
        .inoculate(ecoli, [ms.Founder(position=(35, 0, 0), length=3.5)])
        .mechanics(ms.Mechanics(load=ms.linear_load(200.0)))
        .resolving_flow_every(5, ms.FlowFeedback(max_volume_fraction=0.5))
        .build()
    )


def test_expressions_compose_and_print() -> None:
    nutrient = ms.Signal("nutrient")
    gfp = ms.Species("gfp")
    target = ms.Property("target")

    assert repr(nutrient / (5 + nutrient)) == "(nutrient / (5 + nutrient))"
    assert repr(2 * gfp - 1) == "((2 * gfp) - 1)"
    assert repr(ms.cell.length > target) == "(cell.length > target)"
    assert repr(ms.max(nutrient, 0.0) ** 3) == "pow(max(nutrient, 0), 3)"
    assert repr(-gfp) == "-gfp"
    assert repr(ms.select(gfp > 1, ms.exp(gfp), ms.log(gfp))) == (
        "select((gfp > 1), exp(gfp), log(gfp))"
    )
    assert repr(ms.monod(nutrient, rate=2.0, half=5.0)) == (
        "((2 * max(nutrient, 0)) / (5 + max(nutrient, 0)))"
    )

    combined = (gfp > 1) & (ms.cell.y < 2) | ~(target == 0)
    assert ms.Expr.from_json(combined.to_json()).to_json() == combined.to_json()
    with pytest.raises(TypeError, match="no truth value"):
        bool(gfp > 1)
    with pytest.raises(ms.ModelError):
        ms.Expr(float("inf"))


def test_trap_runs_and_exposes_its_state_as_arrays(tmp_path: Path) -> None:
    model = _trap()
    assert model.name == "trap"
    assert model.strain_names == ["E. coli"]
    assert model.signal_names == ["nutrient"]
    assert model.property_names == ["division length"]
    assert model.backend.kind == ms.BackendKind.CPU

    output = tmp_path / "trap.json"
    report = model.run(steps=150, dt=0.02, output=output, checkpoint_every=50)
    assert report.completed_steps == 150
    assert report.stop_reason == ms.StopReason.STEP_LIMIT
    assert report.cell_count == model.cell_count > 1
    assert [path.name for path in report.periodic_checkpoints] == [
        "trap.step-00000050.json",
        "trap.step-00000100.json",
        "trap.step-00000150.json",
    ]
    assert model.completed_steps == 150
    assert math.isclose(model.time, 3.0, abs_tol=1e-4)
    assert model.last_step.contacts is not None

    count = model.cell_count
    assert model.ids().dtype == np.uint64 and model.ids().shape == (count,)
    assert model.positions().shape == (count, 3)
    assert model.directions().shape == (count, 3)
    assert model.lengths().shape == model.radii().shape == (count,)
    assert np.all(model.directions()[:, 2] == 0.0)
    assert np.all((model.growth_rates() > 0.0) & (model.growth_rates() < 1.0))
    assert np.all(model.strains() == 0)
    targets = model.levels(ms.Property("division length"))
    assert np.all((targets >= 3.2) & (targets <= 3.8))
    field = model.field(ms.Signal("nutrient"))
    assert field.ndim == 3 and field.min() < 10.0
    assert model.count(ms.Strain("E. coli")) == count
    with pytest.raises(ms.ModelError, match="no species 'absent'"):
        model.levels(ms.Species("absent"))

    # An array is a copy: the model does not change under it.
    lengths = model.lengths()
    model.step(0.02)
    assert not np.array_equal(lengths[: model.cell_count], model.lengths()[: lengths.size])

    resumed = ms.Model.load(output)
    assert resumed.completed_steps == 150
    assert resumed.definition == _trap().definition
    resumed.step(0.02)
    assert np.array_equal(resumed.positions(), model.positions())
    with pytest.raises(RuntimeError, match="output already exists"):
        model.run(steps=1, dt=0.02, output=output)


def test_the_same_seed_repeats_and_another_differs() -> None:
    first, second, other = _trap(1), _trap(1), _trap(2)
    for model in (first, second, other):
        model.run(steps=80, dt=0.02)
    assert np.array_equal(first.positions(), second.positions())
    assert not np.array_equal(
        first.levels(ms.Property("division length")), other.levels(ms.Property("division length"))
    )


def test_strains_species_and_devices_take_keywords() -> None:
    ahl = ms.Signal("AHL")
    luxi = ms.Species("LuxI")
    copies = ms.Property("copies")
    donor = ms.Strain("donor").grows(1.0).divides_after_adding(ms.normal(1.9, 0.45).at_least(0.1))
    cell = (
        ms.Strain("cell")
        .with_radius(0.4)
        .grows(0.5)
        .expresses(luxi, 2.0 - luxi)
        .secretes(ahl, luxi * ms.cell.volume)
        .degrades(ahl, 0.5 * luxi)
        .divides_when(ms.cell.length > 3.0)
        .inheriting([luxi], ms.noisy(0.9, 1.1))
        .partitioning([copies])
        .starting_with(luxi, 1.0)
        .starting_with(copies, 4.0)
        .becomes(donor, ms.on_contact_with([donor], 0.5))
        .dies_when(ms.cell.x > 1.0e3)
    )
    bath = ms.Chamber(
        lattice=ms.Lattice(origin=(-8, -8, -2), shape=(9, 9, 3), spacing=(2, 2, 2))
    ).carrying(ahl, ms.Medium(diffusion=1.0, inlet=ms.pulse(0.0, 1.0, 0.5, 1.0)))
    model = (
        ms.Model.builder("keywords")
        .inside(bath)
        .inoculate(cell, [ms.Founder(position=(0, 0, 0), length=2.0, species={luxi: 3.0})])
        .inoculate(donor)
        .without_mechanics()
        .refreshing_degradation_every(2)
        .reserving(64)
        .build()
    )
    assert model.species_names == ["LuxI"]
    assert model.levels(luxi).tolist() == [3.0]
    assert model.levels(copies).tolist() == [4.0]
    assert model.radii().tolist() == [float(np.float32(0.4))]
    model.run(steps=40, dt=0.02)
    assert model.field(ahl).sum() > 0.0
    spec = cast(dict[str, list[dict[str, object]]], model.definition["spec"])
    assert [strain["name"] for strain in spec["strains"]] == ["cell", "donor"]


def test_a_step_reports_its_divisions_and_removals_together() -> None:
    def colony(dies_when: ms.Expr) -> ms.Model:
        cell = ms.Strain("cell").divides_when(ms.cell.length >= 3.0).dies_when(dies_when)
        founders = [ms.Founder(length=3.5), ms.Founder(position=(0, 9, 0), length=1.0)]
        return ms.Model.builder("step").inoculate(cell, founders).build()

    # One cell divides while another is removed, and neither disturbs the other.
    model = colony(ms.cell.y > 5.0)
    model.step(0.0)
    assert (model.last_step.divisions, model.last_step.removals) == (1, 1)
    assert model.ids().tolist() == [3, 4]
    assert model.lengths().tolist() == [1.25, 1.25]
    assert [model.simulation.lineage_parent(cell) for cell in (3, 4)] == [1, 1]
    assert model.completed_steps == 1 and model.time == 0.0

    # A cell that would both divide and die only dies.
    model = colony(ms.cell.length >= 3.0)
    model.step(0.0)
    assert (model.last_step.divisions, model.last_step.removals) == (0, 1)
    assert model.ids().tolist() == [2]


def _retry_model(backend: ms.BackendKind) -> ms.Model:
    x = ms.Species("x")
    strain = (
        ms.Strain("rod")
        .grows(ms.cell.length * 0.25)
        .divides_when(ms.cell.length >= 3)
        .dies_when(ms.cell.y > 5)
        .expresses(x, ms.log(x - 0.98))
        .starting_with(x, 1)
    )
    return (
        ms.Model.builder("retry")
        .on(ms.Backend(backend))
        .seed(17)
        .division_orientation(ms.surface_colony_turn())
        .inoculate(strain, [ms.Founder(length=4), ms.Founder(position=(0, 9, 0), length=2)])
        .build()
    )


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_failed_step_restores_parent_and_retry_matches_clean_step(
    backend: ms.BackendKind, tmp_path: Path
) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    model = _retry_model(backend)
    sim = model.simulation
    before = tmp_path / "before.json"
    after = tmp_path / "after.json"
    model.save(before)
    # Division and removal happen before dilution takes x outside the log domain.
    with pytest.raises((ValueError, RuntimeError), match="non-finite"):
        model.step(0.1)
    model.save(after)
    assert before.read_bytes() == after.read_bytes()
    assert [c.id for c in sim.cells()] == [1, 2]
    assert model.last_step.division_events == []
    assert model.last_step.divisions == model.last_step.removals == 0

    model.step(0.01)
    clean = _retry_model(backend)
    clean.step(0.01)
    clean.save(before)
    model.save(after)
    assert before.read_bytes() == after.read_bytes()
    assert model.last_step.divisions == model.last_step.removals == 1
    (event,) = model.last_step.division_events
    assert event.parent_id == 1 and event.daughter_ids == [3, 4]
    assert event.final_lengths == clean.last_step.division_events[0].final_lengths
    assert [c.id for c in sim.cells()] == [3, 4]


def test_division_lengths_are_drawn_within_their_bounds() -> None:
    target = ms.Property("division length")
    founders = [ms.Founder(position=(4.0 * index, 0, 0), length=1.9) for index in range(200)]

    def targets(strain: ms.Strain) -> np.ndarray[tuple[int], np.dtype[np.float32]]:
        model = ms.Model.builder("draws").seed(3).inoculate(strain, founders).build()
        assert np.all(model.lengths() <= model.levels(target))
        return model.levels(target)

    # A cell that divides after adding a length keeps the bound on what it adds.
    added = targets(
        ms.Strain("adder").divides_after_adding(ms.normal(0.2, 0.45).at_least(0.1).at_most(0.9))
    ) - np.float32(1.9)
    assert math.isclose(float(added.min()), 0.1, rel_tol=1e-5)
    assert math.isclose(float(added.max()), 0.9, rel_tol=1e-5)
    assert np.unique(added).size > 50

    # A founder longer than the length drawn for it starts at that length.
    sized = ms.Model.builder("sized").inoculate(
        ms.Strain("sizer").divides_at(ms.uniform(1.0, 1.5)), founders
    )
    model = sized.build()
    assert np.array_equal(model.lengths(), model.levels(target))
    assert float(model.lengths().min()) >= 1.0 and float(model.lengths().max()) <= 1.5
    model.step(0.0)
    assert model.last_step.divisions == 0


def test_errors_name_what_the_model_file_wrote() -> None:
    nutrient = ms.Signal("nutrient")
    with pytest.raises(ms.ModelError, match=r"strain 'E\. coli' grows: it reads signal 'nutrient'"):
        ms.Model.builder("broken").inoculate(ms.Strain("E. coli").grows(ms.monod(nutrient))).build()
    with pytest.raises(ms.ModelError, match="upper bound"):
        ms.uniform(2.0, 1.0)
    with pytest.raises(ms.ModelError, match="needs a name"):
        ms.Strain("")


def test_a_running_model_refuses_other_threads() -> None:
    model = _trap()
    model.run(steps=250, dt=0.02)
    errors: list[BaseException] = []

    def run() -> None:
        try:
            model.run(steps=40, dt=0.02)
        except BaseException as error:
            errors.append(error)

    worker = threading.Thread(target=run)
    worker.start()
    refused = False
    while worker.is_alive():
        try:
            _ = model.cell_count
        except RuntimeError as error:
            refused = refused or "in use by another thread" in str(error)
    worker.join()
    assert not errors
    assert refused


def test_a_model_document_says_what_the_builder_stated_and_builds_the_same_model(
    tmp_path: Path,
) -> None:
    cell = ms.Strain("cell").grows(0.4).divides_when(ms.cell.length >= 3.0)
    model = (
        ms.Model.builder("Quorum clock")
        .seed(11)
        .resource_name("quorum")
        .describing("a strain that grows and divides")
        .time_unit("min")
        .stepping_by(0.05)
        .about(
            {
                "license": "CC-BY-4.0",
                "authors": [
                    {"familyName": "Doe", "orcid": "https://orcid.org/0000-0002-1825-0097"}
                ],
                "citations": [],
            }
        )
        .reference("Strain", "cell", "bqbiol:hasTaxon", "https://identifiers.org/taxonomy:562")
        .inoculate(cell, [ms.Founder(length=2.0)])
        .build()
    )
    document = cast(dict[str, Any], model.definition)
    assert document["apiVersion"] == ms.API_VERSION == "microsimulator.org/v1alpha1"
    assert (document["kind"], document["metadata"]) == ("Model", {"name": "quorum"})
    spec = document["spec"]
    assert spec["title"] == "Quorum clock"
    assert spec["units"] == {"length": "um", "time": "min"}
    # An empty member of `about` is left out.
    assert sorted(spec["about"]) == ["authors", "license"]
    assert spec["references"][0]["subject"] == {"type": "Strain", "name": "cell"}
    assert spec["numerics"]["timeStep"] == float(np.float32(0.05))
    # The seed belongs to a run of the model, not to the model.
    run = cast(dict[str, Any], model.run_definition)
    assert "seed" not in spec and run["spec"]["seed"] == "11"

    # The documents are already normalized, survive a file, and validate.
    assert ms.normalize_document(document) == document
    path = tmp_path / "quorum.model.json"
    ms.write_document(path, document)
    saved = ms.read_document(path)
    assert saved == ms.compact_document(document)
    assert ms.normalize_document(saved) == document
    assert ms.validate_document(document) == []
    resolved = cast(dict[str, Any], ms.resolve_document(document))
    assert resolved["spec"]["model"]["spec"] == spec

    # A model built from its run document is the same model.
    again = ms.Model.from_definition(run)
    assert again.definition == model.definition
    model.run(steps=40, dt=0.05)
    again.run(steps=40, dt=0.05)
    assert again.cell_count == model.cell_count > 1
    assert again.lengths().tolist() == model.lengths().tolist()
    # A model document alone runs with seed zero.
    alone = cast(dict[str, Any], ms.Model.from_definition(document).run_definition)
    assert alone["spec"]["seed"] == "0"

    issues = ms.validate_document({**document, "spec": {**spec, "strains": [{"name": "cell"}] * 2}})
    assert [(issue.path, issue.message) for issue in issues] == [
        ("$.spec.strains[1].name", "strain 'cell' is inoculated twice")
    ]
    with pytest.raises(ValueError, match=r"\$\.spec\.units\.time: unknown time unit 'day'"):
        ms.normalize_document({**document, "spec": {**spec, "units": {"time": "day"}}})
    builder = ms.Model.builder("checks")
    for rejected in (
        lambda: builder.resource_name("Not A Name"),
        lambda: builder.time_unit("day"),
        lambda: builder.stepping_by(0.0),
        lambda: builder.about({"licence": "MIT"}),
        lambda: builder.reference("Strain", "cell", "is", "https://example.org/x"),
        lambda: builder.reference("Model", "", "bqmodel:is", "not a uri"),
    ):
        with pytest.raises(ms.ModelError):
            rejected()


def test_default_substrate_supports_the_actual_capsule_at_inoculation() -> None:
    rods = ms.Strain("rods").with_radius(0.75).divides_at(3.0)
    model = (
        ms.Model.builder("support")
        .inoculate(
            rods,
            [
                ms.Founder(position=(1, 2, -1), radius=0.25, fixed=True),
                ms.Founder(position=(6, 0, 0), direction=(3, 0, -4), length=5),
                ms.Founder(position=(12, 0, 8), direction=(0, 0, 1), length=2),
            ],
        )
        .build()
    )
    # The second founder is shortened to its division target before placement.
    np.testing.assert_allclose(model.positions(), [[1, 2, 0.25], [6, 0, 1.95], [12, 0, 8]])
    document = cast(dict[str, Any], model.definition)
    assert document["spec"]["environment"]["device"] == {"type": "Substrate"}
    for environment in ({}, {"fluid": {"viscosity": 0.01}}, {"device": {"type": "Substrate"}}):
        document["spec"]["environment"] = environment
        np.testing.assert_array_equal(
            ms.Model.from_definition(document).positions(), model.positions()
        )


@pytest.mark.parametrize("backend", list(ms.BackendKind))
def test_floor_contact_recovers_after_resume_and_leaves_room_above(
    backend: ms.BackendKind, tmp_path: Path
) -> None:
    if not ms.backend_available(backend):
        pytest.skip("backend unavailable")
    model = (
        ms.Model.builder("stack")
        .on(ms.Backend(backend))
        .inside(ms.Substrate())
        .inoculate(ms.Strain("rods").with_radius(0.5), [ms.Founder(), ms.Founder()])
        .build()
    )
    # Coincident rods separate vertically. The lower one must bear against the floor.
    model.run(steps=30, dt=0.02)
    np.testing.assert_allclose(sorted(model.positions()[:, 2]), [0.5, 1.5], atol=0.002)

    # Restore a small penetration as saved. Ordinary contact resolves it gradually.
    i = int(np.argmin(model.positions()[:, 2]))
    model.simulation.set_cell_geometry(
        int(model.ids()[i]), ms.Vec3(10, 0, 0.4), ms.Vec3(1, 0, 0), 3.5
    )
    path = tmp_path / "floor.json"
    model.save(path)
    resumed = ms.Model.load(path, ms.Backend(backend))
    assert math.isclose(resumed.positions()[i, 2], 0.4, abs_tol=1e-6)
    resumed.step(0.02)
    assert math.isclose(resumed.positions()[i, 2], 0.45, abs_tol=0.002)
    resumed.run(steps=2, dt=0.02)
    assert math.isclose(resumed.positions()[i, 2], 0.5, abs_tol=0.002)


def test_an_explicit_empty_chamber_preserves_free_three_dimensional_motion() -> None:
    model = (
        ms.Model.builder("free")
        .inside(ms.Chamber())
        .inoculate(ms.Strain("rods").with_radius(0.5), [ms.Founder(), ms.Founder()])
        .build()
    )
    free = ms.Model.from_definition(model.definition)
    np.testing.assert_array_equal(free.positions()[:, 2], [0, 0])
    free.run(steps=30, dt=0.02)
    np.testing.assert_allclose(sorted(free.positions()[:, 2]), [-0.5, 0.5], atol=0.002)


def test_planar_daughter_turn_is_seeded_and_rotates_with_the_parent() -> None:
    def daughters(
        direction: tuple[float, float, float], seed: int, device: ms.Chamber | ms.Substrate
    ) -> ms.Model:
        model = (
            ms.Model.builder("turn")
            .inside(device)
            .division_orientation(ms.surface_colony_turn())
            .seed(seed)
            .inoculate(
                ms.Strain("rod").divides_when(ms.cell.length >= 3.0),
                [ms.Founder(length=4.0, direction=direction)],
            )
            .build()
        )
        model.step(0.0)
        return model

    x = daughters((1, 0, 0), 13, ms.Substrate()).directions()
    y = daughters((0, 1, 0), 13, ms.Substrate()).directions()
    assert len(x) == 2
    assert 0 < abs(x[0, 1] - x[1, 1]) <= 0.002
    np.testing.assert_allclose(x[:, 2], 0)
    np.testing.assert_allclose(y[:, 0], -x[:, 1])
    np.testing.assert_allclose(y[:, 1], x[:, 0])
    np.testing.assert_array_equal(x, daughters((1, 0, 0), 13, ms.Substrate()).directions())
    assert not np.array_equal(x, daughters((1, 0, 0), 17, ms.Substrate()).directions())
    tilted = daughters((3, 0, 4), 13, ms.Substrate())
    np.testing.assert_allclose(tilted.directions()[:, 2], 0.8, atol=1e-6)
    free = daughters((1, 0, 0), 13, ms.Chamber())
    np.testing.assert_array_equal(free.directions(), x)


def test_exact_inheritance_remains_available_in_a_dividing_colony() -> None:
    def spread(jitter: ms.Jitter | None) -> float:
        strain = ms.Strain("rod").grows(1.0).divides_at(3.5, jitter)
        model = (
            ms.Model.builder("line")
            .division_orientation(ms.surface_colony_turn())
            .seed(3)
            .inoculate(strain, [ms.Founder()])
            .build()
        )
        restored = ms.Model.from_definition(model.definition)
        restored.run(steps=70, dt=0.05)
        return float(np.ptp(restored.positions()[:, 1]))

    assert spread(ms.Jitter.NONE) == 0
    assert spread(None) > 0.1
