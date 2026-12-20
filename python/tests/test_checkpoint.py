from __future__ import annotations

import hashlib
import json
import math
from collections.abc import Mapping
from pathlib import Path
from typing import Any, cast

import pytest
import rfc8785
from engine import (
    CellInit,
    GridShape,
    RateInstruction,
    RateOp,
    RatePlan,
    SignalGridAffineReaction,
    SignalGridSpec,
    Simulation,
    load_checkpoint,
    load_simulation,
    save_checkpoint,
    simulation_of,
)
from microsimulator import (
    CHECKPOINT_FORMAT,
    CHECKPOINT_VERSION,
    BackendKind,
    BoxConstraintInit,
    CheckpointError,
    ConstraintRegion,
    Founder,
    Model,
    PlaneConstraintInit,
    SphereConstraintInit,
    Strain,
    Vec3,
)


def _instruction(
    operation: RateOp,
    *,
    first: int = 0,
    second: int = 0,
    third: int = 0,
    value: float = 0.0,
) -> RateInstruction:
    instruction = RateInstruction()
    instruction.operation = operation
    instruction.first = first
    instruction.second = second
    instruction.third = third
    instruction.value = value
    return instruction


def _rate_plan() -> RatePlan:
    return RatePlan(
        2,
        0,
        [
            _instruction(RateOp.SPECIES, first=0),
            _instruction(RateOp.CONSTANT, value=0.125),
            _instruction(RateOp.ADD, first=0, second=1),
            _instruction(RateOp.SPECIES, first=1),
            _instruction(RateOp.NEGATE, first=3),
        ],
        [2, 4],
    )


def _make_simulation() -> tuple[Simulation, int, int]:
    simulation = Simulation(BackendKind.CPU, species_count=2)
    shape = GridShape()
    shape.x = 3
    shape.y = 1
    shape.z = 1
    grid = SignalGridSpec()
    grid.signal_count = 1
    grid.shape = shape
    grid.diffusion = [0.5]
    simulation.configure_signal_grid(grid, [0.0, 1.0, 0.0])
    simulation.set_rate_plan(_rate_plan())
    first = CellInit()
    first.position = Vec3(1.25, -2.5, 0.75)
    first.direction = Vec3(1.0, 2.0, 3.0)
    first.length = 4.5
    first.radius = 0.4
    first.growth_rate = 0.2
    first.cell_type = 7
    first.fixed = True
    first.species = [3.0, 1.5]
    first_id = simulation.add_cell(first)

    second = CellInit()
    second.position = Vec3(-0.5, 1.0, 2.0)
    second.length = 2.75
    second.radius = 0.3
    second.growth_rate = 0.05
    second.cell_type = -2
    second.species = [0.25, 4.0]
    simulation.add_cell(second)

    plane = PlaneConstraintInit()
    plane.point = Vec3(0.0, -3.0, 0.0)
    plane.inward_normal = Vec3(0.0, 2.0, 0.0)
    assert simulation.add_plane_constraint(plane) == 1

    sphere = SphereConstraintInit()
    sphere.center = Vec3(1.0, 2.0, 3.0)
    sphere.radius = 8.0
    sphere.allowed_region = ConstraintRegion.INSIDE
    assert simulation.add_sphere_constraint(sphere) == 2

    box = BoxConstraintInit()
    box.center = Vec3(50.0, 50.0, 50.0)
    box.half_extents = Vec3(4.0, 2.0, 1.0)
    box.allowed_region = ConstraintRegion.OUTSIDE
    assert simulation.add_box_constraint(box) == 3

    simulation.step(0.125)
    daughter_a, daughter_b = simulation.divide(first_id)
    simulation.step(0.03125)
    return simulation, daughter_a, daughter_b


def _assert_cells_exact(
    actual: Simulation, expected: Simulation, *, compare_fixed: bool = True
) -> None:
    assert actual.time == expected.time
    assert actual.species_count == expected.species_count
    assert actual.signal_count == expected.signal_count
    assert actual.has_signal_grid == expected.has_signal_grid
    if actual.has_signal_grid:
        assert actual.signal_levels == expected.signal_levels
    actual_cells = actual.cells()
    expected_cells = expected.cells()
    assert len(actual_cells) == len(expected_cells)
    for left, right in zip(actual_cells, expected_cells, strict=True):
        assert left.id == right.id
        assert left.slot == right.slot
        assert (left.position.x, left.position.y, left.position.z) == (
            right.position.x,
            right.position.y,
            right.position.z,
        )
        assert (left.direction.x, left.direction.y, left.direction.z) == (
            right.direction.x,
            right.direction.y,
            right.direction.z,
        )
        assert left.length == right.length
        assert left.radius == right.radius
        assert left.growth_rate == right.growth_rate
        assert left.cell_type == right.cell_type
        if compare_fixed:
            assert left.fixed == right.fixed
        assert left.species == right.species


def _document(path: Path) -> dict[str, Any]:
    return cast(dict[str, Any], json.loads(path.read_text(encoding="utf-8")))


def _rewrite_with_state_digest(path: Path, document: dict[str, Any]) -> None:
    canonical = rfc8785.dumps(document["simulation"])
    document["integrity"]["simulation"] = hashlib.sha256(canonical).hexdigest()
    path.write_text(json.dumps(document), encoding="utf-8")


def test_checkpoint_round_trip_resumes_exactly(tmp_path: Path) -> None:
    original, daughter_a, daughter_b = _make_simulation()
    path = tmp_path / "colony.json"
    save_checkpoint(
        original,
        path,
        provenance={"model": "two-species-test", "parameters": {"seed": 19}},
    )

    document = _document(path)
    assert document["format"] == CHECKPOINT_FORMAT
    assert document["version"] == CHECKPOINT_VERSION
    assert document["provenance"]["model"] == "two-species-test"
    assert document["source_backend"]["kind"] == "cpu"
    assert document["source_backend"]["device_index"] == 0
    assert "module_source" not in path.read_text(encoding="utf-8")
    assert list(tmp_path.glob(".*.tmp")) == []

    restored = load_simulation(path)
    # A checkpoint holds state; the plan comes from the model.
    restored.set_rate_plan(_rate_plan())
    _assert_cells_exact(restored, original)
    assert restored.lineage_parent(daughter_a) == 1
    assert restored.lineage_parent(daughter_b) == 1
    assert restored.signal_levels == original.signal_levels

    added = CellInit()
    added.species = [0.5, 0.75]
    assert restored.add_cell(added) == original.add_cell(added)
    plane = PlaneConstraintInit()
    assert restored.add_plane_constraint(plane) == original.add_plane_constraint(plane)
    restored.step(0.0625)
    original.step(0.0625)
    _assert_cells_exact(restored, original)


def test_checkpoint_bundle_reports_validated_source_metadata(tmp_path: Path) -> None:
    simulation, _, _ = _make_simulation()
    path = tmp_path / "source.json"
    save_checkpoint(simulation, path)

    bundle = load_checkpoint(path)

    assert bundle.source_backend.kind is BackendKind.CPU
    assert bundle.source_backend.name == "cpu-reference"
    assert bundle.source_backend.device == "host"
    assert bundle.source_backend.device_index == 0
    assert bundle.source_backend.native

    document = _document(path)
    document["source_backend"]["kind"] = "opencl"
    path.write_text(json.dumps(document), encoding="utf-8")
    with pytest.raises(CheckpointError, match="unknown backend kind"):
        load_checkpoint(path)


def test_grid_obstacles_round_trip_exactly(tmp_path: Path) -> None:
    simulation = Simulation()
    shape = GridShape()
    shape.x = 3
    grid = SignalGridSpec()
    grid.signal_count = 1
    grid.shape = shape
    grid.diffusion = [0.5]
    grid.obstacles = [0, 1, 0]
    simulation.configure_signal_grid(grid, [2.0, 0.0, 0.5])
    path = tmp_path / "masked.json"
    save_checkpoint(simulation, path)

    document = _document(path)
    assert document["simulation"]["signal_grid"]["spec"]["obstacles"] == [0, 1, 0]

    restored = load_simulation(path)
    checkpoint = restored._checkpoint()
    assert checkpoint.signal_grid is not None
    assert list(checkpoint.signal_grid.spec.obstacles) == [0, 1, 0]
    restored.step(0.25)
    assert restored.signal_levels == [2.0, 0.0, 0.5]


def test_a_grid_keeps_the_distance_it_states_from_its_walls(tmp_path: Path) -> None:
    simulation = Simulation()
    shape = GridShape()
    shape.x = 3
    grid = SignalGridSpec()
    grid.signal_count = 1
    grid.shape = shape
    grid.diffusion = [0.5]
    grid.obstacles = [0, 1, 0]
    grid.wall_distance = [0.25, -0.75, 0.5]
    simulation.configure_signal_grid(grid, [2.0, 0.0, 0.5])
    path = tmp_path / "walled.json"
    save_checkpoint(simulation, path)

    assert _document(path)["simulation"]["signal_grid"]["spec"]["wall_distance"] == [
        0.25,
        -0.75,
        0.5,
    ]
    checkpoint = load_simulation(path)._checkpoint()
    assert checkpoint.signal_grid is not None
    assert list(checkpoint.signal_grid.spec.wall_distance) == [0.25, -0.75, 0.5]


def test_affine_grid_reaction_round_trips_exactly(tmp_path: Path) -> None:
    simulation = Simulation()
    shape = GridShape()
    shape.x = 2
    shape.y = 1
    shape.z = 1
    reaction = SignalGridAffineReaction()
    reaction.source_rates = [2.0, 0.0]
    reaction.loss_rates = [0.5, 1.0]
    grid = SignalGridSpec()
    grid.signal_count = 1
    grid.shape = shape
    grid.diffusion = [0.0]
    grid.reaction = reaction
    simulation.configure_signal_grid(grid, [1.0, 2.0])
    path = tmp_path / "affine-reaction.json"

    save_checkpoint(simulation, path)

    document = _document(path)
    assert document["simulation"]["signal_grid"]["spec"]["reaction"] == {
        "source_rates": [2.0, 0.0],
        "loss_rates": [0.5, 1.0],
    }
    restored = load_simulation(path)
    checkpoint = restored._checkpoint()
    assert checkpoint.signal_grid is not None
    restored_reaction = checkpoint.signal_grid.spec.reaction
    assert restored_reaction is not None
    assert restored_reaction.source_rates == [2.0, 0.0]
    assert restored_reaction.loss_rates == [0.5, 1.0]
    restored.step(0.5)
    for level, expected in zip(restored.signal_levels, [1.6, 2.0 / 1.5], strict=True):
        assert math.isclose(level, expected, rel_tol=1.0e-6)

    invalid = _document(path)
    invalid["simulation"]["signal_grid"]["spec"]["reaction"]["loss_rates"][0] = -0.5
    _rewrite_with_state_digest(path, invalid)
    with pytest.raises(CheckpointError, match="affine loss rates"):
        load_simulation(path)


def test_signal_solver_configuration_round_trips(tmp_path: Path) -> None:
    simulation, _, _ = _make_simulation()
    checkpoint = simulation._checkpoint()
    assert checkpoint.signal_grid is not None
    checkpoint.signal_grid.spec.solver.max_iterations = 321
    checkpoint.signal_grid.spec.solver.absolute_tolerance = 2.0e-7
    checkpoint.signal_grid.spec.solver.relative_tolerance = 3.0e-6
    simulation = Simulation(BackendKind.CPU, checkpoint)
    path = tmp_path / "solver.json"
    save_checkpoint(simulation, path)

    restored = load_simulation(path)
    restored_checkpoint = restored._checkpoint()
    assert restored_checkpoint.signal_grid is not None
    spec = restored_checkpoint.signal_grid.spec
    assert spec.solver.max_iterations == 321
    assert math.isclose(spec.solver.absolute_tolerance, 2.0e-7, rel_tol=1.0e-6)
    assert math.isclose(spec.solver.relative_tolerance, 3.0e-6, rel_tol=1.0e-6)


def test_checkpoint_holds_its_model(tmp_path: Path) -> None:
    cell = Strain("cell").grows(0.5)
    model = Model.builder("held").seed(9).inoculate(cell, [Founder(length=2.0)]).build()
    model.run(steps=3, dt=0.1)
    path = tmp_path / "model.json"
    model.save(path, {"note": "kept"})

    document = _document(path)
    assert CHECKPOINT_VERSION == 15
    assert document["version"] == CHECKPOINT_VERSION
    assert document["model"] == {
        "completed_steps": 3,
        "reservoirs": [],
        "flow": {
            "steps_since_solve": 0,
            "exerted": [],
            "fluid": {
                "ports": [],
                "held": [],
            },
        },
        "definition": model.run_definition,
    }
    run = cast(dict[str, Any], model.run_definition)
    assert run["kind"] == "Run"
    assert run["spec"]["seed"] == "9"
    assert run["spec"]["model"]["spec"] == model.definition["spec"]
    assert document["provenance"] == {"note": "kept"}
    bundle = load_checkpoint(path)
    assert bundle.model == document["model"]
    _assert_cells_exact(bundle.simulation(), simulation_of(model))

    restored = Model.load(path)
    assert (restored.name, restored.completed_steps, restored.time) == ("held", 3, model.time)
    assert restored.definition == model.definition

    # The definition is authenticated with the rest of the model member.
    document["model"]["definition"]["spec"]["seed"] = "10"
    tampered = tmp_path / "tampered.json"
    tampered.write_text(json.dumps(document), encoding="utf-8")
    with pytest.raises(CheckpointError, match="model digest"):
        Model.load(tampered)

    def rewritten(change: Mapping[str, Any] | None) -> Path:
        document["model"] = {} if change is None else {**bundle.model, **change}
        canonical = rfc8785.dumps(document["model"])
        document["integrity"]["model"] = hashlib.sha256(canonical).hexdigest()
        tampered.write_text(json.dumps(document), encoding="utf-8")
        return tampered

    with pytest.raises(CheckpointError, match="does not hold a model"):
        Model.load(rewritten(None))
    for change in ({"extra": 1}, {"flow": None}, {"completed_steps": "3"}):
        with pytest.raises(CheckpointError, match="a checkpoint's model holds"):
            Model.load(rewritten(change))
    with pytest.raises(CheckpointError, match="could not read checkpoint"):
        Model.load(tmp_path / "absent.json")


def test_a_model_with_a_long_title_loads_again(tmp_path: Path) -> None:
    # A title's resource name is one part, which has at most 63 characters.
    title = "Microcolony growth under nutrient limitation in a shallow pillar channel"
    model = Model.builder(title).inoculate(Strain("cell"), [Founder()]).build()
    path = tmp_path / "model.json"
    model.save(path)
    assert Model.load(path).name == title


def test_checkpoint_rejects_corruption_and_invalid_state(tmp_path: Path) -> None:
    simulation, _, _ = _make_simulation()
    path = tmp_path / "colony.json"
    save_checkpoint(simulation, path)

    corrupted = _document(path)
    corrupted["simulation"]["world"]["cells"][0]["length"] = 99.0
    path.write_text(json.dumps(corrupted), encoding="utf-8")
    with pytest.raises(CheckpointError, match="digest"):
        load_simulation(path)

    save_checkpoint(simulation, path)
    invalid = _document(path)
    invalid["simulation"]["world"]["cells"][0]["slot"] = 7
    _rewrite_with_state_digest(path, invalid)
    with pytest.raises(CheckpointError, match="slots"):
        load_simulation(path)

    save_checkpoint(simulation, path)
    unsupported = _document(path)
    unsupported["version"] = CHECKPOINT_VERSION + 1
    path.write_text(json.dumps(unsupported), encoding="utf-8")
    with pytest.raises(CheckpointError, match="unsupported checkpoint version"):
        load_simulation(path)

    save_checkpoint(simulation, path)
    unknown = _document(path)
    unknown["simulation"]["world"]["mystery"] = 1
    _rewrite_with_state_digest(path, unknown)
    with pytest.raises(CheckpointError, match="unknown keys"):
        load_simulation(path)


def test_checkpoint_rejects_executable_or_non_json_values(tmp_path: Path) -> None:
    simulation, _, _ = _make_simulation()
    path = tmp_path / "colony.json"
    with pytest.raises(CheckpointError, match="provenance"):
        save_checkpoint(simulation, path, provenance={"callback": object()})  # type: ignore[dict-item]
    assert not path.exists()

    path.write_text('{"format":"microsimulator-checkpoint","value":NaN}', encoding="utf-8")
    with pytest.raises(CheckpointError, match="not valid JSON"):
        load_simulation(path)

    path.write_text('{"format":"first","format":"second"}', encoding="utf-8")
    with pytest.raises(CheckpointError, match="duplicate key"):
        load_simulation(path)


def test_checkpoint_preserves_negative_zero(tmp_path: Path) -> None:
    simulation = Simulation()
    cell = CellInit()
    position = Vec3()
    position.x = -0.0
    cell.position = position
    cell.growth_rate = -0.0
    simulation.add_cell(cell)
    path = tmp_path / "zero.json"
    save_checkpoint(simulation, path)

    restored = load_simulation(path).cells()[0]
    assert math.copysign(1.0, restored.position.x) == -1.0
    assert math.copysign(1.0, restored.growth_rate) == -1.0
