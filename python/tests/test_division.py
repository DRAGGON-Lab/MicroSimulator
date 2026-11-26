from __future__ import annotations

import random
from pathlib import Path
from typing import cast

import pytest
from microsimulator import (
    BackendKind,
    CellInit,
    ControllerStateError,
    ControllerStep,
    NativeController,
    Simulation,
    StepPlan,
    UniformLengthDivision,
    Vec3,
)
from microsimulator.checkpoint import JSONValue


def test_uniform_length_division_tracks_native_identities() -> None:
    simulation = Simulation(BackendKind.CPU)
    founder = CellInit()
    founder.length = 4.0
    founder_id = simulation.add_cell(founder)
    stream = random.Random(7)
    state: dict[str, JSONValue] = {}
    policy = UniformLengthDivision(2.0, 2.5, jitter_z=False)
    policy.initialize(state, stream, (founder_id,))

    def regulate(step: ControllerStep) -> StepPlan:
        return StepPlan(divisions=policy.requests(step))

    controller = NativeController(
        simulation,
        model_id="division-policy-test",
        model_version=1,
        rng=stream,
        regulate=regulate,
        on_division=policy.on_division,
        state=state,
    )
    controller.step(0.0)

    targets_state = cast(dict[str, JSONValue], controller.state["length_division"])
    targets = cast(dict[str, JSONValue], targets_state["targets"])
    daughters = simulation.cells()
    assert set(targets) == {str(cell.id) for cell in daughters}
    assert {simulation.lineage_parent(cell.id) for cell in daughters} == {founder_id}
    assert all(cell.direction.z == 0.0 for cell in daughters)


def test_division_and_removal_in_the_same_plan_coexist() -> None:
    # Plan removals apply after divisions, so a forgotten (about-to-be-removed)
    # cell is still active while division callbacks run.
    simulation = Simulation(BackendKind.CPU)
    divider = CellInit()
    divider.length = 4.0
    divider.position = Vec3(0.0, 5.0, 0.0)
    divider_id = simulation.add_cell(divider)
    leaver = CellInit()
    leaver.length = 1.0
    leaver_id = simulation.add_cell(leaver)
    stream = random.Random(11)
    state: dict[str, JSONValue] = {}
    policy = UniformLengthDivision(2.0, 2.5, jitter_z=False)
    policy.initialize(state, stream, (divider_id, leaver_id))

    def regulate(step: ControllerStep) -> StepPlan:
        divisions = policy.requests(step)
        policy.forget(step, (leaver_id,))
        return StepPlan(divisions=divisions, removals=(leaver_id,))

    controller = NativeController(
        simulation,
        model_id="division-with-removal-test",
        model_version=1,
        rng=stream,
        regulate=regulate,
        on_division=policy.on_division,
        state=state,
    )
    controller.step(0.0)

    targets_state = cast(dict[str, JSONValue], controller.state["length_division"])
    targets = cast(dict[str, JSONValue], targets_state["targets"])
    daughters = simulation.cells()
    assert len(daughters) == 2
    assert set(targets) == {str(cell.id) for cell in daughters}
    assert all(simulation.lineage_parent(cell.id) == divider_id for cell in daughters)


def test_uniform_length_division_rejects_missing_target_state() -> None:
    simulation = Simulation()
    simulation.add_cell(CellInit())
    policy = UniformLengthDivision(2.0, 2.5)
    controller = NativeController(
        simulation,
        model_id="missing-target-test",
        model_version=1,
        rng=random.Random(0),
        regulate=lambda step: StepPlan(divisions=policy.requests(step)),
    )
    with pytest.raises(ControllerStateError, match="length_division"):
        controller.step(0.1)


def test_founder_initialization_caps_native_precision_without_resampling() -> None:
    from microsimulator import capped_founder_length

    stream = random.Random(71)
    expected = random.Random(71)
    policy = UniformLengthDivision(2.5, 3.0)
    simulation = Simulation(BackendKind.CPU, species_count=2)
    founders: list[CellInit] = []
    for index, length in enumerate((3.5, 1.0, 3.5, 2.75)):
        founder = CellInit()
        founder.position = Vec3(index * 10.0, 2.0, 3.0)
        founder.direction = Vec3(0.0, 1.0, 0.0)
        founder.length = length
        founder.radius = 0.4
        founder.cell_type = index
        founder.species = [2.0, 3.0]
        founders.append(founder)
    state: dict[str, JSONValue] = {}
    ids = policy.initialize_founders(simulation, state, stream, tuple(founders))
    target_state = cast(dict[str, JSONValue], state[policy.state_key])
    targets = cast(dict[str, float], target_state["targets"])
    for index, (cell_id, requested) in enumerate(zip(ids, (3.5, 1.0, 3.5, 2.75), strict=True)):
        target = expected.uniform(2.5, 3.0)
        cell = simulation.cell(cell_id)
        assert targets[str(cell_id)] == target
        assert cell.length <= target
        assert cell.length == capped_founder_length(requested, target)
        assert (cell.position.x, cell.position.y, cell.position.z) == (index * 10.0, 2.0, 3.0)
        assert (cell.direction.x, cell.direction.y, cell.direction.z) == (0.0, 1.0, 0.0)
        assert abs(cell.radius - 0.4) < 1.0e-7
        assert cell.cell_type == index
        assert cell.species == [2.0, 3.0]
    assert stream.getstate() == expected.getstate()
    with pytest.raises(ControllerStateError, match="already contains"):
        policy.initialize_founders(simulation, state, stream, ())


def test_capped_founder_length_rounds_down_when_nearest_float_exceeds_target() -> None:
    from microsimulator import capped_founder_length

    target = 2.99999999
    founder = CellInit()
    founder.length = target
    assert founder.length > target  # nearest native float rounds up
    founder.length = capped_founder_length(3.5, target)
    assert founder.length <= target
    assert capped_founder_length(1.5, target) == 1.5
    assert capped_founder_length(0.0, 0.0) == 0.0
    for invalid in (-1.0, float("inf"), float("nan")):
        with pytest.raises(ValueError):
            capped_founder_length(invalid, 3.0)
        with pytest.raises(ValueError):
            capped_founder_length(3.0, invalid)


def test_birth_conditioned_division_draws_in_pole_length_units() -> None:
    from microsimulator import BirthConditionedDivision

    policy = BirthConditionedDivision(mean_added=1.0, reference_birth=2.0, slope=0.5)
    sim = Simulation()
    founders: list[CellInit] = []
    for length, radius in [(1.0, 0.5), (1.0, 1.0), (0.0, 0.5)]:
        c = CellInit()
        c.length, c.radius = length, radius
        founders.append(c)
    state: dict[str, JSONValue] = {}
    ids = policy.initialize_founders(sim, state, random.Random(91), tuple(founders))
    targets = cast(dict[str, dict[str, float]], state[policy.state_key])["targets"]
    assert [targets[str(i)] for i in ids] == [2.0, 2.5, 1.0]
    assert [sim.cell(i).length for i in ids] == [1.0, 1.0, 0.0]


def test_existing_newborns_get_targets_from_their_own_geometry() -> None:
    from microsimulator import BirthConditionedDivision

    policy = BirthConditionedDivision(2.0, 3.0, slope=-0.25)
    sim = Simulation()
    c = CellInit()
    c.length, c.radius = 1.0, 0.5
    first = sim.add_cell(c)
    c.length = 3.0
    second = sim.add_cell(c)
    state: dict[str, JSONValue] = {}
    policy.initialize(sim, state, random.Random(1), (first, second))
    assert state[policy.state_key] == {"targets": {str(first): 3.25, str(second): 4.75}}
    with pytest.raises(ControllerStateError, match="already contains"):
        policy.initialize(sim, state, random.Random(1), (first, second))


def test_birth_conditioned_division_continues_draws_after_restore(tmp_path: Path) -> None:
    from microsimulator import BirthConditionedDivision, load_checkpoint_bundle, save_checkpoint

    policy = BirthConditionedDivision(1.0, 2.0, slope=-0.1, residual_cv=0.2)
    sim, rng = Simulation(), random.Random(23)
    founder = CellInit()
    founder.length = 1.0
    state: dict[str, JSONValue] = {}
    policy.initialize_founders(sim, state, rng, (founder,))

    def regulate(step: ControllerStep) -> StepPlan:
        return StepPlan(divisions=policy.requests(step))

    controller = NativeController(
        sim,
        rng=rng,
        state=state,
        model_id="adder-resume",
        model_version=1,
        regulate=regulate,
        on_division=policy.on_division,
    )
    save_checkpoint(sim, tmp_path / "state.json", controller=controller.controller_state())
    restored = NativeController.from_checkpoint(
        load_checkpoint_bundle(tmp_path / "state.json"),
        model_id="adder-resume",
        model_version=1,
        regulate=regulate,
        on_division=policy.on_division,
    )
    for engine in (controller, restored):
        cell = engine.simulation.cells()[0]
        engine.simulation.set_cell_geometry(cell.id, cell.position, cell.direction, 4.0)
        engine.step(0.0)
    assert len(sim.cells()) == 2
    assert restored.controller_state() == controller.controller_state()


@pytest.mark.parametrize(("slope", "cv"), [(0.0, -1.0), (float("nan"), 0.0)])
def test_birth_conditioned_division_rejects_invalid_parameters(slope: float, cv: float) -> None:
    from microsimulator import BirthConditionedDivision

    with pytest.raises(ValueError):
        BirthConditionedDivision(1.0, 2.0, slope=slope, residual_cv=cv)
