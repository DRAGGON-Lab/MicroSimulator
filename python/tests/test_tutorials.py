from __future__ import annotations

import math
from pathlib import Path

import microsimulator as ms
import numpy as np
import pytest
from engine import load_checkpoint, simulation_of
from microsimulator.checkpoint import JSONValue

_ROOT = Path(__file__).resolve().parents[2]
_TUTORIALS = _ROOT / "examples" / "tutorials"

_MODELS: tuple[tuple[str, dict[str, JSONValue]], ...] = (
    *(
        ("biophysics.py", {"scenario": scenario})
        for scenario in ("basics", "two_types", "short_cells", "cocci", "competition", "box")
    ),
    *(
        ("gene_expression.py", {"scenario": scenario})
        for scenario in (
            "constitutive",
            "unit_rate_constitutive",
            "dilution",
            "derepression",
            "oscillator",
        )
    ),
    *(
        ("signaling.py", {"scenario": scenario})
        for scenario in ("single_gene", "communication", "mutualism")
    ),
    *(
        ("simbol_circuits.py", {"circuit": circuit})
        for circuit in ("bba_0001", "bba_0002", "bba_0003", "bba_0004", "bba_0005", "bba_i5200")
    ),
    ("gene_noise.py", {}),
    ("sticky_mat.py", {}),
    ("filament.py", {}),
    ("biofilm.py", {}),
    ("plasmid_segregation.py", {"copies_per_cell": 10}),
    ("conjugation.py", {"transfer_probability": 0.1}),
    ("chemotaxis.py", {}),
    ("danino_clock.py", {}),
    ("biopixel_trap.py", {}),
    ("pillar_channel.py", {}),
)

# Every model whose cells divide at a length drawn for each of them.
_FOUNDER_MODELS: tuple[tuple[str, dict[str, JSONValue]], ...] = (
    *(entry for entry in _MODELS if entry[0] != "chemotaxis.py"),
    ("../culture_dish.py", {}),
    ("../microfluidic_trap.py", {}),
)

_DIVISION_LENGTH = ms.Property("division length")


def _build(
    filename: str, seed: int, parameters: dict[str, JSONValue] | None = None
) -> tuple[ms.Model, dict[str, JSONValue]]:
    return ms.build_model(
        _TUTORIALS / filename,
        ms.ModelContext(ms.BackendKind.CPU, 0, seed=seed, parameters=parameters or {}),
    )


def _cells(model: ms.Model) -> list[tuple[object, ...]]:
    simulation = simulation_of(model)
    return [
        (
            cell.id,
            simulation.lineage_parent(cell.id),
            cell.position.x,
            cell.position.y,
            cell.position.z,
            cell.direction.x,
            cell.direction.y,
            cell.direction.z,
            cell.length,
            cell.cell_type,
            cell.species,
            cell.properties,
        )
        for cell in simulation.cells()
    ]


@pytest.mark.parametrize(("filename", "parameters"), _MODELS)
def test_all_tutorial_scenarios_build_run_and_checkpoint(
    filename: str, parameters: dict[str, JSONValue], tmp_path: Path
) -> None:
    model, provenance = _build(filename, 17, parameters)
    output = tmp_path / "tutorial.json"
    report = model.run(steps=10, dt=0.01, output=output, provenance=provenance)
    assert report.completed_steps == 10
    assert report.cell_count > 0
    signals = model.last_step.signals
    assert (signals is not None and signals.converged) == bool(model.signal_names)

    checkpoint = load_checkpoint(output)
    checkpoint.simulation().validate()
    assert checkpoint.provenance["model"] == provenance["model"]

    # The checkpoint alone continues the run exactly as the model does.
    resumed = ms.Model.load(output)
    assert resumed.definition == model.definition
    model.run(steps=5, dt=0.01)
    resumed.run(steps=5, dt=0.01)
    assert _cells(resumed) == _cells(model)


def test_minimal_and_batch_examples_take_their_parameters() -> None:
    minimal, _ = _build("../minimal_model.py", 3, {"initial_length": 3.95, "division_length": 4.0})
    assert minimal.lengths().tolist() == [float(np.float32(3.95))]
    minimal.run(steps=10, dt=0.25)
    assert minimal.cell_count == 2
    with pytest.raises(ms.BatchError, match="parameter 'division_length' must be finite"):
        _build("../minimal_model.py", 3, {"division_length": "long"})

    batch, _ = _build("../batch_model.py", 3, {"initial_length": 2.0, "growth_rate": 0.5})
    batch.run(steps=10, dt=0.1)
    assert batch.cell_count == 1
    assert batch.growth_rates().tolist() == [0.5]
    assert math.isclose(float(batch.lengths()[0]), 3.0 * 1.05**10 - 1.0, rel_tol=1e-5)
    # The founder's place comes from the seed alone.
    again, _ = _build("../batch_model.py", 3)
    other, _ = _build("../batch_model.py", 4)
    assert again.positions()[0, 0] == batch.positions()[0, 0] != other.positions()[0, 0]


def test_mixer_example_builds_the_whole_chip_from_a_design_scene() -> None:
    scene = Path(__file__).resolve().parent / "fixtures" / "design" / "mixer.scene.json"
    with pytest.raises(ms.BatchError, match="the mixer needs a scene parameter"):
        _build("../mixer_device.py", 0)
    model, _ = _build("../mixer_device.py", 0, {"scene": str(scene), "spacing": 100.0})
    assert model.cell_count == 0
    assert model.signal_names[1:] == ["Third liquid", "Second liquid", "First liquid"]
    model.run(steps=5, dt=0.1)
    signals = model.last_step.signals
    assert signals is not None and signals.converged
    # Each liquid has entered at its own inlet and nowhere exceeds what enters.
    for name in model.signal_names[1:]:
        levels = model.field(ms.Signal(name))
        assert 0.1 < float(levels.max()) <= 1.0 + 1e-4
        assert float(levels.min()) >= -1e-4


@pytest.mark.parametrize("filename", ["conjugation.py", "plasmid_segregation.py"])
def test_plasmid_colonies_spread_across_the_founder_axis(filename: str) -> None:
    model, _ = _build(filename, 0)
    model.run(steps=213, dt=0.02)
    # The founders lie on the x axis. Contact moves their descendants sideways
    # by more than a cell diameter and leaves them in the plane.
    assert np.ptp(model.positions()[:, 1]) > 1.0
    assert np.all(model.directions()[:, 2] == 0)


def test_plasmid_tutorial_keeps_exact_copy_counts_and_reported_fractions() -> None:
    model, _ = _build("plasmid_segregation.py", 23, {"copies_per_cell": 6})
    model.run(steps=150, dt=0.02)
    assert model.cell_count >= 8
    a = model.levels(ms.Property("A copies"))
    b = model.levels(ms.Property("B copies"))
    assert np.array_equal(a + b, np.full(model.cell_count, 6.0, dtype=np.float32))
    assert np.array_equal(a, np.round(a))
    assert np.array_equal(model.levels(ms.Species("A fraction")), a / np.float32(6.0))
    assert np.array_equal(model.levels(ms.Species("B fraction")), b / np.float32(6.0))
    # A cell that holds one kind only has become the strain named for it.
    names = model.strain_names
    for strain, a_copies, b_copies in zip(
        model.strains().tolist(), a.tolist(), b.tolist(), strict=True
    ):
        expected = "A only" if b_copies == 0 else "B only" if a_copies == 0 else "both plasmids"
        assert names[strain] == expected


def test_plasmid_tutorial_resume_is_exact(tmp_path: Path) -> None:
    parameters: dict[str, JSONValue] = {"copies_per_cell": 6}
    uninterrupted, _ = _build("plasmid_segregation.py", 37, parameters)
    uninterrupted.run(steps=120, dt=0.02)

    split, provenance = _build("plasmid_segregation.py", 37, parameters)
    midpoint = tmp_path / "plasmid-midpoint.json"
    split.run(steps=60, dt=0.02, output=midpoint, provenance=provenance)
    resumed = ms.Model.load(midpoint)
    resumed.run(steps=60, dt=0.02)

    assert uninterrupted.cell_count > 2
    assert resumed.completed_steps == uninterrupted.completed_steps == 120
    assert resumed.time == uninterrupted.time
    assert _cells(resumed) == _cells(uninterrupted)


@pytest.mark.parametrize(("probability", "transfers"), [(1.0, True), (0.0, False)])
def test_conjugation_tutorial_transfers_only_on_contact(
    probability: float, transfers: bool
) -> None:
    model, _ = _build("conjugation.py", 29, {"transfer_probability": probability})
    recipient, donor, transconjugant = (ms.Strain(name) for name in model.strain_names)
    assert (recipient.name, donor.name) == ("recipient", "donor")

    # The founders stand apart, so nothing transfers while no cell touches another.
    assert len(model.find_cell_contacts()) == 0
    model.step(0.02)
    assert model.last_step.transitions == 0

    # The colonies grow toward each other and meet.
    first_donor = model.count(donor)
    model.run(steps=200, dt=0.02)
    assert model.count(donor) > first_donor
    assert (model.count(transconjugant) > 0) == transfers
    assert model.count(recipient) > 0 or transfers


def test_danino_tutorial_uses_device_flow_obstacles_and_washout() -> None:
    model, _ = _build("danino_clock.py", 31)
    assert model.species_names == ["LuxI", "AiiA", "GFP"]
    assert model.signal_names == ["AHL", "nutrient"]
    checkpoint = simulation_of(model)._checkpoint()  # pyright: ignore[reportPrivateUsage]
    assert checkpoint.signal_grid is not None
    spec = checkpoint.signal_grid.spec
    assert spec.velocity_field is not None
    assert any(value != 0.0 for value in spec.velocity_field.y_faces)
    # The solved field is dominated by the axial channel flow; transverse
    # components exist only as weak circulation at the trap mouth.
    assert max(abs(value) for value in spec.velocity_field.x_faces) < max(
        abs(value) for value in spec.velocity_field.y_faces
    )
    solid = sum(spec.obstacles)
    assert 0 < solid < len(spec.obstacles)
    assert spec.y_lower.patches[0].values == [0.0, 10.0]
    assert len(checkpoint.constraints.boxes) == 3

    # AiiA in the cells gives the lattice a loss of AHL and of nothing else.
    model.run(steps=20, dt=0.005)
    grid = simulation_of(model)._checkpoint().signal_grid  # pyright: ignore[reportPrivateUsage]
    assert grid is not None and grid.spec.reaction is not None
    ahl_loss, nutrient_loss = np.asarray(grid.spec.reaction.loss_rates).reshape(2, -1)
    assert ahl_loss.sum() > 0.0
    assert nutrient_loss.sum() == 0.0


def test_wall_shear_example_reads_the_stress_on_the_floor() -> None:
    model, _ = _build("../wall_shear.py", 0)
    shear = model.wall_shear_stress()
    # The lattice reaches one solid site past the device on every side.
    assert shear.shape == (42, 122, 10)
    # The lowest and the highest fluid sites stand beside the floor and the
    # roof, which bear alike.
    floor, roof = shear[:, :, 1], shear[:, :, -2]
    assert np.allclose(floor, roof, rtol=1.0e-3, atol=1.0e-4)
    # At mid-channel the floor bears a little more than plates 8 apart do at
    # the section's mean speed, 6 viscosity u / H, because the side walls
    # slow the fluid beside them: more so in the throat, a quarter as wide.
    wide = 6.0 * 1.0e-3 * 500.0 / 8.0
    assert 1.0 < floor[21, 21] / wide < 1.2
    assert 1.1 < floor[21, 61] / (4.0 * wide) < 1.4
    # A site in the middle of the fluid touches no wall.
    assert shear[21, 21, 5] == 0.0
    # The stress follows the speed of the flow.
    assert math.isclose(floor[21, 61] / floor[21, 21], 4.4, rel_tol=0.05)

    shallow = (
        ms.Model.builder("shallow")
        .inside(
            ms.Layout(
                boxes=[((0.0, 0.0, 0.0), (20.0, 40.0, 4.0))],
                size=(20.0, 40.0),
                ports=[ms.Port(ms.GridFace.Y_LOWER, speed=10.0), ms.Port(ms.GridFace.Y_UPPER)],
            ).carrying(ms.Signal("dye"), ms.Medium(diffusion=1.0))
        )
        .build()
    )
    with pytest.raises(ms.ModelError, match="needs resolved flow"):
        shallow.wall_shear_stress()
    with pytest.raises(ms.ModelError, match="needs a device with a flow"):
        ms.Model.builder("dry").inoculate(ms.Strain("cell")).build().wall_shear_stress()


def test_pillar_channel_anchors_sheds_and_washes_out() -> None:
    model, _ = _build("pillar_channel.py", 7)
    # 250 steps crosses the flow re-solve cadence at step 100 and sheds
    # daughters from every anchored lineage into the stream.
    resolved = 0
    for _ in range(250):
        model.step(0.02)
        resolved += model.last_step.flow_resolved
    assert resolved == 2

    adhesion_sites = ((-20.0, -46.0), (20.0, -46.0), (0.0, 14.0))
    cells = model.cells()
    anchored = [cell for cell in cells if cell.fixed]
    released = [cell for cell in cells if not cell.fixed]
    assert len(anchored) == 3
    assert len(released) > 3
    for cell in anchored:
        nearest = min(
            math.hypot(cell.position.x - x, cell.position.y - y) for x, y in adhesion_sites
        )
        assert nearest < 4.0
    # Released cells drift downstream of the anchors; the flow is doing work.
    assert any(cell.position.y > 30.0 for cell in released)
    for cell in cells:
        assert cell.position.z == 0.0
        assert abs(cell.position.x) < 40.0
        assert abs(cell.position.y) < 120.0


@pytest.mark.parametrize("seed", (0, 7, 17, 71))
@pytest.mark.parametrize(("filename", "parameters"), _FOUNDER_MODELS)
def test_tutorial_founders_do_not_divide_without_growth(
    filename: str, parameters: dict[str, JSONValue], seed: int
) -> None:
    model, _ = _build(filename, seed, parameters)
    assert model.cell_count > 0
    assert np.all(model.lengths() <= model.levels(_DIVISION_LENGTH))
    ids = model.ids()
    model.step(0.0)
    assert model.last_step.divisions == 0
    assert np.array_equal(model.ids(), ids)


@pytest.mark.parametrize(("filename", "parameters"), _FOUNDER_MODELS)
def test_tutorial_founder_initialization_is_deterministic_and_survives_a_checkpoint(
    filename: str, parameters: dict[str, JSONValue], tmp_path: Path
) -> None:
    first, _ = _build(filename, 71, parameters)
    second, _ = _build(filename, 71, parameters)
    assert first.definition == second.definition
    assert _cells(first) == _cells(second)

    path = tmp_path / "founders.json"
    first.save(path)
    restored = ms.Model.load(path)
    assert restored.completed_steps == 0
    assert _cells(restored) == _cells(first)
