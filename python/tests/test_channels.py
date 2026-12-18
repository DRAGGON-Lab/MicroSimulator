from __future__ import annotations

# ruff: noqa: RUF001 -- explicit Unicode-label coverage.
import hashlib
import json
from pathlib import Path
from typing import Any, cast

import pytest
import rfc8785
from engine import (
    Simulation,
    capture_simulation_scene,
    load_checkpoint,
    load_checkpoint_bundle,
    save_checkpoint,
    simulation_of,
)
from microsimulator import (
    MAX_SCENE_CHANNELS,
    BackendKind,
    ChannelMetadata,
    ChannelMetadataError,
    CheckpointError,
    Model,
    ModelContext,
    SceneError,
    Session,
    build_model,
    dumps_scene,
    load_scene,
    parse_scene,
    save_scene,
)

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/named_channels.py"
LABELS = ChannelMetadata(
    species=("Green reporter", "Red reporter"), signals=("Nutrient", "Extracellular cue")
)


def _build() -> tuple[Model, dict[str, Any]]:
    return build_model(EXAMPLE, ModelContext(BackendKind.CPU, 0, 17))


def test_named_model_periodic_checkpoint_resume_and_standalone_export(tmp_path: Path) -> None:
    model, provenance = _build()
    assert model.channel_metadata == LABELS
    output = tmp_path / "named.json"
    report = model.run(steps=2, dt=0.01, output=output, checkpoint_every=1, provenance=provenance)
    for path in (*report.periodic_checkpoints, output):
        assert load_checkpoint_bundle(path).channel_metadata == LABELS
    bundle = load_checkpoint_bundle(output)
    resumed = Model.load(output)
    assert resumed.channel_metadata == LABELS
    resumed_output = tmp_path / "continued.json"
    resumed.run(steps=1, dt=0.01, output=resumed_output)
    continued = load_checkpoint_bundle(resumed_output)
    assert continued.channel_metadata == LABELS
    model.step(0.01)
    assert continued.simulation.signal_levels == simulation_of(model).signal_levels
    assert continued.simulation.cell(1).species == simulation_of(model).cell(1).species
    # Only data and the bundle API are needed to export; no model import/execute.
    destination = tmp_path / "named.scene.json"
    frame = capture_simulation_scene(bundle.simulation, channel_metadata=bundle.channel_metadata)
    save_scene(frame, destination)
    assert load_scene(destination).channel_metadata == LABELS


def test_session_labels_survive_step_reset_and_checkpoint(tmp_path: Path) -> None:
    session = Session(_build()[0].run_definition, time_step=0.01)
    for operation in (lambda: None, session.step, session.reset):
        operation()
        header, levels = session.frame()
        message = cast(dict[str, Any], json.loads(header))
        # A frame's scene holds the cells and their labels; the signal
        # grid and its labels travel beside it.
        frame = parse_scene(json.dumps(message["scene"]))
        assert frame.channel_metadata.species == LABELS.species
        assert frame.signal_grid is None
        grid = cast(dict[str, Any], message["signal_grid"])
        assert tuple(grid["labels"]) == LABELS.signals
        assert levels is not None and len(levels) == grid["levels"]["byte_length"]
    session.save(tmp_path / "live.json")
    assert load_checkpoint_bundle(tmp_path / "live.json").channel_metadata == LABELS


def test_metadata_counts_fail_before_writing(tmp_path: Path) -> None:
    model, _ = _build()
    short = ChannelMetadata(species=("only one",))
    with pytest.raises(ChannelMetadataError, match=r"species: expected 2 labels"):
        capture_simulation_scene(simulation_of(model), channel_metadata=short)
    with pytest.raises(CheckpointError, match=r"species: expected 2 labels"):
        save_checkpoint(simulation_of(model), tmp_path / "bad.json", channel_metadata=short)
    assert not (tmp_path / "bad.json").exists()
    with pytest.raises(ChannelMetadataError, match=r"signals: expected 2 labels"):
        ChannelMetadata(signals=()).resolved(2, 2)


def test_missing_duplicate_unicode_empty_and_markup_labels_roundtrip(tmp_path: Path) -> None:
    model, _ = _build()
    labels = ChannelMetadata(species=("<b>α 🧪</b>", "<b>α 🧪</b>"), signals=(None, " "))
    save_checkpoint(simulation_of(model), tmp_path / "labels.json", channel_metadata=labels)
    bundle = load_checkpoint_bundle(tmp_path / "labels.json")
    assert bundle.channel_metadata == labels
    frame = capture_simulation_scene(bundle.simulation, channel_metadata=bundle.channel_metadata)
    assert parse_scene(dumps_scene(frame)).channel_metadata == labels
    with pytest.raises(CheckpointError, match="contains channel metadata"):
        load_checkpoint(tmp_path / "labels.json")
    with pytest.raises(ChannelMetadataError, match="invalid Unicode"):
        ChannelMetadata(species=("\ud800",))
    with pytest.raises(ChannelMetadataError, match="expected a string"):
        ChannelMetadata.from_json({"species": [7], "signals": []}, 1, 0)


def test_metadata_and_state_tampering_rejected(tmp_path: Path) -> None:
    model, _ = _build()
    path = tmp_path / "labels.json"
    save_checkpoint(simulation_of(model), path, channel_metadata=LABELS)
    document = json.loads(path.read_text())
    document["channel_metadata"]["species"][0] = "tampered"
    path.write_text(json.dumps(document))
    with pytest.raises(CheckpointError, match="channel metadata digest does not match"):
        load_checkpoint_bundle(path)
    save_checkpoint(simulation_of(model), path, channel_metadata=LABELS)
    document = json.loads(path.read_text())
    document["simulation"]["time"] = 999
    path.write_text(json.dumps(document))
    with pytest.raises(CheckpointError, match="state digest does not match"):
        load_checkpoint_bundle(path)


def test_checkpoint_holds_more_channels_than_a_scene_presents(tmp_path: Path) -> None:
    # Native state is allowed more channels than a presentation scene.
    simulation = Simulation(BackendKind.CPU, species_count=MAX_SCENE_CHANNELS + 1)
    path = tmp_path / "wide.json"
    save_checkpoint(simulation, path)
    bundle = load_checkpoint_bundle(path)
    assert bundle.simulation.species_count == MAX_SCENE_CHANNELS + 1
    assert bundle.channel_metadata == ChannelMetadata().resolved(MAX_SCENE_CHANNELS + 1, 0)
    assert load_checkpoint(path).species_count == MAX_SCENE_CHANNELS + 1
    with pytest.raises(SceneError, match="scene presentation channel budget of 4096"):
        capture_simulation_scene(bundle.simulation, channel_metadata=bundle.channel_metadata)

    # Untrusted input must pass its integrity validation before it is decoded.
    document = json.loads(path.read_text())
    document["simulation"]["world"]["species_count"] = (1 << 32) - 1
    path.write_text(json.dumps(document))
    with pytest.raises(CheckpointError, match="state digest does not match"):
        load_checkpoint_bundle(path)


def test_scene_rejects_tampered_payload_and_invalid_labels() -> None:
    model, _ = _build()
    frame = capture_simulation_scene(simulation_of(model), channel_metadata=LABELS)
    document = json.loads(dumps_scene(frame))
    document["frame"]["time"] = 999
    with pytest.raises(SceneError, match="frame digest does not match"):
        parse_scene(json.dumps(document))
    document["frame"]["channel_metadata"] = {"species": [], "signals": [None, None]}
    document["integrity"]["frame"] = hashlib.sha256(rfc8785.dumps(document["frame"])).hexdigest()
    with pytest.raises(SceneError, match="species: expected 2 labels"):
        parse_scene(json.dumps(document))


def test_unnamed_native_state_and_closed_channel_schema() -> None:
    simulation = Simulation(species_count=2)
    assert capture_simulation_scene(simulation).channel_metadata == ChannelMetadata(
        species=(None, None), signals=()
    )
    with pytest.raises(ChannelMetadataError, match="exactly species and signals"):
        ChannelMetadata.from_json({"species": [], "signals": [], "extra": []}, 0, 0)


def test_shared_python_typescript_v3_fixture() -> None:
    frame = load_scene(ROOT / "desktop/tests/fixtures/channels-v3.scene.json")
    assert frame.channel_metadata.species == ("<b>α 🧪</b>", "<b>α 🧪</b>")
    assert frame.channel_metadata.signals == (None, " ")
