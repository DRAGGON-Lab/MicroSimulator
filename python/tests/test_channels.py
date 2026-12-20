from __future__ import annotations

# ruff: noqa: RUF001 -- explicit Unicode-label coverage.
import json
import math
from pathlib import Path
from typing import Any, cast

import pytest
from engine import (
    Simulation,
    dumps_simulation_scene,
    load_checkpoint,
    load_simulation,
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
)

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/named_channels.py"
LABELS = ChannelMetadata(
    species=("Green reporter", "Red reporter"), signals=("Nutrient", "Extracellular cue")
)


def _scene_labels(simulation: Simulation, labels: ChannelMetadata) -> ChannelMetadata:
    frame = json.loads(dumps_simulation_scene(simulation, channel_metadata=labels))["frame"]
    written = frame["channel_metadata"]
    return ChannelMetadata(tuple(written["species"]), tuple(written["signals"]))


def _build() -> tuple[Model, dict[str, Any]]:
    return build_model(EXAMPLE, ModelContext(BackendKind.CPU, 0, 17))


def test_named_model_periodic_checkpoint_resume_and_standalone_export(tmp_path: Path) -> None:
    model, provenance = _build()
    assert model.channel_metadata == LABELS
    output = tmp_path / "named.json"
    report = model.run(steps=2, dt=0.01, output=output, checkpoint_every=1, provenance=provenance)
    for path in (*report.periodic_checkpoints, output):
        assert load_checkpoint(path).channel_metadata == LABELS
    bundle = load_checkpoint(output)
    resumed = Model.load(output)
    assert resumed.channel_metadata == LABELS
    resumed_output = tmp_path / "continued.json"
    resumed.run(steps=1, dt=0.01, output=resumed_output)
    continued = load_checkpoint(resumed_output)
    assert continued.channel_metadata == LABELS
    model.step(0.01)
    assert continued.simulation().signal_levels == simulation_of(model).signal_levels
    assert continued.simulation().cell(1).species == simulation_of(model).cell(1).species
    # Only data and the bundle API are needed to export; no model import/execute.
    assert _scene_labels(bundle.simulation(), LABELS) == LABELS


def test_session_labels_survive_step_reset_and_checkpoint(tmp_path: Path) -> None:
    session = Session(_build()[0].run_definition, time_step=0.01)
    for operation in (lambda: None, session.step, session.reset):
        operation()
        header, levels = session.frame()
        message = cast(dict[str, Any], json.loads(header))
        labels = message["scene"]["channel_metadata"]
        assert tuple(labels["species"]) == LABELS.species
        assert tuple(labels["signals"]) == LABELS.signals
        grid = message["scene"]["signal_grid"]
        assert levels is not None
        assert len(levels) == 4 * grid["signal_count"] * math.prod(grid["shape"])
    session.save(tmp_path / "live.json")
    assert load_checkpoint(tmp_path / "live.json").channel_metadata == LABELS


def test_metadata_counts_must_match() -> None:
    model, _ = _build()
    short = ChannelMetadata(species=("only one",))
    with pytest.raises(ChannelMetadataError, match=r"species: expected 2 labels"):
        dumps_simulation_scene(simulation_of(model), channel_metadata=short)
    with pytest.raises(ChannelMetadataError, match=r"signals: expected 2 labels"):
        ChannelMetadata(signals=()).resolved(2, 2)


def test_missing_duplicate_unicode_empty_and_markup_labels_roundtrip() -> None:
    model, _ = _build()
    labels = ChannelMetadata(species=("<b>α 🧪</b>", "<b>α 🧪</b>"), signals=(None, " "))
    assert _scene_labels(simulation_of(model), labels) == labels
    with pytest.raises(ChannelMetadataError, match="invalid Unicode"):
        ChannelMetadata(species=("\ud800",))
    with pytest.raises(ChannelMetadataError, match="expected a string"):
        ChannelMetadata.from_json({"species": [7], "signals": []}, 1, 0)


def test_checkpoint_state_tampering_rejected(tmp_path: Path) -> None:
    model, _ = _build()
    path = tmp_path / "state.json"
    model.save(path)
    document = json.loads(path.read_text())
    document["simulation"]["time"] = 999
    path.write_text(json.dumps(document))
    with pytest.raises(CheckpointError, match="state digest does not match"):
        load_checkpoint(path)


def test_checkpoint_holds_more_channels_than_a_scene_presents(tmp_path: Path) -> None:
    # Native state is allowed more channels than a presentation scene.
    simulation = Simulation(BackendKind.CPU, species_count=MAX_SCENE_CHANNELS + 1)
    path = tmp_path / "wide.json"
    save_checkpoint(simulation, path)
    restored = load_simulation(path)
    assert restored.species_count == MAX_SCENE_CHANNELS + 1
    with pytest.raises(SceneError, match="scene presentation channel budget of 4096"):
        dumps_simulation_scene(restored)

    # Untrusted input must pass its integrity validation before it is decoded.
    document = json.loads(path.read_text())
    document["simulation"]["world"]["species_count"] = (1 << 32) - 1
    path.write_text(json.dumps(document))
    with pytest.raises(CheckpointError, match="state digest does not match"):
        load_checkpoint(path)


def test_unnamed_native_state_and_closed_channel_schema() -> None:
    simulation = Simulation(species_count=2)
    assert _scene_labels(simulation, ChannelMetadata()) == ChannelMetadata(
        species=(None, None), signals=()
    )
    with pytest.raises(ChannelMetadataError, match="exactly species and signals"):
        ChannelMetadata.from_json({"species": [], "signals": [], "extra": []}, 0, 0)
