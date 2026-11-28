"""One model through every application path on each device: run, resume, view, export."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, cast

import pytest
from microsimulator import (
    MODEL_CONTROLLER_KIND,
    Backend,
    BackendKind,
    Model,
    ModelContext,
    backend_device_count,
    build_model,
    load_checkpoint_bundle,
)
from microsimulator.analysis import export_dataset, open_dataset
from microsimulator.checkpoint import JSONValue
from microsimulator.viewer_server import LiveSession

# A cell about to divide, resting against a wall that its daughters stay on.
_MODEL = """import microsimulator as ms


def build(context):
    wall = ms.PlaneConstraintInit()
    wall.point = ms.Vec3(0.0, -0.25, 0.0)
    wall.inward_normal = ms.Vec3(0.0, 1.0, 0.0)
    division_length = float(context.parameters["division_length"])
    cell = ms.Strain("cell").grows(0.2).divides_when(ms.cell.length >= division_length)
    founder = ms.Founder(length=float(context.parameters["initial_length"]))
    return (
        ms.Model.builder("application workflow")
        .on(context.on)
        .seed(context.seed)
        .inside(ms.Chamber(planes=[wall]))
        .inoculate(cell, [founder])
        .build()
    )
"""
_PARAMETERS: dict[str, JSONValue] = {
    "initial_length": 3.95,
    "division_length": 4.0,
}


def _targets() -> tuple[tuple[BackendKind, int], ...]:
    return tuple(
        (backend, device_index)
        for backend in BackendKind
        for device_index in range(backend_device_count(backend))
    )


def _document(path: Path) -> dict[str, Any]:
    return cast(dict[str, Any], json.loads(path.read_text(encoding="utf-8")))


_APPLICATION_TARGETS = _targets()


@pytest.mark.parametrize(
    ("backend", "device_index"),
    _APPLICATION_TARGETS,
    ids=[
        f"{backend.name.lower()}-{device_index}" for backend, device_index in _APPLICATION_TARGETS
    ],
)
def test_application_workflow(
    backend: BackendKind,
    device_index: int,
    tmp_path: Path,
) -> None:
    source = tmp_path / "model.py"
    source.write_text(_MODEL, encoding="utf-8")

    def build() -> tuple[Model, dict[str, JSONValue]]:
        return build_model(
            source, ModelContext(backend, device_index, seed=1729, parameters=_PARAMETERS)
        )

    uninterrupted_model, uninterrupted_provenance = build()
    uninterrupted = tmp_path / "uninterrupted.json"
    uninterrupted_model.run(
        steps=4, dt=0.25, output=uninterrupted, provenance=uninterrupted_provenance
    )
    assert uninterrupted_model.cell_count == 2

    split_model, split_provenance = build()
    midpoint = tmp_path / "midpoint.json"
    split_model.run(steps=2, dt=0.25, output=midpoint, provenance=split_provenance)
    resumed_model = Model.load(midpoint, Backend(backend, device_index))
    assert resumed_model.backend.kind == backend
    assert resumed_model.backend.device_index == device_index
    resumed = tmp_path / "resumed.json"
    resumed_model.run(steps=2, dt=0.25, output=resumed)

    actual = load_checkpoint_bundle(resumed)
    assert _document(resumed)["simulation"] == _document(uninterrupted)["simulation"]
    assert actual.controller == load_checkpoint_bundle(uninterrupted).controller
    assert actual.source_backend.kind == backend.name.lower()
    assert actual.source_backend.device_index == device_index

    live_checkpoint = tmp_path / "live.json"
    session = LiveSession(build, dt=0.25, checkpoint_output=live_checkpoint)
    initial, _ = session.frame_message(playing=False)
    session.step(2)
    stepped, _ = session.frame_message(playing=False)
    session.checkpoint()
    session.reset()
    reset, _ = session.frame_message(playing=False)
    initial_scene = cast(dict[str, Any], initial["scene"])
    stepped_scene = cast(dict[str, Any], stepped["scene"])
    reset_scene = cast(dict[str, Any], reset["scene"])
    assert initial_scene["frame"]["backend"]["kind"] == backend.name.lower()
    assert stepped_scene["frame"]["time"] == 0.5
    assert stepped_scene["frame"]["cells"] != initial_scene["frame"]["cells"]
    assert reset_scene["frame"] == initial_scene["frame"]
    live_controller = cast(dict[str, Any], load_checkpoint_bundle(live_checkpoint).controller)
    assert live_controller["kind"] == MODEL_CONTROLLER_KIND
    assert live_controller["completed_steps"] == 2
    assert _document(live_checkpoint)["simulation"] == _document(midpoint)["simulation"]

    dataset_path = tmp_path / "application.dataset"
    summary = export_dataset(
        [midpoint, resumed],
        dataset_path,
        backend=backend,
        device_index=device_index,
        include_contacts=True,
        include_external_contacts=True,
    )
    dataset = open_dataset(dataset_path)
    options = cast(dict[str, object], dataset.manifest["options"])
    assert dataset.verified
    assert options["backend"] == backend.name.lower()
    assert options["device_index"] == device_index
    assert options["contact_conformance"] == (
        "cpu_reference" if backend == BackendKind.CPU else "hardware_conformant"
    )
    assert summary.frame_count == 2
    assert summary.contact_rows > 0
    assert summary.external_contact_rows > 0
