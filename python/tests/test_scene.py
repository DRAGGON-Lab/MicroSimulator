from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
from typing import Any

import pytest
import rfc8785
from engine import (
    CellInit,
    GridBoundaryKind,
    GridShape,
    SignalGridSpec,
    Simulation,
    dumps_simulation_scene,
)
from microsimulator import (
    MAX_SCENE_CHANNELS,
    SCENE_FORMAT,
    SCENE_VERSION,
    BackendKind,
    BoxConstraintInit,
    ConstraintRegion,
    CylinderConstraintInit,
    Founder,
    Model,
    PlaneConstraintInit,
    SceneError,
    Strain,
    Vec3,
    backend_available,
    dumps_scene,
    save_scene,
)


def _simulation(backend: BackendKind = BackendKind.CPU) -> Simulation:
    simulation = Simulation(backend, species_count=2)

    shape = GridShape()
    shape.x = 2
    shape.y = 2
    shape.z = 1
    grid = SignalGridSpec()
    grid.signal_count = 2
    grid.shape = shape
    grid.origin = Vec3(-1.0, -2.0, 0.5)
    grid.spacing = Vec3(0.5, 0.75, 1.25)
    grid.diffusion = [0.0, 0.0]
    grid.x_lower.kind = GridBoundaryKind.FIXED
    grid.x_lower.values = [0.25, 0.5]
    simulation.configure_signal_grid(grid, [float(index) for index in range(8)])

    first = CellInit()
    first.position = Vec3(1.25, -2.5, 0.75)
    first.direction = Vec3(2.0, 1.0, 0.0)
    first.length = 4.5
    first.radius = 0.4
    first.growth_rate = 0.0
    first.cell_type = 7
    first.fixed = True
    first.species = [3.0, -0.25]
    parent = simulation.add_cell(first)

    second = CellInit()
    second.position = Vec3(-1.0, 2.0, 3.0)
    second.length = 2.0
    second.radius = 0.25
    second.growth_rate = 0.0
    second.cell_type = -4
    second.species = [1.0, 2.0]
    simulation.add_cell(second)

    plane = PlaneConstraintInit()
    plane.point = Vec3(0.0, 0.0, -1.0)
    plane.inward_normal = Vec3(0.0, 0.0, 2.0)
    assert simulation.add_plane_constraint(plane) == 1

    box = BoxConstraintInit()
    box.center = Vec3(4.0, -1.0, 0.5)
    box.half_extents = Vec3(1.5, 0.5, 2.0)
    box.allowed_region = ConstraintRegion.OUTSIDE
    assert simulation.add_box_constraint(box) == 2

    dish = CylinderConstraintInit()
    dish.center = Vec3(0.0, 0.0, 1.0)
    dish.radius = 6.0
    dish.half_height = 2.0
    dish.allowed_region = ConstraintRegion.INSIDE
    assert simulation.add_cylinder_constraint(dish) == 3

    simulation.divide(parent)
    simulation.step(0.125)
    return simulation


def _frame(backend: BackendKind = BackendKind.CPU) -> dict[str, Any]:
    frame: dict[str, Any] = json.loads(dumps_simulation_scene(_simulation(backend)))["frame"]
    return frame


def test_a_scene_is_backend_neutral_and_complete() -> None:
    reference = _frame()
    assert reference["time"] == 0.125
    assert reference["species_count"] == 2
    cells = reference["cells"]
    assert [cell["slot"] for cell in cells] == [0, 1, 2]
    assert [cell["id"] for cell in cells] == ["3", "2", "4"]
    assert [cell["parent_id"] for cell in cells] == ["1", None, "1"]
    assert cells[0]["fixed"]
    assert cells[0]["species"] == [3.0, -0.25]
    assert math.isclose(math.hypot(*cells[0]["direction"]), 1.0, abs_tol=1.0e-6)

    constraints = reference["constraints"]
    assert constraints["spheres"] == []
    (plane,) = constraints["planes"]
    assert plane["id"] == "1"
    assert plane["point"] == [0.0, 0.0, -1.0]
    assert math.isclose(plane["inward_normal"][2], 1.0, abs_tol=1.0e-6)
    assert constraints["boxes"] == [
        {
            "id": "2",
            "center": [4.0, -1.0, 0.5],
            "half_extents": [1.5, 0.5, 2.0],
            "allowed_region": "outside",
        }
    ]
    (cylinder,) = constraints["cylinders"]
    assert (cylinder["id"], cylinder["radius"]) == ("3", 6.0)
    assert cylinder["allowed_region"] == "inside"

    grid = reference["signal_grid"]
    assert grid["signal_count"] == 2
    assert grid["shape"] == [2, 2, 1]
    assert grid["origin"] == [-1.0, -2.0, 0.5]
    assert grid["spacing"] == [0.5, 0.75, 1.25]
    assert grid["boundaries"]["x_lower"] == {"kind": "fixed", "values": [0.25, 0.5]}
    assert grid["levels"] == [float(index) for index in range(8)]

    for backend in BackendKind:
        if backend is BackendKind.CPU or not backend_available(backend):
            continue
        assert {**_frame(backend), "backend": None} == {**reference, "backend": None}


def test_a_models_scene_carries_its_digest_and_saves_atomically(tmp_path: Path) -> None:
    model = Model.builder("colony").inoculate(Strain("cells"), [Founder()]).build()
    encoded = dumps_scene(model)
    document = json.loads(encoded)
    assert (document["format"], document["version"]) == (SCENE_FORMAT, SCENE_VERSION)
    digest = hashlib.sha256(rfc8785.dumps(document["frame"])).hexdigest()
    assert document["integrity"] == {"algorithm": "sha256", "frame": digest}
    path = tmp_path / "colony.scene.json"
    save_scene(model, path)
    save_scene(model, path)
    assert path.read_text() == encoded
    assert list(tmp_path.iterdir()) == [path]


@pytest.mark.parametrize("group", ["species", "signals"])
def test_capture_bounds_channel_counts(group: str) -> None:
    count = MAX_SCENE_CHANNELS + 1
    if group == "species":
        simulation = Simulation(species_count=count)
    else:
        simulation = Simulation()
        spec = SignalGridSpec()
        spec.signal_count = count
        spec.diffusion = [0.0] * count
        simulation.configure_signal_grid(spec, [0.0] * count)
    with pytest.raises(SceneError, match="scene presentation channel budget of 4096"):
        dumps_simulation_scene(simulation)
