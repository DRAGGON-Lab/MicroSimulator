from __future__ import annotations

import math
from pathlib import Path

import pytest
from microsimulator import GridFace
from microsimulator.design import DesignSceneError, load_design_scene, parse_design_scene

_TRAP_CHAMBER = Path(__file__).resolve().parent / "fixtures" / "design" / "trap_chamber.scene.json"


def test_the_design_tool_scene_gives_the_trap_chamber_window() -> None:
    scene = load_design_scene(_TRAP_CHAMBER)
    assert (scene.version, scene.design) == ("0.6.0", "trap_chamber_chip")
    assert {layer.name: layer.height for layer in scene.layers} == {"trench": 1.65, "flow": 10.0}
    trap = scene.instance("trap")
    assert trap.region == "trap_chamber" and trap.low is not None and trap.high is not None

    window = scene.window(trap.low, trap.high)
    assert window.size == (185.0, 300.0)
    assert set(window.boxes) == {
        ((0.0, 0.0, 0.0), (100.0, 300.0, 10.0)),
        ((100.0, 100.0, 0.0), (185.0, 200.0, 1.65)),
    }
    assert [(crossing.side, crossing.low, crossing.high) for crossing in window.crossings] == [
        (GridFace.Y_LOWER, 0.0, 100.0),
        (GridFace.Y_UPPER, 0.0, 100.0),
    ]

    (through,) = scene.flows_of("trap")
    assert math.isclose(through.flow_ul_min, 0.01)
    assert math.isclose(scene.fraction("nutrient", through.start), 1.0)
    with pytest.raises(DesignSceneError, match="places no region"):
        scene.instance("missing")
    with pytest.raises(DesignSceneError, match="not valid JSON"):
        parse_design_scene("{")
