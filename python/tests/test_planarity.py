"""Shared native-backend regressions for the documented three-dimensional contract."""

from __future__ import annotations

import math
import runpy
from itertools import pairwise
from pathlib import Path

import pytest
from engine import simulation_of
from microsimulator import (
    Backend,
    BackendKind,
    Founder,
    Mechanics,
    Model,
    ModelContext,
    Strain,
    backend_available,
    build_model,
    dumps_scene,
)

ROOT = Path(__file__).resolve().parents[2]
DIAGNOSTIC = runpy.run_path(str(ROOT / "scripts" / "diagnose_planarity.py"))


@pytest.mark.parametrize("backend", list(BackendKind))
def test_three_dimensional_diagnostic_fixtures(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend} runtime unavailable; no fallback")
    results = DIAGNOSTIC["fixtures"](backend, 17, 0.02)
    for name in ("separated_planar", "planar_division"):
        assert results[name]["first_out_of_plane"] is None
        assert all(
            stage["max_center_displacement_from_plane"] < 1e-6 for stage in results[name]["stages"]
        )
        assert all(stage["max_direction_z"] < 1e-6 for stage in results[name]["stages"])
    for name in ("crossing", "coincident_parallel"):
        result = results[name]
        # Centerlines that meet do not push on each other, in any direction.
        assert result["first_out_of_plane"] is None
        overlaps = result["overlap_by_step"]
        assert all(math.isclose(overlap, 1.0, abs_tol=1e-6) for overlap in overlaps)
    for name in ("planar_division", "inherited_tilt"):
        stages = results[name]["stages"]
        assert [stage["stage"] for stage in stages] == ["initialization", "model_step"]
        assert (stages[1]["divisions"], stages[1]["removals"], stages[1]["transitions"]) == (
            1,
            0,
            0,
        )
        assert stages[1]["flow_resolved"] is False
        assert stages[1]["cells"] == 2
    inherited = results["inherited_tilt"]
    assert inherited["first_out_of_plane"]["stage"] == "initialization"
    division = inherited["stages"][1]
    # Each daughter sits along the tilted axis of its parent, and the XY jitter
    # turns that axis without lifting it further out of the plane.
    assert division["max_center_displacement_from_plane"] > 0.2
    assert division["max_stage_center_change_z"] > 0.2
    assert 1e-6 < division["max_stage_direction_change_z"] < 1e-3
    confined = results["finite_height_constraints"]
    penetrations = confined["wall_penetration_by_step"]
    assert math.isclose(penetrations[0], 0.3, abs_tol=1e-6)
    assert all(after < before for before, after in pairwise(penetrations))
    assert penetrations[-1] <= 2e-3
    final = confined["final_geometry"][0]
    axial_z_extent = abs(final["direction"][2]) * final["length"] / 2 + final["radius"]
    assert final["center"][2] + axial_z_extent <= 1 + 2e-3
    assert final["center"][2] > 0.49  # walls permit nonzero Z; they do not impose z=0
    flow = results["vertical_flow"]
    assert flow["first_out_of_plane"]["stage"] == "flow_drift"
    assert math.isclose(flow["final_geometry"][0]["center"][2], 1.004, abs_tol=1e-6)


@pytest.mark.parametrize("apart", [0.0, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 0.1])
@pytest.mark.parametrize("backend", list(BackendKind))
def test_founders_that_cross_take_a_step(backend: BackendKind, apart: float) -> None:
    if not backend_available(backend):
        pytest.skip(f"{backend} runtime unavailable; no fallback")
    founders = [
        Founder(position=(0.0, 0.0, 2.0), direction=(1.0, 0.0, 0.0), length=3.0),
        Founder(position=(0.0, 0.0, 2.0 + apart), direction=(0.6, 0.8, 0.0), length=3.0),
    ]
    model = (
        Model.builder("crossing founders")
        .on(Backend(backend, 0))
        .inoculate(Strain("cell").grows(1.0), founders)
        .mechanics(Mechanics())
        .build()
    )
    for _ in range(5):
        model.step(0.02)
    first, second = model.positions()
    # The push never brings the centerlines closer.
    assert second[2] - first[2] >= apart - 1e-6


def test_tracing_a_model_does_not_change_its_run() -> None:
    model_path = ROOT / "examples/tutorials/biophysics.py"
    context = ModelContext(BackendKind.CPU, 0, seed=17, parameters={"scenario": "two_types"})
    traced, _ = build_model(model_path, context)
    normal, _ = build_model(model_path, context)
    trace = DIAGNOSTIC["Trace"](simulation_of(traced), plane_z=0.5)
    for _ in range(30):
        trace.step_model(traced, 0.02)
    normal.run(steps=30, dt=0.02)
    assert dumps_scene(traced) == dumps_scene(normal)
    assert traced.cell_count > len(trace.initial["cells"])

    steps = [stage for stage in trace.events if stage["stage"] == "model_step"]
    assert len(steps) == 30
    assert sum(stage["divisions"] for stage in steps) == traced.cell_count - len(
        trace.initial["cells"]
    )
    assert steps[-1]["cells"] == traced.cell_count
    report = trace.report()
    assert report["first_out_of_plane"] is None
    assert len(report["final_geometry"]) == traced.cell_count
    assert "constraints" in report
