"""Record a run of the microfluidic trap example for the website's home page.

The page plays the recording back on its stage, so what a visitor sees is what
the engine computed: every cell's place, length, and growth rate, and the flow
through the device's mid-plane.

Usage, from the repository root:

    uv run python website/scripts/record_trap.py

The recording is one file. It begins with the length of a JSON header as a
little-endian unsigned 32-bit integer, then the header, then the bytes the
header describes: every frame's cells, the flow when the run began, and the
flow at each later capture.

A cell is ten bytes: its place along and across the view, its angle, and its
identifier as 16-bit integers, then its cylinder's length and its growth rate
as bytes. The growth rate is stored between the least and the greatest of the
run. A flow is two signed bytes for each site of the slice. The header states
the scale of every quantized value.
"""

from __future__ import annotations

import argparse
import json
import math
import struct
from pathlib import Path

import microsimulator as ms
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples" / "microfluidic_trap.py"
OUTPUT = ROOT / "website" / "public" / "recordings" / "trap.bin"

TIME_STEP = 0.02
STEPS = 1200
# A frame of cells is kept every this many steps, and a flow every this many.
CELL_INTERVAL = 2
FLOW_INTERVAL = 10
LENGTH_SCALE = 10.0


def mid_plane_flow(grid: dict, payload: bytes, middle: float) -> np.ndarray:
    """The flow in the device's plane, at the centers of the sites of its mid-depth."""
    nx, ny, nz = grid["shape"]
    levels = grid["signal_count"] * nx * ny * nz
    faces = np.frombuffer(payload, dtype="<f4")[levels:]
    x_count = (nx + 1) * ny * nz
    y_count = nx * (ny + 1) * nz
    x_faces = faces[:x_count].reshape(nx + 1, ny, nz)
    y_faces = faces[x_count : x_count + y_count].reshape(nx, ny + 1, nz)
    # The planes of sites on either side of the fluid's mid-depth.
    height = grid["spacing"][2]
    depths = [
        index
        for index in range(nz)
        if abs(grid["origin"][2] + index * height - middle) < 0.75 * height
    ]
    u = (x_faces[:-1] + x_faces[1:])[:, :, depths].mean(axis=2) / 2
    v = (y_faces[:, :-1] + y_faces[:, 1:])[:, :, depths].mean(axis=2) / 2
    return np.stack([u, v], axis=-1).astype(np.float32)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--seed", type=int, default=42)
    arguments = parser.parse_args()

    kind = (
        ms.BackendKind.METAL if ms.backend_available(ms.BackendKind.METAL) else ms.BackendKind.CPU
    )
    model, _ = ms.build_model(EXAMPLE, ms.ModelContext(kind, 0, seed=arguments.seed))
    session = ms.Session(model.run_definition, time_step=TIME_STEP)

    header, payload = session.frame(velocity=True)
    first = json.loads(header)
    scene = first["scene"]
    grid = scene["signal_grid"]
    # The box cells are kept inside, whose center is the recording's origin.
    fluid = next(box for box in scene["constraints"]["boxes"] if box["allowed_region"] == "inside")
    x_middle, y_middle, z_middle = fluid["center"]
    reference = mid_plane_flow(grid, payload, z_middle)
    speed_scale = float(np.abs(reference).max()) * 3.0

    cells = bytearray()
    frames: list[dict[str, float | int]] = []
    flows: list[np.ndarray] = []
    growth_min = math.inf
    growth_max = 0.0
    recorded: list[list[dict]] = []
    for step in range(0, STEPS + 1):
        if step > 0:
            session.step(1)
        if step % CELL_INTERVAL and step % FLOW_INTERVAL:
            continue
        header, payload = session.frame(velocity=step % FLOW_INTERVAL == 0)
        scene_now = json.loads(header)["scene"]
        if step % FLOW_INTERVAL == 0:
            flows.append(mid_plane_flow(scene_now["signal_grid"], payload, z_middle))
        if step % CELL_INTERVAL == 0:
            now = scene_now["cells"]
            recorded.append(now)
            frames.append({"time": round(session.time, 4), "cells": len(now)})
            # A cell has no growth rate until the run has taken a step.
            if step > 0:
                growth_min = min([growth_min, *(cell["growth_rate"] for cell in now)])
            growth_max = max([growth_max, *(cell["growth_rate"] for cell in now)])

    # The view is the device's plane turned so that the channel runs across
    # it: along the view is the model's y, and across it is the model's x.
    position_scale = 400.0
    growth_span = max(growth_max - growth_min, 1e-9)
    for now in recorded:
        for cell in now:
            x, y, _ = cell["position"]
            dx, dy, _ = cell["direction"]
            cells += struct.pack(
                "<hhhHBB",
                round((y - y_middle) * position_scale),
                round((x - x_middle) * position_scale),
                round(math.atan2(dx, dy) / math.pi * 32767),
                int(cell["id"]) % 65536,
                min(255, round(cell["length"] * 255 / LENGTH_SCALE)),
                round(max(0.0, cell["growth_rate"] - growth_min) * 255 / growth_span),
            )

    def outline(box: dict) -> list[float]:
        (x, y, _), (half_x, half_y, _) = box["center"], box["half_extents"]
        return [y - y_middle, x - x_middle, half_y, half_x]

    def quantized(flow: np.ndarray) -> bytes:
        # Along the view first, then across it, as the cells are.
        turned = flow[:, :, ::-1]
        return np.clip(np.round(turned / speed_scale * 127), -127, 127).astype(np.int8).tobytes()

    document = {
        "source": "examples/microfluidic_trap.py",
        "seed": arguments.seed,
        "backend": scene["backend"]["kind"],
        "device": scene["backend"]["device"],
        "timeStep": TIME_STEP,
        "cellInterval": CELL_INTERVAL,
        "flowInterval": FLOW_INTERVAL,
        "positionScale": position_scale,
        "lengthScale": LENGTH_SCALE,
        "growthMin": round(growth_min, 4),
        "growthMax": round(growth_max, 4),
        "speedScale": round(speed_scale, 5),
        "radius": recorded[0][0]["radius"],
        # Boxes as [along, across, half along, half across]: the one cells are
        # kept inside, and the walls they are kept outside.
        "fluid": outline(fluid),
        "walls": [
            outline(box)
            for box in scene["constraints"]["boxes"]
            if box["allowed_region"] == "outside"
        ],
        # The slice of the flow: sites across the view by sites along it, the
        # center of the first site, and the distance between sites.
        "flow": {
            "across": grid["shape"][0],
            "along": grid["shape"][1],
            "origin": [grid["origin"][1] - y_middle, grid["origin"][0] - x_middle],
            "spacing": [grid["spacing"][1], grid["spacing"][0]],
            "count": len(flows),
        },
        "frames": frames,
    }
    text = json.dumps(document, separators=(",", ":")).encode()
    body = bytes(cells) + quantized(reference) + b"".join(quantized(flow) for flow in flows)
    arguments.output.parent.mkdir(parents=True, exist_ok=True)
    arguments.output.write_bytes(struct.pack("<I", len(text)) + text + body)
    print(
        f"{len(frames)} frames, {len(flows)} flows, {frames[-1]['cells']} cells at the end, "
        f"{arguments.output.stat().st_size / 1e6:.2f} MB, on {document['backend']}"
    )


if __name__ == "__main__":
    main()
