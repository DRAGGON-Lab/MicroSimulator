import { describe, expect, it } from "vitest";

import { parseScene, SceneFormatError } from "../../src/viewer/scene.ts";

const PYTHON_SCENE = `{
  "format": "microsimulator-scene",
  "frame": {
    "backend": {
      "device": "host",
      "device_index": 0,
      "kind": "cpu",
      "name": "CPU reference",
      "native": false
    },
    "cells": [
      {
        "cell_type": -2,
        "direction": [
          1.0,
          0.0,
          0.0
        ],
        "fixed": false,
        "growth_rate": 0.125,
        "id": "9223372036854775815",
        "length": 4.0,
        "parent_id": "1",
        "position": [
          1.0,
          2.5,
          -3.0
        ],
        "radius": 0.5,
        "slot": 0,
        "species": [
          7.25
        ]
      }
    ],
    "channel_metadata": {
      "signals": [],
      "species": [
        null
      ]
    },
    "constraints": {
      "boxes": [
        {
          "allowed_region": "outside",
          "center": [
            4.0,
            -1.0,
            0.5
          ],
          "half_extents": [
            1.5,
            0.5,
            2.0
          ],
          "id": "3"
        }
      ],
      "cylinders": [
        {
          "allowed_region": "inside",
          "center": [
            0.0,
            0.0,
            1.0
          ],
          "half_height": 2.0,
          "id": "4",
          "radius": 6.0
        }
      ],
      "planes": [
        {
          "id": "2",
          "inward_normal": [
            0.0,
            0.0,
            1.0
          ],
          "point": [
            0.0,
            0.0,
            -1.0
          ]
        }
      ],
      "spheres": []
    },
    "signal_grid": null,
    "species_count": 1,
    "time": 1.0
  },
  "integrity": {
    "algorithm": "sha256",
    "frame": "c4d676b547552630b0a794fbd7c7d62aacf07f5bf3ea7c0c78bf75a57da3c288"
  },
  "producer": {
    "name": "microsimulator",
    "version": "0.1.0"
  },
  "version": 3
}`;

describe("scene reader", () => {
  it("verifies and reads a Python-authored RFC 8785 scene", async () => {
    const frame = await parseScene(PYTHON_SCENE);
    expect(frame.time).toBe(1);
    expect(frame.backend.kind).toBe("cpu");
    expect(frame.cells[0]?.id).toBe("9223372036854775815");
    expect(frame.cells[0]?.position).toEqual([1, 2.5, -3]);
    expect(frame.cells[0]?.species).toEqual([7.25]);
    expect(frame.constraints.planes[0]?.id).toBe("2");
    expect(frame.constraints.planes[0]?.inwardNormal).toEqual([0, 0, 1]);
    expect(frame.constraints.boxes[0]?.id).toBe("3");
    expect(frame.constraints.boxes[0]?.halfExtents).toEqual([1.5, 0.5, 2]);
    expect(frame.constraints.boxes[0]?.allowedRegion).toBe("outside");
    expect(frame.constraints.cylinders[0]?.id).toBe("4");
    expect(frame.constraints.cylinders[0]?.radius).toBe(6);
    expect(frame.constraints.cylinders[0]?.halfHeight).toBe(2);
    expect(frame.constraints.cylinders[0]?.allowedRegion).toBe("inside");
  });

  it("rejects a document that is not a MicroSimulator scene", async () => {
    const document = JSON.parse(PYTHON_SCENE) as { format: string };
    document.format = "another-scene";
    await expect(parseScene(JSON.stringify(document))).rejects.toThrow(
      "not a MicroSimulator scene",
    );
  });

  it("rejects a modified frame", async () => {
    const document = JSON.parse(PYTHON_SCENE) as { frame: { time: number } };
    document.frame.time = 2;
    await expect(parseScene(JSON.stringify(document))).rejects.toThrow(
      "frame digest does not match",
    );
  });

  it("rejects invalid documents explicitly", async () => {
    await expect(parseScene("")).rejects.toBeInstanceOf(SceneFormatError);
    await expect(parseScene("[]")).rejects.toThrow("not a MicroSimulator");
    await expect(parseScene("null")).rejects.toThrow("not a MicroSimulator");
    await expect(parseScene("{")).rejects.toThrow("not valid JSON");
  });
});
