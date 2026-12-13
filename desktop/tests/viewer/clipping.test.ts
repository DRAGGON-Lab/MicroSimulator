import { Box3, PerspectiveCamera, Vector3 } from "three";
import { expect, it } from "vitest";

import { updateClipping } from "../../src/viewer/clipping.ts";

it("keeps both edges in depth range after growth, zoom and orbit without refitting", () => {
  const camera = new PerspectiveCamera(42, 1, 0.01, 10000);
  camera.position.set(0, 0, 7);
  const bounds = new Box3(new Vector3(-2, -1, -1), new Vector3(2, 1, 1));
  updateClipping(camera, bounds);
  const initialFar = camera.far;
  bounds.set(new Vector3(-120, -120, -1), new Vector3(120, 120, 1));
  for (const position of [new Vector3(0, 0, 500), new Vector3(0, -400, 300)]) {
    camera.position.copy(position);
    camera.lookAt(0, 0, 0);
    camera.updateMatrixWorld();
    const orientation = camera.quaternion.clone();
    updateClipping(camera, bounds);
    expect(camera.far).toBeGreaterThan(initialFar);
    expect(camera.position).toEqual(position);
    expect(camera.quaternion.equals(orientation)).toBe(true);
    for (const corner of [bounds.min, bounds.max]) {
      const depth = corner.clone().project(camera).z;
      expect(depth).toBeGreaterThan(-1);
      expect(depth).toBeLessThan(1);
    }
  }
});

it("restores a close near plane when zooming into the colony", () => {
  const bounds = new Box3(
    new Vector3(-100, -100, -1),
    new Vector3(100, 100, 1),
  );
  const camera = new PerspectiveCamera();
  camera.position.z = 500;
  updateClipping(camera, bounds);
  expect(camera.near).toBeGreaterThan(1);
  camera.position.z = 0;
  updateClipping(camera, bounds);
  expect(camera.near).toBeGreaterThan(0);
  expect(camera.near).toBeLessThan(0.01);
});
