import { Box3, Vector3 } from "three";

import type { ScenePlaneConstraint } from "./scene.ts";

// Only a floor and four opposing axis-aligned walls define this footprint.
// A lone plane or an oblique chamber keeps the general plane renderer.
export function openBoxBounds(
  planes: readonly ScenePlaneConstraint[],
  colonyTop: number,
): Box3 | null {
  if (planes.length !== 5) return null;
  const min = new Vector3(-Infinity, -Infinity, -Infinity);
  const max = new Vector3(Infinity, Infinity, Infinity);
  for (const { point, inwardNormal } of planes) {
    const [x, y, z] = inwardNormal;
    if (Number(x !== 0) + Number(y !== 0) + Number(z !== 0) !== 1 || z < 0)
      return null;
    const axis = x ? 0 : y ? 1 : 2;
    const corner = inwardNormal[axis] > 0 ? min : max;
    corner.setComponent(axis, point[axis]);
  }
  const width = max.x - min.x;
  const depth = max.y - min.y;
  if (!Number.isFinite(width + depth + min.z) || width <= 0 || depth <= 0)
    return null;
  // Start with low walls and keep a little headroom above the tallest cell.
  const span = Math.min(width, depth);
  max.z = Math.max(min.z + span / 4, colonyTop + span / 20);
  return new Box3(min, max);
}
