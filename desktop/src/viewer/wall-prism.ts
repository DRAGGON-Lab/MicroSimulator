import { Box3, BufferGeometry, Vector2, Vector3 } from "three";

import type { ScenePlaneConstraint } from "./scene.ts";

interface Wall {
  normal: Vector2;
  offset: number;
}

export interface WallPrism {
  bounds: Box3;
  corners: Vector2[];
  closed: boolean;
}

// Clip each vertical wall's line against the other inward half-planes.
// A surviving ray means the footprint is unbounded. In that case the
// viewer still needs its ordinary finite patches for infinite planes.
function footprint(walls: Wall[]): Vector2[] | null {
  const corners: Vector2[] = [];
  for (const wall of walls) {
    const origin = wall.normal.clone().multiplyScalar(wall.offset);
    const along = new Vector2(wall.normal.y, -wall.normal.x);
    let low = -Infinity;
    let high = Infinity;
    for (const { normal, offset } of walls) {
      const slope = along.dot(normal);
      const gap = offset - origin.dot(normal);
      if (Math.abs(slope) < 1e-12) {
        if (gap > 1e-9) {
          high = -Infinity;
          break;
        }
      } else if (slope > 0) low = Math.max(low, gap / slope);
      else high = Math.min(high, gap / slope);
    }
    if (high <= low) continue;
    if (!Number.isFinite(low) || !Number.isFinite(high)) return null;
    const corner = origin.addScaledVector(along, low);
    if (!corners.some((other) => other.distanceToSquared(corner) < 1e-18))
      corners.push(corner);
  }
  if (corners.length < 3) return null;
  const center = new Vector2();
  for (const corner of corners) center.add(corner);
  center.divideScalar(corners.length);
  const angle = (p: Vector2) => Math.atan2(p.y - center.y, p.x - center.x);
  return corners.sort((a, b) => angle(a) - angle(b));
}

export function wallPrism(
  planes: readonly ScenePlaneConstraint[],
  colonyTop: number,
): WallPrism | null {
  const walls: Wall[] = [];
  let floor = -Infinity;
  let ceiling = Infinity;
  for (const {
    point,
    inwardNormal: [x, y, z],
  } of planes) {
    if (z === 0) {
      const normal = new Vector2(x, y).normalize();
      walls.push({ normal, offset: normal.x * point[0] + normal.y * point[1] });
    } else if (x || y)
      return null; // A sloping plane has no constant footprint.
    else if (z > 0) floor = Math.max(floor, point[2]);
    else ceiling = Math.min(ceiling, point[2]);
  }
  if (!Number.isFinite(floor) || ceiling <= floor) return null;
  const corners = footprint(walls);
  if (!corners) return null;
  const bounds = new Box3().setFromPoints(
    corners.map((p) => new Vector3(p.x, p.y, floor)),
  );
  const size = bounds.getSize(new Vector3());
  const span = Math.min(size.x, size.y);
  const closed = Number.isFinite(ceiling);
  bounds.max.z = closed
    ? ceiling
    : Math.max(floor + span / 4, colonyTop + span / 20);
  return { bounds, corners, closed };
}

// Triangulate the convex floor and each wall once, even if the model
// declared redundant planes. An open chamber gets no artificial lid.
export function wallGeometry({
  corners,
  bounds,
  closed,
}: WallPrism): BufferGeometry {
  const bottom = corners.map((p) => new Vector3(p.x, p.y, bounds.min.z));
  const top = corners.map((p) => new Vector3(p.x, p.y, bounds.max.z));
  const triangles: Vector3[] = [];
  for (let i = 0; i < corners.length; ++i) {
    const j = (i + 1) % corners.length;
    triangles.push(
      bottom[i]!,
      bottom[j]!,
      top[j]!,
      bottom[i]!,
      top[j]!,
      top[i]!,
    );
    if (i > 0 && j > 0) {
      triangles.push(bottom[0]!, bottom[j]!, bottom[i]!);
      if (closed) triangles.push(top[0]!, top[i]!, top[j]!);
    }
  }
  const geometry = new BufferGeometry().setFromPoints(triangles);
  geometry.computeVertexNormals();
  return geometry;
}
