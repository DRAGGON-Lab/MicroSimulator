import type { Box3, PerspectiveCamera } from "three";

// A fit changes the pose. Clipping must also follow growth, panning and zoom
// between fits, including while the camera is moving through a transition.
export function updateClipping(camera: PerspectiveCamera, bounds: Box3): void {
  const { x, y, z } = camera.position;
  const { min, max } = bounds;
  const farthest = Math.hypot(
    Math.max(Math.abs(x - min.x), Math.abs(x - max.x)),
    Math.max(Math.abs(y - min.y), Math.abs(y - max.y)),
    Math.max(Math.abs(z - min.z), Math.abs(z - max.z)),
  );
  // Keep depth precision when viewing a large colony from a distance.
  // Leave room beyond the cells for the grid and the displayed wall planes.
  const near = Math.max(bounds.distanceToPoint(camera.position) / 100, 0.001);
  const far = Math.max(3 * farthest, 100);
  if (camera.near === near && camera.far === far) return;
  camera.near = near;
  camera.far = far;
  camera.updateProjectionMatrix();
}
