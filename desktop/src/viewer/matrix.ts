import {
  Box3,
  Color,
  Group,
  InstancedMesh,
  Matrix4,
  MeshBasicMaterial,
  MeshStandardMaterial,
  PlaneGeometry,
  SphereGeometry,
  Vector3,
} from "three";
import { capsuleGeometries, CapsuleTransform } from "./capsule.ts";
import type { SceneFrame, SceneSignalGrid } from "./scene.ts";

export const matrixColors = {
  coating: "#19c7ab",
  film: "#ffb32b",
  free: "#b383ff",
  attached: "#f04b85",
};

export interface MatrixDisplay {
  signal: number | null;
  coating: boolean;
  film: boolean;
  free: boolean;
  attached: boolean;
}

export const defaultMatrixDisplay: MatrixDisplay = {
  signal: null,
  coating: true,
  film: true,
  free: true,
  attached: true,
};

export function selectedMatrix(frame: SceneFrame, display: MatrixDisplay) {
  return (
    frame.matrix?.find((layer) => layer.signal === display.signal) ??
    frame.matrix?.[0]
  );
}

// Face keys use the signal grid's z-fastest ordering. Its origin is a site centre.
export function wallPatch(grid: SceneSignalGrid, face: number) {
  const site = Math.floor(face / 6);
  const axis = Math.floor((face % 6) / 2);
  // Wind both triangles towards the fluid so the near wall is transparent.
  const inward = face % 2 === 0 ? 1 : -1;
  const [, ny, nz] = grid.shape;
  const center = new Vector3(
    Math.floor(site / (ny * nz)),
    Math.floor(site / nz) % ny,
    site % nz,
  );
  center.setComponent(axis, center.getComponent(axis) - inward * 0.5);
  center
    .multiply(new Vector3(...grid.spacing))
    .add(new Vector3(...grid.origin));
  const u = (axis + 1) % 3,
    v = (axis + 2) % 3;
  const width = grid.spacing[u]!,
    height = grid.spacing[v]!;
  const transform = new Matrix4()
    .makeBasis(
      new Vector3().setComponent(u, inward * width),
      new Vector3().setComponent(v, height),
      new Vector3().setComponent(axis, inward),
    )
    .setPosition(center);
  return transform;
}

export function drawMatrix(
  group: Group,
  frame: SceneFrame,
  display: MatrixDisplay,
): Box3 {
  const bounds = new Box3();
  const layer = selectedMatrix(frame, display);
  const grid = frame.signalGrid;
  if (!layer || !grid) return bounds;

  if (display.coating && layer.coatings.length) {
    const material = new MeshBasicMaterial({
      color: matrixColors.coating,
      transparent: true,
      opacity: 0.5,
      depthWrite: false,
    });
    const shells = capsuleGeometries().map(
      (geometry) =>
        new InstancedMesh(geometry, material, layer.coatings.length),
    );
    const transform = new CapsuleTransform();
    for (const [index, coat] of layer.coatings.entries()) {
      const cell = frame.cells[coat.slot]!;
      transform.update(cell, 1 + coat.thickness / cell.radius);
      shells.forEach((mesh, part) =>
        mesh.setMatrixAt(index, transform.matrices[part]!),
      );
      bounds.union(transform.bounds);
    }
    for (const mesh of shells) mesh.renderOrder = 3;
    group.add(...shells);
  }

  for (const kind of ["free", "attached"] as const) {
    if (!display[kind]) continue;
    const particles = layer.fragments.filter((p) =>
      kind === "attached" ? p.wallLinks > 0 : p.wallLinks === 0,
    );
    if (!particles.length) continue;
    const mesh = new InstancedMesh(
      new SphereGeometry(1, 16, 12),
      new MeshStandardMaterial({ color: matrixColors[kind] }),
      particles.length,
    );
    const transform = new Matrix4();
    for (const [index, p] of particles.entries()) {
      mesh.setMatrixAt(
        index,
        transform
          .makeScale(p.radius, p.radius, p.radius)
          .setPosition(...p.position),
      );
    }
    mesh.computeBoundingBox();
    bounds.union(mesh.boundingBox!);
    group.add(mesh);
  }

  if (display.film && layer.film.length) {
    let peak = 0;
    const [dx, dy, dz] = grid.spacing;
    const areas = [dy * dz, dx * dz, dx * dy];
    const density = (p: { face: number; amount: number }) =>
      p.amount / areas[Math.floor((p.face % 6) / 2)]!;
    for (const p of layer.film) peak = Math.max(peak, density(p));
    // Suppress numerical diffusion tails visually only. Totals include every face.
    const visible = layer.film.filter((p) => density(p) >= peak * 0.001);
    const film = new InstancedMesh(
      new PlaneGeometry(),
      new MeshBasicMaterial({
        transparent: true,
        opacity: 0.65,
        depthWrite: false,
        polygonOffset: true,
        polygonOffsetFactor: -1,
        polygonOffsetUnits: -1,
      }),
      visible.length,
    );
    const amber = new Color(matrixColors.film);
    for (const [index, p] of visible.entries()) {
      film.setMatrixAt(index, wallPatch(grid, p.face));
      film.setColorAt(
        index,
        new Color("#923810").lerp(amber, Math.sqrt(density(p) / peak)),
      );
    }
    film.renderOrder = 2;
    film.computeBoundingBox();
    bounds.union(film.boundingBox!);
    group.add(film);
  }
  return bounds;
}
