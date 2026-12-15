import { expect, it } from "vitest";

import { wallPrism, wallGeometry } from "../../src/viewer/wall-prism.ts";
import type { ScenePlaneConstraint } from "../../src/viewer/scene.ts";

const planes: ScenePlaneConstraint[] = [
  { id: "1", point: [0, 0, 2], inwardNormal: [0, 0, 1], coefficient: 1 },
  { id: "2", point: [-8, 0, 0], inwardNormal: [1, 0, 0], coefficient: 1 },
  { id: "3", point: [12, 0, 0], inwardNormal: [-1, 0, 0], coefficient: 1 },
  { id: "4", point: [0, -15, 0], inwardNormal: [0, 1, 0], coefficient: 1 },
  { id: "5", point: [0, 25, 0], inwardNormal: [0, -1, 0], coefficient: 1 },
];

it("keeps the floor and footprint fixed as the colony rises", () => {
  for (const [top, height] of [
    [-Infinity, 7],
    [3, 7],
    [50, 51],
  ] as const) {
    const box = wallPrism(planes, top)?.bounds;
    expect(box?.min.toArray()).toEqual([-8, -15, 2]);
    expect(box?.max.toArray()).toEqual([12, 25, height]);
  }
});

it("leaves incomplete, inverted and oblique arrangements alone", () => {
  expect(wallPrism(planes.slice(1), 5)).toBeNull();
  for (const inwardNormal of [
    [0, 0, -1],
    [0, 1, 1],
    [1, 0, 0],
  ] as const) {
    expect(
      wallPrism([{ ...planes[0]!, inwardNormal }, ...planes.slice(1)], 5),
    ).toBeNull();
  }
});

it("clips angled walls and ignores redundant constraints in any order", () => {
  const diagonal: ScenePlaneConstraint = {
    id: "6",
    point: [12, 0, 0],
    inwardNormal: [-2, -2, 0],
    coefficient: 1,
  };
  const outside: ScenePlaneConstraint = {
    ...planes[1]!,
    id: "7",
    point: [-30, 0, 0],
  };
  const walls = [...planes, diagonal, outside, planes[1]!];
  for (const input of [walls, [...walls].reverse()]) {
    const prism = wallPrism(input, 100)!;
    expect(prism.corners).toHaveLength(4);
    expect(prism.bounds.max.y).toBeCloseTo(20);
    expect(prism.bounds.min.x).toBeCloseTo(-8);
    expect(prism.corners.every((p) => p.x + p.y <= 12.000001)).toBe(true);
    expect(wallGeometry(prism).getAttribute("position").count).toBe(30);
  }
});

it("uses the actual ceiling, even when a cell passes above it", () => {
  const roof: ScenePlaneConstraint = {
    id: "roof",
    point: [0, 0, 6],
    inwardNormal: [0, 0, -1],
    coefficient: 1,
  };
  const prism = wallPrism([...planes, roof], 200)!;
  expect(prism.bounds.max.z).toBe(6);
  expect(wallGeometry(prism).getAttribute("position").count).toBe(36);
  expect(wallPrism([...planes, { ...roof, point: [0, 0, 1] }], 10)).toBeNull();
  expect(wallPrism(planes.slice(0, -1), 10)).toBeNull();
});
