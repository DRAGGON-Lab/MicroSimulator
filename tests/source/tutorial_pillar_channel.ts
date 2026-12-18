import {
  abs,
  cell,
  chamber,
  growthYield,
  model,
  monod,
  signal,
  strain,
  uniform,
} from "@microsimulator/model";

export function build() {
  const nutrient = signal("nutrient");
  const biofilm = strain("biofilm")
    .grows(monod(nutrient, { rate: 1, half: 5 }))
    .consumes(nutrient, growthYield(0.5))
    .dividesAt(uniform(3.2, 3.8))
    .anchoring();
  const device = chamber({
    boxes: [{ halfExtents: [40, 120, 3], allowedRegion: "Inside" }],
    cylinders: [
      { center: [-20, -60, 0], radius: 10, halfHeight: 4 },
      { center: [20, -60, 0], radius: 10, halfHeight: 4 },
      { radius: 10, halfHeight: 4 },
      { center: [-20, 60, 0], radius: 10, halfHeight: 4 },
      { center: [20, 60, 0], radius: 10, halfHeight: 4 },
    ],
    lattice: { origin: [-42, -118, -4.5], shape: [22, 60, 4], spacing: [4, 4, 3] },
    wallsBlockSignals: true,
    ports: [{ speed: 20 }, { side: "YUpper" }],
  })
    .carrying(nutrient, { diffusion: 40, inlet: 10, initial: 10 })
    .removingCellsWhere(abs(cell.y).greaterThan(110));
  return model("pillar channel")
    .inside(device)
    .inoculate(biofilm, [
      { position: [-20, -46, 0], direction: [0, 1, 0], fixed: true },
      { position: [20, -46, 0], direction: [0, 1, 0], fixed: true },
      { position: [0, 14, 0], direction: [0, 1, 0], fixed: true },
    ])
    .resolvingFlowEvery(100);
}
