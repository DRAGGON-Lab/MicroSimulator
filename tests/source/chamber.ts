import {
  cell,
  chamber,
  model,
  signal,
  strain,
} from "@microsimulator/model";

export function build() {
  const cell_ = strain("cell")
    .grows(0.4)
    .dividesWhen(cell.volume.greaterThan(3));
  const waste = signal("waste");
  const device = chamber({
    planes: [
      { point: [0, 0, 0], inwardNormal: [0, 0, 1] },
      { point: [0, 0, 1.2], inwardNormal: [0, 0, -1], coefficient: 0.5 },
    ],
    spheres: [{ center: [0, 0, 0.5], radius: 25, allowedRegion: "Inside" }],
    boxes: [{ center: [8, 0, 0.5], halfExtents: [1, 4, 1] }],
    cylinders: [{ center: [-8, 0, 0.5], radius: 2, halfHeight: 1 }],
    lattice: { origin: [-16, -16, 0], shape: [16, 16, 1], spacing: [2, 2, 1.2] },
    wallsBlockSignals: true,
  })
    .carrying(waste, { diffusion: 50 });
  return model("walled-chamber")
    .inside(device)
    .inoculate(cell_, [{ position: [0, 0, 0.5] }])
    .withoutMechanics();
}
