// A 1.25 µm gap leaves a 1 µm diameter rod room to tilt, but no room
// for a second layer. The viscosity and stall load are teaching values.
import { chamber, linearLoad, type ModelBuilder } from "../../src/index.ts";

const height = 1.25;
export const midplane = height / 2;

export function monolayer(builder: ModelBuilder): ModelBuilder {
  const device = chamber({
    planes: [
      { point: [0, 0, 0], inwardNormal: [0, 0, 1], coefficient: 1 },
      { point: [0, 0, height], inwardNormal: [0, 0, -1], coefficient: 1 },
    ],
  }).withFluid({ viscosity: 0.1 });
  return builder.inside(device).mechanics({ load: linearLoad(2) });
}
