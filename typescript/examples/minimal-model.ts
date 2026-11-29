// A minimal model: one strain that grows at a constant rate and divides.

import { cell, model, strain, type ModelBuilder } from "../src/index.ts";
import { between, seeded } from "./placement.ts";

export interface MinimalModelOptions {
  seed?: number;
  // The length a cell divides at.
  divisionLength?: number;
  // The founder's length.
  initialLength?: number;
}

export function build({
  seed = 0,
  divisionLength = 4,
  initialLength = 3,
}: MinimalModelOptions = {}): ModelBuilder {
  // The founder's place is drawn once, from the seed.
  const x = between(seeded(seed), -0.05, 0.05);
  // A small turn of each daughter's axis keeps the colony from growing as
  // one perfectly straight line.
  const grower = strain("cell")
    .grows(0.2)
    .dividesWhen(cell.length.atLeast(divisionLength), "XY");
  return model("minimal model").inoculate(grower, [
    { position: [x, 0, 0], length: initialLength },
  ]);
}
