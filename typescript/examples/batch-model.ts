// One growing cell, with no mechanics.

import { model, strain, type ModelBuilder } from "../src/index.ts";
import { between, seeded } from "./placement.ts";

export interface BatchModelOptions {
  seed?: number;
  // The founder's length.
  initialLength?: number;
  // The cell's elongation rate.
  growthRate?: number;
}

export function build({
  seed = 0,
  initialLength = 4,
  growthRate = 0.2,
}: BatchModelOptions = {}): ModelBuilder {
  // The founder's place is drawn once, from the seed.
  const x = between(seeded(seed), -0.1, 0.1);
  return model("batch model")
    .inoculate(strain("cell").grows(growthRate), [
      { position: [x, 0, 0], length: initialLength },
    ])
    .withoutMechanics();
}
