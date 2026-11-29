// Two intracellular reporters and two extracellular signals, each with a
// name. A species and a signal are declared by name, and a checkpoint of the
// model records those names as the labels of its channels.

import {
  chamber,
  model,
  signal,
  species,
  strain,
  type ModelBuilder,
} from "../src/index.ts";

export function build(): ModelBuilder {
  const green = species("Green reporter");
  const red = species("Red reporter");
  const nutrient = signal("Nutrient");
  const cue = signal("Extracellular cue");

  const reporter = strain("cell")
    .startingWith(green, 0.25)
    .startingWith(red, 0.75);
  const medium = chamber({ lattice: { origin: [0, 0, 0], shape: [4, 4, 1] } })
    .carrying(nutrient, { diffusion: 0.1, initial: 0.25 })
    .carrying(cue, { diffusion: 0.2, initial: 0.75 });
  return model("named channels")
    .inside(medium)
    .inoculate(reporter, [{ length: 2 }])
    .withoutMechanics();
}
