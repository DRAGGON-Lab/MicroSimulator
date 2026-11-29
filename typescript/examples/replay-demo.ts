// A short deterministic recording of growth, division, and removal.
//
// One cell grows, divides once it is longer than 4.2, and the daughter on the
// low-x side then leaves the model. At a time step of 0.2 the division
// happens on the second step and the removal on the third, so five steps
// record every kind of event a replay shows.

import {
  cell,
  model,
  species,
  strain,
  type ModelBuilder,
} from "../src/index.ts";

export function build(): ModelBuilder {
  const reporter = species("Reporter");
  const grower = strain("cell")
    .grows(0.5)
    .dividesWhen(cell.length.greaterThan(4.2))
    // The founder sits at the origin, so its daughters lie either side of it
    // along x and only the lower one is past this line.
    .diesWhen(cell.x.lessThan(-1))
    .startingWith(reporter, 0.25);
  return model("replay demo")
    .inoculate(grower, [{ length: 4 }])
    .withoutMechanics();
}
