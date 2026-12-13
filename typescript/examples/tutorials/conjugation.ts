// Contact-dependent plasmid conjugation.
//
// A recipient colony and a donor colony grow toward each other. Where they
// meet, a recipient that touches a cell carrying the plasmid may receive it
// and become a transconjugant, which passes the plasmid on in the same way.

import {
  model,
  normal,
  onContactWith,
  strain,
  surfaceColonyTurn,
  type ModelBuilder,
  type Strain,
} from "../../src/index.ts";

// A cell divides once it has grown by a length drawn for it at birth: 1.9 on
// average, and never less than 0.1.
function grower(name: string): Strain {
  return strain(name)
    .withRadius(0.4)
    .grows(1)
    .dividesAfterAdding(normal(1.9, 0.45).atLeast(0.1));
}

// `transferProbability` is the chance of transfer per step for each neighbor
// that carries the plasmid.
export function build(transferProbability = 0.1): ModelBuilder {
  const donor = grower("donor");
  const transconjugant = grower("transconjugant");
  const recipient = grower("recipient").becomes(
    transconjugant,
    onContactWith([donor, transconjugant], transferProbability),
  );
  return model("conjugation")
    .divisionOrientation(surfaceColonyTurn())
    .inoculate(recipient, [{ position: [-5, 0, 0], length: 1.9 }])
    .inoculate(donor, [{ position: [5, 0, 0], length: 1.9 }])
    .inoculate(transconjugant);
}
