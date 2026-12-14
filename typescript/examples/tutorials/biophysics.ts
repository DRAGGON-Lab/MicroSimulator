// Biophysics and simple-growth teaching models.

import {
  chamber,
  isotropicTurn,
  model,
  strain,
  uniform,
  type Environment,
  type ModelBuilder,
  type Strain,
} from "../../src/index.ts";

export type Scenario =
  "basics" | "two_types" | "short_cells" | "competition" | "box";

const cellRadius = 0.5;
// The competing types of the `competition` scenario: the range each divides
// in and its elongation rate. Short cells grow fast and long cells slowly.
const competitors = [
  { division: [1.0, 1.5], growthRate: 2.0, x: 0 },
  { division: [2.0, 2.5], growthRate: 1.1, x: 6 },
  { division: [3.5, 4.0], growthRate: 0.8, x: -6 },
] as const;

function grower(
  name: string,
  growthRate: number,
  division: readonly [number, number],
): Strain {
  return strain(name)
    .withRadius(cellRadius)
    .grows(growthRate)
    .dividesAt(uniform(...division));
}

// A turn of at most 0.001 rad in any direction about the parent's axis,
// which lets daughters leave the plane their parent lies in.
const outOfPlane = () => isotropicTurn(uniform(-0.001, 0.001));

// A floor at z = 0 and four walls twenty apart, open above.
function openBox(): Environment {
  return chamber({
    planes: [
      { point: [0, 0, 0], inwardNormal: [0, 0, 1], coefficient: 1 },
      { point: [10, 0, 0], inwardNormal: [-1, 0, 0], coefficient: 1 },
      { point: [-10, 0, 0], inwardNormal: [1, 0, 0], coefficient: 1 },
      { point: [0, 10, 0], inwardNormal: [0, -1, 0], coefficient: 1 },
      { point: [0, -10, 0], inwardNormal: [0, 1, 0], coefficient: 1 },
    ],
  });
}

export function build(scenario: Scenario = "basics"): ModelBuilder {
  const builder = model(`biophysics ${scenario}`);
  switch (scenario) {
    case "two_types":
      // Two types that differ only in name, started twenty apart.
      [-10, 10].forEach((x, index) => {
        builder.inoculate(grower(`type ${index}`, 2, [2.5, 3.0]), [
          { position: [x, 0, 0], length: 3.5 },
        ]);
      });
      return builder;
    case "competition":
      competitors.forEach(({ division, growthRate, x }, index) => {
        builder.inoculate(grower(`type ${index}`, growthRate, division), [
          { position: [x, 0, 0], length: 2 },
        ]);
      });
      return builder;
    case "short_cells":
      // Cells that divide this short are nearly spheres, so their axes turn
      // in all three directions.
      return builder
        .divisionOrientation(outOfPlane())
        .inoculate(grower("cell", 2, [1.0, 1.5]), [{ length: 3.5 }]);
    case "box":
      // The founder rests on the floor, and the colony piles up inside the
      // walls once it has covered it.
      return builder
        .inside(openBox())
        .divisionOrientation(outOfPlane())
        .inoculate(grower("cell", 1, [3.0, 3.5]), [
          { position: [0, 0, 0.5], length: 3.5 },
        ]);
    case "basics":
      return builder.inoculate(grower("cell", 1, [3.5, 4.0]), [
        { length: 3.5 },
      ]);
  }
}
