// Intracellular-dynamics teaching models.

import {
  Expr,
  model,
  species,
  strain,
  uniform,
  type ModelBuilder,
  type Strain,
} from "../../src/index.ts";

import { midplane, monolayer } from "./monolayer.ts";

export type Scenario =
  | "constitutive"
  | "unit_rate_constitutive"
  | "dilution"
  | "derepression"
  | "oscillator";

const n = Expr.of;

function growthRate(scenario: Scenario): number {
  return scenario === "oscillator" ? 0.6 : scenario === "constitutive" ? 1 : 2;
}

// Adds the scenario's species to a strain. Growth dilutes each of them.
function circuit(grower: Strain, scenario: Scenario): Strain {
  switch (scenario) {
    case "constitutive":
      return grower.expresses(species("protein"), 2);
    case "unit_rate_constitutive":
      return grower.expresses(species("protein"), 1);
    case "dilution":
      // Nothing makes the protein, so growth alone thins what the founder
      // holds.
      return grower.startingWith(species("protein"), 10);
    case "derepression": {
      // The repressor is not made either, and the reporter switches on as
      // growth dilutes it away.
      const repressor = species("repressor");
      return grower
        .startingWith(repressor, 10)
        .expresses(
          species("reporter"),
          n(4).over(n(4).plus(repressor.times(repressor))),
        );
    }
    case "oscillator": {
      const activator = species("activator");
      const inhibitor = species("inhibitor");
      const activatorSquared = activator.times(activator);
      const drive = n(2).times(n(1).plus(activatorSquared));
      return grower
        .expresses(
          activator,
          drive
            .over(n(1).plus(activatorSquared).plus(inhibitor.times(inhibitor)))
            .minus(activator),
        )
        .expresses(
          inhibitor,
          drive.over(n(1).plus(activatorSquared)).minus(inhibitor),
        );
    }
  }
}

export function build(scenario: Scenario = "constitutive"): ModelBuilder {
  const division =
    scenario === "constitutive" || scenario === "oscillator"
      ? uniform(3.0, 3.5)
      : uniform(2.5, 3.0);
  const grower = strain("cell")
    .withRadius(0.5)
    .grows(growthRate(scenario))
    .dividesAt(division, "XY");
  return monolayer(model(`gene expression ${scenario}`)).inoculate(
    circuit(grower, scenario),
    [{ position: [0, 0, midplane], length: 3.5 }],
  );
}
