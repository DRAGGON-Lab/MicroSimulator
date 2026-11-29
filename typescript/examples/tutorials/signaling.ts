// Grid-signaling teaching models.

import {
  cell,
  chamber,
  Expr,
  model,
  signal,
  species,
  strain,
  uniform,
  type documents,
  type Environment,
  type ModelBuilder,
  type Species,
  type Strain,
} from "../../src/index.ts";

export type Scenario = "single_gene" | "communication" | "mutualism";

// A cell exchanges a chemical with the lattice site it sits in. The amount
// that crosses its membrane changes the cell's concentration as it would
// change the concentration of one site, whose volume this is.
const siteVolume = 64;
const spacing: documents.Vec3 = [4, 4, 4];
const diffusion = 10;

const n = Expr.of;

function divider(name: string, division: readonly [number, number]): Strain {
  return strain(name)
    .withRadius(0.5)
    .dividesAt(uniform(...division), "XY");
}

function transport(environment: Environment): Environment {
  return environment
    .integrating("CrankNicolson")
    .solving({ absoluteTolerance: 1e-12 });
}

// One signal that crosses the membrane of every cell in a strip between two
// walls along x, thirty-two apart.
function strip(builder: ModelBuilder, scenario: Scenario): ModelBuilder {
  const carried = signal("signal");
  const inside = species("signal inside");
  // The amount entering a cell per unit time, across its whole surface. It
  // is negative for a cell that holds more of the signal than the medium.
  const uptake = n(0.1).times(carried.minus(inside)).times(cell.surfaceArea);
  const channel = chamber({
    planes: [
      { point: [0, -16, 0], inwardNormal: [0, 1, 0], coefficient: 1 },
      { point: [0, 16, 0], inwardNormal: [0, -1, 0], coefficient: 1 },
    ],
    // Site centers reach one site past each wall, so that a cell pressed
    // against a wall still lies between two rows of sites.
    lattice: { origin: [-128, -18, -8], shape: [64, 10, 12], spacing },
  });
  builder.inside(transport(channel.carrying(carried, { diffusion })));
  if (scenario === "single_gene") {
    // Every cell makes the signal and loses it to the medium.
    const maker = divider("cell", [2.5, 3.0])
      .grows(2)
      .expresses(inside, n(1).plus(uptake.over(siteVolume)))
      .consumes(carried, uptake);
    return builder.inoculate(maker, [{ length: 3.5 }]);
  }
  // Senders make the signal; receivers take it up from the medium and answer
  // it with a reporter, half on where the signal inside them is 0.007.
  const sender = divider("sender", [2.5, 3.0])
    .grows(2)
    .expresses(inside, n(1).plus(uptake.over(siteVolume)))
    .expresses(species("sender marker"), 1)
    .consumes(carried, uptake);
  const insideSquared = inside.times(inside);
  const receiver = divider("receiver", [2.5, 3.0])
    .grows(2)
    .expresses(inside, uptake.over(siteVolume))
    .expresses(
      species("reporter"),
      insideSquared.over(n(5e-5).plus(insideSquared)),
    )
    .consumes(carried, uptake);
  return builder
    .inoculate(sender, [{ position: [-10, 0, 0], length: 3.5 }])
    .inoculate(receiver, [{ position: [10, 0, 0], length: 3.5 }]);
}

// Two strains, each of which grows on what the other makes.
function mutualism(builder: ModelBuilder): ModelBuilder {
  const alpha = signal("alpha");
  const beta = signal("beta");
  const alphaInside = species("alpha inside");
  const betaInside = species("beta inside");
  const alphaUptake = alpha.minus(alphaInside).times(cell.surfaceArea);
  const betaUptake = beta.minus(betaInside).times(cell.surfaceArea);
  builder.inside(
    transport(
      chamber({
        lattice: { origin: [-160, -160, -16], shape: [80, 80, 8], spacing },
      })
        .carrying(alpha, { diffusion })
        .carrying(beta, { diffusion }),
    ),
  );
  // A tenth of the full rate without the partner's product, and half of the
  // rest where its concentration in the cell is 0.1.
  const growth = (partner: Species) =>
    n(0.1).plus(n(0.9).times(partner).over(n(0.1).plus(partner)));
  const alphaMaker = divider("alpha maker", [3.5, 4.0])
    .grows(growth(betaInside))
    .expresses(alphaInside, n(1).plus(alphaUptake.over(siteVolume)))
    .expresses(betaInside, betaUptake.over(siteVolume))
    .consumes(alpha, alphaUptake)
    .consumes(beta, betaUptake);
  const betaMaker = divider("beta maker", [3.5, 4.0])
    .grows(growth(alphaInside))
    .expresses(alphaInside, alphaUptake.over(siteVolume))
    .expresses(betaInside, n(1).plus(betaUptake.over(siteVolume)))
    .consumes(alpha, alphaUptake)
    .consumes(beta, betaUptake);
  return builder
    .inoculate(alphaMaker, [{ position: [-3, 0, 0], length: 3.5 }])
    .inoculate(betaMaker, [{ position: [3, 0, 0], length: 3.5 }]);
}

export function build(scenario: Scenario = "single_gene"): ModelBuilder {
  const builder = model(`signaling ${scenario}`);
  return scenario === "mutualism"
    ? mutualism(builder)
    : strip(builder, scenario);
}
