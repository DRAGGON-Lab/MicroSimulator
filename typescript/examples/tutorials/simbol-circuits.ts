// Six BioBrick circuit examples.

import {
  cell,
  chamber,
  Expr,
  model,
  signal,
  species,
  strain,
  uniform,
  type Environment,
  type ExprLike,
  type ModelBuilder,
  type Species,
  type Strain,
} from "../../src/index.ts";

export type Circuit =
  "bba_0001" | "bba_0002" | "bba_0003" | "bba_0004" | "bba_0005" | "bba_i5200";

export interface CircuitOptions {
  // What circuits 2, 4, and 5 are induced with.
  inducerConcentration?: number;
  // What circuit 3 makes its signal from.
  precursorConcentration?: number;
}

const n = Expr.of;

// The fraction of a promoter's full rate that a repressor leaves it.
function repression(repressor: Expr): Expr {
  return n(16).over(n(16).plus(repressor.toThe(4)));
}

// The fraction of a repressor that an inducer leaves active.
function activityFraction(inducer: number): number {
  return 16 / (16 + inducer ** 4);
}

function levels(
  grower: Strain,
  held: ReadonlyArray<readonly [Species, number]>,
): Strain {
  for (const [protein, level] of held) {
    grower.startingWith(protein, level);
  }
  return grower;
}

// A rate of making less a first-order loss.
function turnover(made: ExprLike, loss: number, protein: Species): Expr {
  return Expr.of(made).minus(n(loss).times(protein));
}

// Adds one of the circuits that needs no signal to a strain.
function express(
  grower: Strain,
  circuit: Exclude<Circuit, "bba_0003">,
  inducer: number | undefined,
): Strain {
  const gfp = species("GFP");
  const rfp = species("RFP");
  const tetr = species("TetR");
  const laci = species("LacI");
  const ci = species("cI");
  switch (circuit) {
    case "bba_0001":
      return levels(grower, [[gfp, 1]]).expresses(gfp, turnover(1, 0.05, gfp));
    case "bba_0002": {
      const activeTetr = tetr.times(activityFraction(inducer ?? 0));
      return levels(grower, [
        [rfp, 2],
        [tetr, 1],
      ])
        .expresses(rfp, turnover(repression(activeTetr), 0.05, rfp))
        .expresses(tetr, turnover(1, 0.05, tetr));
    }
    case "bba_0004": {
      const activeLaci = laci.times(activityFraction(inducer ?? 1));
      return levels(grower, [
        [laci, 0],
        [gfp, 0],
      ])
        .expresses(laci, turnover(2, 0.1, laci))
        .expresses(gfp, turnover(n(2).times(repression(activeLaci)), 0.1, gfp));
    }
    case "bba_0005": {
      const activeTetr = tetr.times(activityFraction(inducer ?? 1));
      // One promoter, repressed by both cI and LacI, drives GFP and LacI.
      const promoter = repression(ci).times(repression(laci));
      return levels(grower, [
        [tetr, 1],
        [gfp, 0],
        [ci, 0],
        [laci, 0],
      ])
        .expresses(tetr, turnover(2, 0.1, tetr))
        .expresses(gfp, turnover(n(2).times(promoter), 0.1, gfp))
        .expresses(ci, turnover(n(2).times(repression(activeTetr)), 0.1, ci))
        .expresses(laci, turnover(n(2).times(promoter), 0.1, laci));
    }
    case "bba_i5200":
      return levels(grower, [
        [ci, 1],
        [gfp, 0],
        [laci, 0],
        [tetr, 0],
      ])
        .expresses(ci, turnover(n(2).times(repression(tetr)), 0.1, ci))
        .expresses(gfp, turnover(n(2).times(repression(laci)), 0.1, gfp))
        .expresses(laci, turnover(n(2).times(repression(ci)), 0.1, laci))
        .expresses(tetr, turnover(n(2).times(repression(laci)), 0.1, tetr));
  }
}

// Adds circuit 3 to a strain, and returns the medium its signal crosses.
function signaling(grower: Strain, precursor: number): Environment {
  const luxr = species("LuxR");
  const gfp = species("GFP");
  const luxi = species("LuxI");
  const complex = species("complex");
  const ahl = signal("AHL");
  const signalFourth = ahl.toThe(4);
  const activation = signalFourth.over(n(16).plus(signalFourth));
  // The amount leaving a cell per unit time, across its whole surface.
  const release = n(0.1).times(complex.minus(ahl)).times(cell.surfaceArea);
  const synthesis = n(0.1).times(luxr.plus(luxi)).times(precursor);
  levels(grower, [
    [luxr, 0],
    [gfp, 0],
    [luxi, 0],
    [complex, 0],
  ])
    .expresses(luxr, turnover(2, 0.1, luxr))
    .expresses(gfp, turnover(n(2).times(activation), 0.1, gfp))
    .expresses(luxi, turnover(2, 0.1, luxi))
    .expresses(
      complex,
      turnover(synthesis, 0.1, complex).minus(release.over(cell.volume)),
    )
    .secretes(ahl, release);
  return chamber({
    lattice: { origin: [-40, -40, -1], shape: [80, 80, 3], spacing: [1, 1, 1] },
  })
    .carrying(ahl, { diffusion: 0.01 })
    .integrating("CrankNicolson")
    .solving({ absoluteTolerance: 1e-12 });
}

export function build(
  circuit: Circuit = "bba_0001",
  options: CircuitOptions = {},
): ModelBuilder {
  // Every cell divides at very nearly the same length, so the colony's
  // divisions stay in step.
  const grower = strain("cell")
    .withRadius(0.5)
    .grows(1)
    .dividesAt(uniform(3.5, 3.505), "XY");
  const builder = model(`simbol ${circuit}`);
  if (circuit === "bba_0003") {
    builder.inside(signaling(grower, options.precursorConcentration ?? 5));
  } else {
    express(grower, circuit, options.inducerConcentration);
  }
  return builder.inoculate(grower, [{ length: 3 }]);
}
