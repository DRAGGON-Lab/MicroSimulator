import {
  cell,
  Expr,
  growthYield,
  max,
  model,
  monod,
  signal,
  species,
  strain,
  trapChannel,
  uniform,
} from "@microsimulator/model";

export function build() {
  const nutrient = signal("nutrient");
  const luxi = species("LuxI");
  const ahl = signal("AHL");
  const aiia = species("AiiA");
  const gfp = species("GFP");
  const clock = strain("clock")
    .withRadius(0.5)
    .grows(monod(nutrient, { rate: 1, half: 5 }))
    .expresses(
      luxi,
      Expr.of(25).times(Expr.of(0.02).plus(Expr.of(8).times(max(ahl, 0).toThe(3).over(Expr.of(64).plus(max(ahl, 0).toThe(3)))))).minus(Expr.of(30).times(max(luxi, 0))),
    )
    .expresses(
      aiia,
      Expr.of(25).times(Expr.of(0.02).plus(Expr.of(8).times(max(ahl, 0).toThe(3).over(Expr.of(64).plus(max(ahl, 0).toThe(3)))))).minus(Expr.of(7.5).times(max(aiia, 0))),
    )
    .expresses(
      gfp,
      Expr.of(25).times(Expr.of(0.02).plus(Expr.of(8).times(max(ahl, 0).toThe(3).over(Expr.of(64).plus(max(ahl, 0).toThe(3)))))).minus(Expr.of(12.5).times(max(gfp, 0))),
    )
    .consumes(nutrient, growthYield(0.5))
    .secretes(ahl, Expr.of(200).times(max(luxi, 0)).times(cell.volume))
    .degrades(ahl, Expr.of(25).times(max(aiia, 0)))
    .dividesAt(uniform(3.2, 3.8), "XY")
    .inheriting([luxi, aiia, gfp], uniform(0.9, 1.1))
    .startingWith(luxi, uniform(0, 0.2))
    .startingWith(aiia, uniform(0, 0.2))
    .startingWith(gfp, 0);
  const device = trapChannel(
    { trap: [120, 30, 6], channelWidth: 40, channelLength: 240, wallThickness: 2 },
  )
    .withFluid({ viscosity: 0.001, density: 0 })
    .withSurface({
      friction: 0,
      adhesion: {
        strength: 0,
        stiffness: 100,
        reach: 0.05,
        bindingRate: 0,
        unbindingRate: 0,
        forceScale: 0,
        sites: 1,
      },
    })
    .flowing(20)
    .carrying(ahl, { diffusion: 10000, inlet: 0, outlet: 0, initial: 0 })
    .carrying(nutrient, { diffusion: 20, inlet: 10, outlet: 0, initial: 10 })
    .washingOutBeyond(40)
    .resolvedAt([4, 4, 3])
    .integrating("BackwardEuler")
    .advecting("Upwind")
    .solving(
      { maxIterations: 10000, absoluteTolerance: 1e-7, relativeTolerance: 0.00001 },
    );
  return model("danino clock")
    .timeUnit("min")
    .inside(device)
    .inoculate(clock, [{
      position: [115, 0, 0],
      direction: [1, 0, 0],
      length: 3.5,
      fixed: false,
      species: {},
      properties: {},
    }])
    .mechanics({
      contactStiffness: 10000,
      wallStiffness: 20000,
      axialStiffness: 1000000,
      overlapTolerance: 0.001,
      candidateMargin: 0.1,
      maxOverlapRecovery: 0.05,
      maxGrowthFraction: 0.25,
      maxIterations: 20000,
      maxRefinements: 10,
      maxStepHalvings: 12,
      parallelSineThreshold: 0.1,
      contactDegeneracyEpsilon: 0.000001,
      constraintDegeneracyEpsilon: 0.000001,
      pairResistance: 0,
      roofModulus: 0,
      roofPoissonRatio: 0.5,
      roofFootprint: 0.25,
      roofFriction: 0,
    })
    .resolvingFlowEvery(400, {
      averagingRadius: 4,
      hindrance: 10,
      maxVolumeFraction: 0.9,
      couplingTolerance: 0,
      tolerance: 0.000001,
      maxIterations: 50000,
    })
    .refreshingDegradationEvery(10);
}
