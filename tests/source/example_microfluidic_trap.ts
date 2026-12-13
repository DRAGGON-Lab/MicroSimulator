import {
  growthYield,
  linearLoad,
  model,
  monod,
  signal,
  strain,
  trapChannel,
  uniform,
} from "@microsimulator/model";

export function build() {
  const nutrient = signal("nutrient");
  const eColi = strain("E. coli")
    .withRadius(0.5)
    .grows(monod(nutrient, { rate: 1, half: 5 }))
    .consumes(nutrient, growthYield(0.5))
    .dividesAt(uniform(3.2, 3.8), "XY");
  const device = trapChannel(
    { trap: [40, 20, 1.5], channelWidth: 20, channelLength: 120, wallThickness: 2 },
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
    .carrying(nutrient, { diffusion: 40, inlet: 10, outlet: 0, initial: 10 })
    .washingOutBeyond(50)
    .resolvedAt([2, 2, 0.75])
    .integrating("BackwardEuler")
    .advecting("Upwind")
    .solving(
      { maxIterations: 10000, absoluteTolerance: 1e-7, relativeTolerance: 0.00001 },
    );
  return model("microfluidic trap")
    .timeUnit("min")
    .inside(device)
    .inoculate(eColi, [{
      position: [35, 0, 0],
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
      load: linearLoad(200),
      parallelSineThreshold: 0.1,
      contactDegeneracyEpsilon: 0.000001,
      constraintDegeneracyEpsilon: 0.000001,
      pairResistance: 0,
      roofModulus: 0,
      roofPoissonRatio: 0.5,
      roofFootprint: 0.25,
      roofFriction: 0,
    })
    .resolvingFlowEvery(5, {
      averagingRadius: 4,
      hindrance: 10,
      maxVolumeFraction: 0.5,
      couplingTolerance: 0,
      tolerance: 0.000001,
      maxIterations: 50000,
    })
    .refreshingDegradationEvery(1);
}
