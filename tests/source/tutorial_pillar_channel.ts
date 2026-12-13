import {
  chamber,
  growthYield,
  model,
  monod,
  signal,
  strain,
  uniform,
} from "@microsimulator/model";

export function build() {
  const nutrient = signal("nutrient");
  const biofilm = strain("biofilm")
    .withRadius(0.5)
    .grows(monod(nutrient, { rate: 1, half: 5 }))
    .consumes(nutrient, growthYield(0.5))
    .dividesAt(uniform(3.2, 3.8), "XY")
    .anchoring();
  const device = chamber({
    planes: [],
    spheres: [],
    boxes: [{
      center: [0, 0, 0],
      halfExtents: [40, 120, 3],
      coefficient: 1,
      allowedRegion: "Inside",
    }],
    cylinders: [
      {
        center: [-20, -60, 0],
        radius: 10,
        halfHeight: 4,
        coefficient: 1,
        allowedRegion: "Outside",
      },
      {
        center: [20, -60, 0],
        radius: 10,
        halfHeight: 4,
        coefficient: 1,
        allowedRegion: "Outside",
      },
      {
        center: [0, 0, 0],
        radius: 10,
        halfHeight: 4,
        coefficient: 1,
        allowedRegion: "Outside",
      },
      {
        center: [-20, 60, 0],
        radius: 10,
        halfHeight: 4,
        coefficient: 1,
        allowedRegion: "Outside",
      },
      {
        center: [20, 60, 0],
        radius: 10,
        halfHeight: 4,
        coefficient: 1,
        allowedRegion: "Outside",
      },
    ],
    lattice: { origin: [-42, -118, -4.5], shape: [22, 60, 4], spacing: [4, 4, 3] },
    wallsBlockSignals: true,
    yFlowFaces: true,
  })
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
    .washingOutBeyond(110)
    .integrating("BackwardEuler")
    .advecting("Upwind")
    .solving(
      { maxIterations: 10000, absoluteTolerance: 1e-7, relativeTolerance: 0.00001 },
    );
  return model("pillar channel")
    .timeUnit("min")
    .inside(device)
    .inoculate(biofilm, [
      {
        position: [-20, -46, 0],
        direction: [0, 1, 0],
        length: 3.5,
        fixed: true,
        species: {},
        properties: {},
      },
      {
        position: [20, -46, 0],
        direction: [0, 1, 0],
        length: 3.5,
        fixed: true,
        species: {},
        properties: {},
      },
      {
        position: [0, 14, 0],
        direction: [0, 1, 0],
        length: 3.5,
        fixed: true,
        species: {},
        properties: {},
      },
    ])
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
    .resolvingFlowEvery(100, {
      averagingRadius: 4,
      hindrance: 10,
      maxVolumeFraction: 0.9,
      couplingTolerance: 0,
      tolerance: 0.000001,
      maxIterations: 50000,
    })
    .refreshingDegradationEvery(1);
}
