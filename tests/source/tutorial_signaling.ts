import {
  cell,
  chamber,
  Expr,
  model,
  signal,
  species,
  strain,
  uniform,
} from "@microsimulator/model";

export function build() {
  const signalInside = species("signal inside");
  const signal_ = signal("signal");
  const cell_ = strain("cell")
    .withRadius(0.5)
    .grows(2)
    .expresses(
      signalInside,
      Expr.of(1).plus(Expr.of(0.1).times(signal_.minus(signalInside)).times(cell.surfaceArea).over(64)),
    )
    .consumes(
      signal_,
      Expr.of(0.1).times(signal_.minus(signalInside)).times(cell.surfaceArea),
    )
    .dividesAt(uniform(2.5, 3), "XY");
  const device = chamber({
    planes: [
      { point: [0, -16, 0], inwardNormal: [0, 1, 0], coefficient: 1 },
      { point: [0, 16, 0], inwardNormal: [0, -1, 0], coefficient: 1 },
    ],
    spheres: [],
    boxes: [],
    cylinders: [],
    lattice: { origin: [-128, -18, -8], shape: [64, 10, 12], spacing: [4, 4, 4] },
    wallsBlockSignals: false,
    yFlowFaces: false,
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
    .flowing(0)
    .carrying(signal_, { diffusion: 10, inlet: 0, outlet: 0, initial: 0 })
    .integrating("CrankNicolson")
    .advecting("Upwind")
    .solving(
      { maxIterations: 10000, absoluteTolerance: 1e-12, relativeTolerance: 0.00001 },
    );
  return model("signaling single_gene")
    .timeUnit("min")
    .inside(device)
    .inoculate(cell_, [{
      position: [0, 0, 0],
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
    .refreshingDegradationEvery(1);
}
