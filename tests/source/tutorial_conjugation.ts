import {
  chamber,
  model,
  normal,
  onContactWith,
  strain,
} from "@microsimulator/model";

export function build() {
  const recipient = strain("recipient")
    .withRadius(0.4)
    .grows(1)
    .dividesAfterAdding(normal(1.9, 0.45).atLeast(0.1), "XY")
    .becomes(
      strain("transconjugant"),
      onContactWith([strain("donor"), strain("transconjugant")], 0.1),
    );
  const donor = strain("donor")
    .withRadius(0.4)
    .grows(1)
    .dividesAfterAdding(normal(1.9, 0.45).atLeast(0.1), "XY");
  const transconjugant = strain("transconjugant")
    .withRadius(0.4)
    .grows(1)
    .dividesAfterAdding(normal(1.9, 0.45).atLeast(0.1), "XY");
  const device = chamber({
    planes: [],
    spheres: [],
    boxes: [],
    cylinders: [],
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
    .integrating("BackwardEuler")
    .advecting("Upwind")
    .solving(
      { maxIterations: 10000, absoluteTolerance: 1e-7, relativeTolerance: 0.00001 },
    );
  return model("conjugation")
    .timeUnit("min")
    .inside(device)
    .inoculate(recipient, [{
      position: [-5, 0, 0],
      direction: [1, 0, 0],
      length: 1.9,
      fixed: false,
      species: {},
      properties: {},
    }])
    .inoculate(donor, [{
      position: [5, 0, 0],
      direction: [1, 0, 0],
      length: 1.9,
      fixed: false,
      species: {},
      properties: {},
    }])
    .inoculate(transconjugant)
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
    })
    .refreshingDegradationEvery(1);
}
