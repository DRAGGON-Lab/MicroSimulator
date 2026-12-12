import {
  chamber,
  model,
  property,
  species,
  strain,
  uniform,
  when,
} from "@microsimulator/model";

export function build() {
  const aFraction = species("A fraction");
  const aCopies = property("A copies");
  const bFraction = species("B fraction");
  const bCopies = property("B copies");
  const bothPlasmids = strain("both plasmids")
    .withRadius(0.5)
    .grows(1)
    .reports(aFraction, aCopies.over(10))
    .reports(bFraction, bCopies.over(10))
    .dividesAt(uniform(3.5, 4), "XY")
    .partitioning([aCopies, bCopies])
    .startingWith(aCopies, 5)
    .startingWith(bCopies, 5)
    .becomes(strain("A only"), when(bCopies.equals(0)))
    .becomes(strain("B only"), when(aCopies.equals(0)));
  const aOnly = strain("A only")
    .withRadius(0.5)
    .grows(1)
    .reports(aFraction, aCopies.over(10))
    .reports(bFraction, bCopies.over(10))
    .dividesAt(uniform(3.5, 4), "XY")
    .partitioning([aCopies, bCopies]);
  const bOnly = strain("B only")
    .withRadius(0.5)
    .grows(1)
    .reports(aFraction, aCopies.over(10))
    .reports(bFraction, bCopies.over(10))
    .dividesAt(uniform(3.5, 4), "XY")
    .partitioning([aCopies, bCopies]);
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
  return model("plasmid segregation")
    .timeUnit("min")
    .inside(device)
    .inoculate(bothPlasmids, [{
      position: [0, 0, 0],
      direction: [1, 0, 0],
      length: 3.5,
      fixed: false,
      species: {},
      properties: {},
    }])
    .inoculate(aOnly)
    .inoculate(bOnly)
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
