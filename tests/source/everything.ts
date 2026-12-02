import {
  abs,
  cell,
  constant,
  exp,
  exponentialLoad,
  Expr,
  growthYield,
  layout,
  log,
  min,
  model,
  monod,
  normal,
  onContactWith,
  property,
  pulse,
  select,
  signal,
  species,
  strain,
  uniform,
  when,
} from "@microsimulator/model";

export function build() {
  const nutrient = signal("nutrient");
  const gfp = species("GFP");
  const extracellularCue = signal("Extracellular cue");
  const ratio = species("ratio");
  const copies = property("copies");
  const eColiK12 = strain("E. coli K-12")
    .withRadius(0.4)
    .grows(
      monod(nutrient, { rate: 1.5, half: 2 }).times(select(gfp.greaterThan(2), 0.5, 1)),
    )
    .expresses(
      gfp,
      Expr.of(4).over(Expr.of(4).plus(gfp.toThe(2))).minus(gfp.negated().negated()),
    )
    .secretes(extracellularCue, exp(log(min(gfp, 3))).plus(Expr.of(2).toThe(gfp)))
    .consumes(nutrient, growthYield(0.5))
    .degrades(extracellularCue, abs(cell.x.minus(1)))
    .reports(ratio, copies.over(10))
    .dividesAfterAdding(
      normal(1.9, 0.45)
        .atLeast(0.1)
        .atMost(4),
      "XYZ",
    )
    .inheriting([gfp], uniform(0.9, 1.1))
    .partitioning([copies])
    .anchoring()
    .diesWhen(
      cell.length.atMost(0.5).or(copies.notEquals(3)).and(cell.y.notEquals(-2)),
    )
    .startingWith(gfp, constant(1).atLeast(0))
    .startingWith(copies, 10)
    .becomes(
      strain("other"),
      onContactWith([strain("other"), strain("E. coli K-12")], 0.1),
    )
    .becomes(strain("other"), when(copies.lessThan(1)));
  const other = strain("other").grows(0.25);
  const device = layout({
    boxes: [{ low: [0, 0, 0], high: [40, 20, 2] }, { low: [40, 5, 0], high: [80, 15, 2] }],
    size: [80, 20],
    inlet: "XLower",
    wallThickness: 2,
    ports: [
      {
        side: "XLower",
        low: 0,
        high: 20,
        speed: 5,
        schedule: { times: [1, 2], values: [8, 5], ramp: true },
        media: { nutrient: 10 },
      },
      { side: "XUpper", low: 5, high: 15, pressure: 0 },
    ],
    resolvedFlow: true,
    flowTolerance: 0.00001,
  })
    .withFluid({ viscosity: 0.002 })
    .withSurface({
      friction: 0.002,
      adhesion: { strength: 4, bindingRate: 2, unbindingRate: 0.1, forceScale: 4, sites: 3 },
    })
    .flowing(12.5)
    .carrying(
      nutrient,
      { diffusion: 40, inlet: pulse(1, 10, 2, 4), outlet: 0.5, initial: 1 },
    )
    .carrying(
      extracellularCue,
      { inlet: { initial: 0, times: [1, 2, 3], values: [1, 0.5, 0], ramp: true } },
    )
    .washingOutBeyond(30)
    .removingCellsWhere(cell.z.greaterThan(1.5))
    .resolvedAt([2, 2, 1])
    .integrating("CrankNicolson")
    .advecting("VanLeer")
    .solving({ maxIterations: 500, absoluteTolerance: 1e-9 });
  return model("Everything: a \"model\"")
    .resourceName("everything")
    .describing("States a little of everything.")
    .timeUnit("min")
    .about({
      authors: [{givenName: "Ada", familyName: "Lovelace"}],
      license: "CC0-1.0",
      citations: ["https://doi.org/10.1000/example"],
    })
    .reference("Model", "bqmodel:isDescribedBy", "https://doi.org/10.1000/example")
    .reference(strain("E. coli K-12"), "bqbiol:hasTaxon", "https://identifiers.org/taxonomy:562")
    .reference(species("GFP"), "bqbiol:is", "https://identifiers.org/uniprot:P42212")
    .inside(device)
    .inoculate(eColiK12, [
      {
        position: [5, 10, 0.5],
        direction: [0, 1, 0],
        length: 2.5,
        fixed: true,
        species: { GFP: 2 },
        properties: { copies: 8 },
      },
      { position: [12.5, 4, 0.5] },
    ])
    .inoculate(other)
    .mechanics({
      overlapTolerance: 0.002,
      maxIterations: 100,
      load: exponentialLoad(0.01),
      parallelSineThreshold: 0.2,
    })
    .refreshingDegradationEvery(20, 3)
    .steppingBy(0.01);
}
