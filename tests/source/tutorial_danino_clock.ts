import {
  abs,
  cell,
  Expr,
  growthYield,
  layout,
  max,
  model,
  monod,
  signal,
  species,
  strain,
  uniform,
} from "@microsimulator/model";

export function build() {
  const nutrient = signal("nutrient");
  const luxi = species("LuxI");
  const ahl = signal("AHL");
  const aiia = species("AiiA");
  const gfp = species("GFP");
  const clock = strain("clock")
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
    .dividesAt(uniform(3.2, 3.8))
    .inheriting([luxi, aiia, gfp], uniform(0.9, 1.1))
    .startingWith(luxi, uniform(0, 0.2))
    .startingWith(aiia, uniform(0, 0.2))
    .startingWith(gfp, 0);
  const device = layout({
    boxes: [
      { low: [0, 0, 0], high: [40, 240, 6] },
      { low: [40, 105, 0], high: [160, 135, 6] },
    ],
    size: [160, 240],
    ports: [{ speed: 20 }, { side: "YUpper" }],
  })
    .carrying(ahl, { diffusion: 10000 })
    .carrying(nutrient, { diffusion: 20, inlet: 10, initial: 10 })
    .removingCellsWhere(abs(cell.y.minus(120)).greaterThan(40))
    .resolvedAt([4, 4, 3]);
  return model("danino clock")
    .inside(device)
    .inoculate(clock, [{ position: [155, 120, 3] }])
    .resolvingFlowEvery(400)
    .refreshingDegradationEvery(10);
}
