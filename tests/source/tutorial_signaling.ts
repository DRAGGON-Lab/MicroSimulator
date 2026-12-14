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
    planes: [{ point: [0, -16, 0] }, { point: [0, 16, 0], inwardNormal: [0, -1, 0] }],
    lattice: { origin: [-128, -18, -8], shape: [64, 10, 12], spacing: [4, 4, 4] },
  })
    .carrying(signal_, { diffusion: 10 })
    .integrating("CrankNicolson")
    .solving({ absoluteTolerance: 1e-12 });
  return model("signaling single_gene")
    .inside(device)
    .inoculate(cell_, [{}]);
}
