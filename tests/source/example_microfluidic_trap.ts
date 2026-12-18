import {
  abs,
  cell,
  growthYield,
  layout,
  linearLoad,
  model,
  monod,
  signal,
  strain,
  uniform,
} from "@microsimulator/model";

export function build() {
  const nutrient = signal("nutrient");
  const eColi = strain("E. coli")
    .grows(monod(nutrient, { rate: 1, half: 5 }))
    .consumes(nutrient, growthYield(0.5))
    .dividesAt(uniform(3.2, 3.8));
  const device = layout({
    boxes: [
      { low: [0, 0, 0], high: [20, 120, 1.5] },
      { low: [20, 50, 0], high: [60, 70, 1.5] },
    ],
    size: [60, 120],
    ports: [{ speed: 20 }, { side: "YUpper" }],
  })
    .carrying(nutrient, { diffusion: 40, inlet: 10, initial: 10 })
    .removingCellsWhere(abs(cell.y.minus(60)).greaterThan(50))
    .resolvedAt([2, 2, 0.75]);
  return model("microfluidic trap")
    .inside(device)
    .inoculate(eColi, [{ position: [55, 60, 0.75] }])
    .mechanics({ load: linearLoad(200) })
    .resolvingFlowEvery(5, { maxVolumeFraction: 0.5 });
}
