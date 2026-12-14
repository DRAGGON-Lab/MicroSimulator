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
    .grows(monod(nutrient, { rate: 1, half: 5 }))
    .consumes(nutrient, growthYield(0.5))
    .dividesAt(uniform(3.2, 3.8), "XY");
  const device = trapChannel({ channelLength: 120 })
    .flowing(20)
    .carrying(nutrient, { diffusion: 40, inlet: 10, initial: 10 })
    .washingOutBeyond(50)
    .resolvedAt([2, 2, 0.75]);
  return model("microfluidic trap")
    .inside(device)
    .inoculate(eColi, [{ position: [35, 0, 0] }])
    .mechanics({ load: linearLoad(200) })
    .resolvingFlowEvery(5, { maxVolumeFraction: 0.5 });
}
