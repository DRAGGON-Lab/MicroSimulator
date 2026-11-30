import {
  layout,
  model,
  signal,
  strain,
} from "@microsimulator/model";

export function build() {
  const cell_ = strain("cell")
    .grows(0.2)
    .dividesAt(4);
  const dye = signal("dye");
  const device = layout({
    boxes: [
      { low: [0, 0, 0], high: [100, 60, 4] },
      { low: [40, 20, 0], high: [60, 40, 1.6] },
    ],
    size: [100, 60],
    wallThickness: 5,
    ports: [
      { side: "XLower", low: 10, high: 50, speed: 30, media: { dye: 1 } },
      { side: "XUpper", low: 10, high: 50 },
    ],
    resolvedFlow: true,
    flowTolerance: 0.00001,
  })
    .carrying(dye, { diffusion: 400, outlet: 0 });
  return model("two-port-layout")
    .inside(device)
    .inoculate(cell_, [{ position: [50, 30, 0.8], fixed: true }])
    .mechanics({ flowDrift: true });
}
