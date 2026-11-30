import {
  dish,
  model,
  strain,
  uniform,
} from "@microsimulator/model";

export function build() {
  const cell_ = strain("cell")
    .withRadius(1)
    .grows(0.5)
    .dividesAt(uniform(3.2, 3.8), "XY");
  const device = dish({ radius: 60 });
  return model("A colony in a dish")
    .resourceName("colony")
    .timeUnit("h")
    .inside(device)
    .inoculate(cell_, [{}, {
      position: [4, 0, 0],
      direction: [0, 1, 0],
      length: 2.5,
      radius: 0.75,
      fixed: true,
    }])
    .mechanics({ maxIterations: 5000 })
    .steppingBy(0.05);
}
