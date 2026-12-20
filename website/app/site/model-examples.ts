// The trap of the repository's quick start, stated in each language of the
// model API, and colored when the site is built.

import { highlight } from "../docs/markdown.ts";

const python = `import microsimulator as ms

nutrient = ms.Signal("nutrient")

ecoli = (
    ms.Strain("E. coli")
    .grows(ms.monod(nutrient, half=5.0))
    .consumes(nutrient, ms.growth_yield(0.5))
    .divides_at(ms.uniform(3.2, 3.8))
)

# A channel along y, and a trap off its side halfway along.
chip = (
    ms.Layout(
        boxes=[((0, 0, 0), (20, 120, 1.5)), ((20, 50, 0), (60, 70, 1.5))],
        size=(60, 120),
        ports=[ms.Port(ms.GridFace.Y_LOWER, speed=20.0), ms.Port(ms.GridFace.Y_UPPER)],
    )
    .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10))
    .removing_cells_where(ms.abs(ms.cell.y - 60) > 50)
)

model = (
    ms.Model.builder("trap")
    .seed(42)
    .inside(chip)
    .inoculate(ecoli, [ms.Founder(position=(55, 60, 0.75))])
    .mechanics(ms.Mechanics(load=ms.linear_load(200.0)))
    .build()
)

model.run(steps=1000, dt=0.02, output="trap.json")`;

const cpp = `#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

int main() {
  const ms::Signal nutrient{"nutrient"};

  auto ecoli = ms::Strain{"E. coli"}
                   .grows(ms::monod(nutrient, {.half = 5.0F}))
                   .consumes(nutrient, ms::growth_yield(0.5F))
                   .divides_at(ms::uniform(3.2F, 3.8F));

  // A channel along y, and a trap off its side halfway along.
  auto chip = ms::Layout{.boxes = {{.low = {0, 0, 0}, .high = {20, 120, 1.5F}},
                                   {.low = {20, 50, 0}, .high = {60, 70, 1.5F}}},
                         .size = {60, 120},
                         .ports = {{.side = ms::GridFace::y_lower, .speed = 20.0F},
                                   {.side = ms::GridFace::y_upper}}}
                  .carrying(nutrient, {.diffusion = 40, .inlet = 10, .initial = 10})
                  .removing_cells_where(ms::abs(ms::cell::y - 60.0F) > 50.0F);

  auto model = ms::Model::builder("trap")
                   .seed(42)
                   .inside(chip)
                   .inoculate(ecoli, {{.position = {55, 60, 0.75F}}})
                   .mechanics({.load = ms::linear_load(200.0F)})
                   .build();

  model.run({.steps = 1000, .dt = 0.02F, .output = "trap.json"});
}`;

const rust = `use microsimulator::model::*;

fn main() -> Result<(), microsimulator::Error> {
    let nutrient = signal("nutrient");

    let ecoli = strain("E. coli")
        .grows(monod(&nutrient, 1.0, 5.0))
        .consumes(&nutrient, growth_yield(0.5))
        .divides_at(uniform(3.2, 3.8));

    // A channel along y, and a trap off its side halfway along.
    let device = LayoutDevice::default()
        .boxes([
            LayoutDeviceBox::default().low([0.0, 0.0, 0.0]).high([20.0, 120.0, 1.5]),
            LayoutDeviceBox::default().low([20.0, 50.0, 0.0]).high([60.0, 70.0, 1.5]),
        ])
        .size([60.0, 120.0])
        .ports([
            Port::default().side(Face::YLower).speed(20.0),
            Port::default().side(Face::YUpper),
        ]);
    let medium = Medium::default().diffusion(40.0).inlet(10.0).initial(10.0);
    let chip = layout(device)
        .carrying(&nutrient, medium)
        .removing_cells_where(abs(cell::y() - 60.0).greater_than(50.0));

    let founder = Founder::default().position([55.0, 60.0, 0.75]).length(3.5);
    let mechanics = Mechanics::default()
        .load(linear_load(200.0));
    let run = RunOptions::default()
        .seed(42)
        .time_step(0.02)
        .steps(1000)
        .output("trap.json");

    model("trap")
        .inside(chip)
        .inoculate(&ecoli, [founder])
        .mechanics(mechanics)
        .run(&run)?;
    Ok(())
}`;

const typescript = `import {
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

const nutrient = signal("nutrient");

const ecoli = strain("E. coli")
  .grows(monod(nutrient, { half: 5 }))
  .consumes(nutrient, growthYield(0.5))
  .dividesAt(uniform(3.2, 3.8));

// A channel along y, and a trap off its side halfway along.
const chip = layout({
  boxes: [
    { low: [0, 0, 0], high: [20, 120, 1.5] },
    { low: [20, 50, 0], high: [60, 70, 1.5] },
  ],
  size: [60, 120],
  ports: [{ side: "YLower", speed: 20 }, { side: "YUpper" }],
})
  .carrying(nutrient, { diffusion: 40, inlet: 10, initial: 10 })
  .removingCellsWhere(abs(cell.y.minus(60)).greaterThan(50));

const trap = model("trap")
  .inside(chip)
  .inoculate(ecoli, [{ position: [55, 60, 0.75] }])
  .mechanics({ load: linearLoad(200) });

await trap.run({
  seed: 42,
  timeStep: 0.02,
  stop: { steps: 1000 },
  output: { path: "trap.json" },
});`;

export type Language = "python" | "cpp" | "rust" | "typescript";

export async function modelExamples(): Promise<Record<Language, string>> {
  return {
    python: await highlight(python, "python"),
    cpp: await highlight(cpp, "cpp"),
    rust: await highlight(rust, "rust"),
    typescript: await highlight(typescript, "typescript"),
  };
}
