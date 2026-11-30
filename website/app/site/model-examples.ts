// The trap of the repository's quick start, stated in each language of the
// model API, and colored when the site is built.

import { highlight } from "../docs/markdown.ts";

const python = `import microsimulator as ms

nutrient = ms.Signal("nutrient")

ecoli = (
    ms.Strain("E. coli")
    .grows(ms.monod(nutrient, rate=1.0, half=5.0))
    .consumes(nutrient, ms.growth_yield(0.5))
    .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
)

chip = (
    ms.TrapChannel(trap=(40, 20, 1.5), channel_width=20)
    .flowing(20.0)
    .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10))
    .washing_out_beyond(50.0)
)

model = (
    ms.Model.builder("trap")
    .seed(42)
    .inside(chip)
    .inoculate(ecoli, [ms.Founder(position=(35, 0, 0), length=3.5)])
    .mechanics(ms.Mechanics(flow_drift=True, load=ms.linear_load(200.0)))
    .build()
)

model.run(steps=1000, dt=0.02, output="trap.json")`;

const cpp = `#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

int main() {
  const ms::Signal nutrient{"nutrient"};

  auto ecoli = ms::Strain{"E. coli"}
                   .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
                   .consumes(nutrient, ms::growth_yield(0.5F))
                   .divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy);

  auto chip = ms::TrapChannel{.trap = {40, 20, 1.5F}, .channel_width = 20}
                  .flowing(20.0F)
                  .carrying(nutrient, {.diffusion = 40, .inlet = 10, .initial = 10})
                  .washing_out_beyond(50.0F);

  auto model = ms::Model::builder("trap")
                   .seed(42)
                   .inside(chip)
                   .inoculate(ecoli, {{.position = {35, 0, 0}, .length = 3.5F}})
                   .mechanics({.flow_drift = true, .load = ms::linear_load(200.0F)})
                   .build();

  model.run({.steps = 1000, .dt = 0.02F, .output = "trap.json"});
}`;

const rust = `use microsimulator::model::*;

fn main() -> Result<(), microsimulator::Error> {
    let nutrient = signal("nutrient");

    let ecoli = strain("E. coli")
        .grows(monod(&nutrient, 1.0, 5.0))
        .consumes(&nutrient, growth_yield(0.5))
        .divides_at(uniform(3.2, 3.8), Jitter::Xy);

    let device = TrapChannelDevice::default()
        .trap([40.0, 20.0, 1.5])
        .channel_width(20.0);
    let medium = Medium::default().diffusion(40.0).inlet(10.0).initial(10.0);
    let chip = trap_channel(device)
        .flowing(20.0)
        .carrying(&nutrient, medium)
        .washing_out_beyond(50.0);

    let founder = Founder::default().position([35.0, 0.0, 0.0]).length(3.5);
    let mechanics = Mechanics::default()
        .flow_drift(true)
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
  growthYield,
  linearLoad,
  model,
  monod,
  signal,
  strain,
  trapChannel,
  uniform,
} from "@microsimulator/model";

const nutrient = signal("nutrient");

const ecoli = strain("E. coli")
  .grows(monod(nutrient, { rate: 1, half: 5 }))
  .consumes(nutrient, growthYield(0.5))
  .dividesAt(uniform(3.2, 3.8), "XY");

const chip = trapChannel({ trap: [40, 20, 1.5], channelWidth: 20 })
  .flowing(20)
  .carrying(nutrient, { diffusion: 40, inlet: 10, initial: 10 })
  .washingOutBeyond(50);

const trap = model("trap")
  .inside(chip)
  .inoculate(ecoli, [{ position: [35, 0, 0], length: 3.5 }])
  .mechanics({ flowDrift: true, load: linearLoad(200) });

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
