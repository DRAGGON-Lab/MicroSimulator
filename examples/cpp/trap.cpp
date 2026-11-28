// A cell trap fed by a flowing channel.
//
// Fresh nutrient enters at the channel inlet, is carried past the trap mouth
// by the solved device flow, and reaches the colony by diffusion through the
// open trap face. Growth follows Monod kinetics on the local nutrient and
// consumes it at a fixed yield. Cells push each other toward the mouth, slow
// under the load that puts on them, spill into the channel, and are carried
// away, so the population settles at a steady turnover.
//
// Usage: trap [steps] [output.json]

#include <cstdio>
#include <cstdlib>
#include <string>

#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

int main(int argc, char** argv) {
  const auto steps = argc > 1 ? std::strtoull(argv[1], nullptr, 10) : 1000;
  const std::string output = argc > 2 ? argv[2] : "";

  const ms::Signal nutrient{"nutrient"};

  auto ecoli = ms::Strain{"E. coli"}
                   .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
                   .consumes(nutrient, ms::growth_yield(0.5F))
                   .divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy);

  // Lengths are micrometers. The device is 1.5 deep, half again a cell's
  // diameter, so the colony is a monolayer.
  auto chip = ms::TrapChannel{.trap = {40, 20, 1.5F}, .channel_width = 20}
                  .flowing(20.0F)
                  .carrying(nutrient, {.diffusion = 40, .inlet = 10, .initial = 10})
                  .washing_out_beyond(50.0F);

  auto model = ms::Model::builder("trap")
                   .seed(42)
                   .inside(chip)
                   .inoculate(ecoli, {{.position = {35, 0, 0}, .length = 3.5F}})
                   .mechanics({.flow_drift = true, .load = ms::linear_load(200.0F)})
                   .resolving_flow_every(
                       5, {.drag = 2.0F, .max_volume_fraction = 0.5F, .moving_biomass = true})
                   .reserving(2000)
                   .build();

  const auto report = model.run({.steps = steps, .dt = 0.02F, .output = output, .overwrite = true});
  std::printf("%llu steps, time %.2f, %zu cells\n",
              static_cast<unsigned long long>(report.completed_steps), report.time,
              report.cell_count);
  return 0;
}
