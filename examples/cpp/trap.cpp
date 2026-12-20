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
                   .grows(ms::monod(nutrient, {.half = 5.0F}))
                   .consumes(nutrient, ms::growth_yield(0.5F))
                   .divides_at(ms::uniform(3.2F, 3.8F));

  // Lengths are micrometers. A channel 20 wide and 120 long runs along y,
  // and the trap, 40 deep and 20 wide, opens off its side halfway along. The
  // device is 1.5 deep, half again a cell's diameter, so the colony is a
  // monolayer. Media enters across the lower end at a mean speed of 20 and
  // leaves across the upper end. Cells carried 50 along the channel from the
  // trap wash out.
  auto chip = ms::Layout{.boxes = {{.low = {0, 0, 0}, .high = {20, 120, 1.5F}},
                                   {.low = {20, 50, 0}, .high = {60, 70, 1.5F}}},
                         .size = {60, 120},
                         .ports = {{.side = ms::GridFace::y_lower, .speed = 20.0F},
                                   {.side = ms::GridFace::y_upper}}}
                  .carrying(nutrient, {.diffusion = 40, .inlet = 10, .initial = 10})
                  .removing_cells_where(abs(ms::cell::y - 60.0F) > 50.0F);

  auto model = ms::Model::builder("trap")
                   .seed(42)
                   .inside(chip)
                   .inoculate(ecoli, {{.position = {55, 60, 0.75F}}})
                   .mechanics({.load = ms::linear_load(200.0F)})
                   .resolving_flow_every(
                       5, {.max_volume_fraction = 0.5F})
                   .build();

  const auto report = model.run({.steps = steps, .dt = 0.02F, .output = output, .overwrite = true});
  std::printf("%llu steps, time %.2f, %zu cells\n",
              static_cast<unsigned long long>(report.completed_steps), report.time,
              report.cell_count);
  return 0;
}
