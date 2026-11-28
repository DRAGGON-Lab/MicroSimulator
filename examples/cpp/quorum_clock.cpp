// A quorum-sensing clock in a flow-fed trap.
//
// Each cell makes LuxI, which makes the signal AHL, and AiiA, which removes
// it; both respond to the AHL around the cell. AHL crosses the trap faster
// than the clock turns, so the colony oscillates as one. The rate constants
// follow Danino et al. (Nature 463, 326-330, 2010) in arbitrary units.
//
// Usage: quorum_clock [steps] [output.json]

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string>

#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

int main(int argc, char** argv) {
  const auto steps = argc > 1 ? std::strtoull(argv[1], nullptr, 10) : 2000;
  const std::string output = argc > 2 ? argv[2] : "";

  const ms::Signal ahl{"AHL"};
  const ms::Signal nutrient{"nutrient"};
  const ms::Species luxi{"LuxI"};
  const ms::Species aiia{"AiiA"};
  const ms::Species gfp{"GFP"};

  // The response to AHL is a Hill function, half activated at 4.
  const ms::Expr signal = max(ahl, 0.0F);
  const ms::Expr hill = pow(signal, 3) / (std::pow(4.0F, 3.0F) + pow(signal, 3));
  const ms::Expr on = 25.0F * (0.02F + 8.0F * hill);

  auto clock = ms::Strain{"clock"}
                   .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
                   .consumes(nutrient, ms::growth_yield(0.5F))
                   .expresses(luxi, on - 30.0F * max(luxi, 0.0F))
                   .expresses(aiia, on - 7.5F * max(aiia, 0.0F))
                   .expresses(gfp, on - 12.5F * max(gfp, 0.0F))
                   .secretes(ahl, 200.0F * max(luxi, 0.0F) * ms::cell::volume)
                   .degrades(ahl, 25.0F * max(aiia, 0.0F))
                   .divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy)
                   .inheriting({luxi, aiia, gfp}, ms::noisy(0.9F, 1.1F))
                   .starting_with(luxi, ms::uniform(0.0F, 0.2F))
                   .starting_with(aiia, ms::uniform(0.0F, 0.2F));

  auto chip = ms::TrapChannel{.trap = {120, 30, 6}, .channel_width = 100, .channel_length = 240}
                  .flowing(20.0F)
                  .carrying(ahl, {.diffusion = 10'000.0F})
                  .carrying(nutrient, {.diffusion = 20.0F, .inlet = 10, .initial = 10})
                  .washing_out_beyond(40.0F)
                  .resolved_at({4, 4, 3});

  auto model = ms::Model::builder("quorum clock")
                   .seed(42)
                   .inside(chip)
                   .inoculate(clock, {{.position = {115, 0, 0}, .length = 3.5F}})
                   .mechanics({.flow_drift = true})
                   .refreshing_degradation_every(10)
                   .reserving(5000)
                   .build();

  const auto report =
      model.run({.steps = steps, .dt = 0.005F, .output = output, .overwrite = true});
  float brightest = 0.0F;
  for (const auto cell : model.cells()) {
    brightest = std::max(brightest, cell[gfp]);
  }
  std::printf("%llu steps, time %.2f, %zu cells, brightest GFP %.3f\n",
              static_cast<unsigned long long>(report.completed_steps), report.time,
              report.cell_count, brightest);
  return 0;
}
