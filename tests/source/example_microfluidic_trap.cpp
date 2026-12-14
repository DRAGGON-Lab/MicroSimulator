#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Signal nutrient{"nutrient"};
  auto e_coli = ms::Strain{"E. coli"}
    .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
    .consumes(nutrient, ms::growth_yield(0.5F))
    .divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy);
  auto device = ms::TrapChannel{.channel_length = 120.0F}
    .flowing(20.0F)
    .carrying(nutrient, {.diffusion = 40.0F, .inlet = 10.0F, .initial = 10.0F})
    .washing_out_beyond(50.0F)
    .resolved_at({2.0F, 2.0F, 0.75F});
  return ms::Model::builder("microfluidic trap")
    .inside(device)
    .inoculate(e_coli, {{.position = {35.0F, 0.0F, 0.0F}}})
    .mechanics({.load = ms::linear_load(200.0F)})
    .resolving_flow_every(5, {.max_volume_fraction = 0.5F});
}
