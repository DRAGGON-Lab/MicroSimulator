#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Signal nutrient{"nutrient"};
  const ms::Species luxi{"LuxI"};
  const ms::Signal ahl{"AHL"};
  const ms::Species aiia{"AiiA"};
  const ms::Species gfp{"GFP"};
  auto clock = ms::Strain{"clock"}
    .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
    .expresses(
      luxi,
      25.0F * (0.02F + 8.0F * (ms::pow(ms::max(ahl, 0.0F), 3.0F) / (64.0F + ms::pow(ms::max(ahl, 0.0F), 3.0F)))) - 30.0F * ms::max(luxi, 0.0F)
    )
    .expresses(
      aiia,
      25.0F * (0.02F + 8.0F * (ms::pow(ms::max(ahl, 0.0F), 3.0F) / (64.0F + ms::pow(ms::max(ahl, 0.0F), 3.0F)))) - 7.5F * ms::max(aiia, 0.0F)
    )
    .expresses(
      gfp,
      25.0F * (0.02F + 8.0F * (ms::pow(ms::max(ahl, 0.0F), 3.0F) / (64.0F + ms::pow(ms::max(ahl, 0.0F), 3.0F)))) - 12.5F * ms::max(gfp, 0.0F)
    )
    .consumes(nutrient, ms::growth_yield(0.5F))
    .secretes(ahl, 200.0F * ms::max(luxi, 0.0F) * ms::cell::volume)
    .degrades(ahl, 25.0F * ms::max(aiia, 0.0F))
    .divides_at(ms::uniform(3.2F, 3.8F))
    .inheriting({luxi, aiia, gfp}, ms::uniform(0.9F, 1.1F))
    .starting_with(luxi, ms::uniform(0.0F, 0.2F))
    .starting_with(aiia, ms::uniform(0.0F, 0.2F))
    .starting_with(gfp, 0.0F);
  auto device = ms::Layout{
    .boxes = {
      {.low = {0.0F, 0.0F, 0.0F}, .high = {40.0F, 240.0F, 6.0F}},
      {.low = {40.0F, 105.0F, 0.0F}, .high = {160.0F, 135.0F, 6.0F}}
    },
    .size = {160.0F, 240.0F},
    .ports = {{.speed = 20.0F}, {.side = ms::GridFace::y_upper}}
  }
    .carrying(ahl, {.diffusion = 10000.0F})
    .carrying(nutrient, {.diffusion = 20.0F, .inlet = 10.0F, .initial = 10.0F})
    .removing_cells_where(ms::abs(ms::cell::y - 120.0F) > 40.0F)
    .resolved_at({4.0F, 4.0F, 3.0F});
  return ms::Model::builder("danino clock")
    .inside(device)
    .inoculate(clock, {{.position = {155.0F, 120.0F, 3.0F}}})
    .resolving_flow_every(400)
    .refreshing_degradation_every(10);
}
