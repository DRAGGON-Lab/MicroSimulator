#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Signal nutrient{"nutrient"};
  auto e_coli = ms::Strain{"E. coli"}
    .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
    .consumes(nutrient, ms::growth_yield(0.5F))
    .divides_at(ms::uniform(3.2F, 3.8F));
  auto device = ms::Layout{
    .boxes = {
      {.low = {0.0F, 0.0F, 0.0F}, .high = {20.0F, 120.0F, 1.5F}},
      {.low = {20.0F, 50.0F, 0.0F}, .high = {60.0F, 70.0F, 1.5F}}
    },
    .size = {60.0F, 120.0F},
    .ports = {{.speed = 20.0F}, {.side = ms::GridFace::y_upper}}
  }
    .carrying(nutrient, {.diffusion = 40.0F, .inlet = 10.0F, .initial = 10.0F})
    .removing_cells_where(ms::abs(ms::cell::y - 60.0F) > 50.0F)
    .resolved_at({2.0F, 2.0F, 0.75F});
  return ms::Model::builder("microfluidic trap")
    .inside(device)
    .inoculate(e_coli, {{.position = {55.0F, 60.0F, 0.75F}}})
    .mechanics({.load = ms::linear_load(200.0F)})
    .resolving_flow_every(5, {.max_volume_fraction = 0.5F});
}
