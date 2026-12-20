#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Signal nutrient{"nutrient"};
  auto biofilm = ms::Strain{"biofilm"}
    .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
    .consumes(nutrient, ms::growth_yield(0.5F))
    .divides_at(ms::uniform(3.2F, 3.8F))
    .anchoring();
  auto device = ms::Chamber{
    .boxes = {{
      .half_extents = {40.0F, 120.0F, 3.0F},
      .allowed_region = ms::ConstraintRegion::inside
    }},
    .cylinders = {
      {.center = {-20.0F, -60.0F, 0.0F}, .radius = 10.0F, .half_height = 4.0F},
      {.center = {20.0F, -60.0F, 0.0F}, .radius = 10.0F, .half_height = 4.0F},
      {.radius = 10.0F, .half_height = 4.0F},
      {.center = {-20.0F, 60.0F, 0.0F}, .radius = 10.0F, .half_height = 4.0F},
      {.center = {20.0F, 60.0F, 0.0F}, .radius = 10.0F, .half_height = 4.0F}
    },
    .lattice = ms::Lattice{
      .origin = {-42.0F, -118.0F, -4.5F},
      .shape = {22, 60, 4},
      .spacing = {4.0F, 4.0F, 3.0F}
    },
    .walls_block_signals = true,
    .ports = {{.speed = 20.0F}, {.side = ms::GridFace::y_upper}}
  }
    .carrying(nutrient, {.diffusion = 40.0F, .inlet = 10.0F, .initial = 10.0F})
    .removing_cells_where(ms::abs(ms::cell::y) > 110.0F);
  return ms::Model::builder("pillar channel")
    .inside(device)
    .inoculate(biofilm, {
      {
        .position = {-20.0F, -46.0F, 0.0F},
        .direction = {0.0F, 1.0F, 0.0F},
        .fixed = true
      },
      {
        .position = {20.0F, -46.0F, 0.0F},
        .direction = {0.0F, 1.0F, 0.0F},
        .fixed = true
      },
      {.position = {0.0F, 14.0F, 0.0F}, .direction = {0.0F, 1.0F, 0.0F}, .fixed = true}
    })
    .resolving_flow_every(100);
}
