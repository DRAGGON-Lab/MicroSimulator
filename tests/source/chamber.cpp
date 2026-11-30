#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  auto cell_ = ms::Strain{"cell"}
    .grows(0.4F)
    .divides_when(ms::cell::volume > 3.0F);
  const ms::Signal waste{"waste"};
  auto device = ms::Chamber{
    .planes = {{.point = {0.0F, 0.0F, 0.0F}, .inward_normal = {0.0F, 0.0F, 1.0F}}, {
      .point = {0.0F, 0.0F, 1.2F},
      .inward_normal = {0.0F, 0.0F, -1.0F},
      .coefficient = 0.5F
    }},
    .spheres = {{
      .center = {0.0F, 0.0F, 0.5F},
      .radius = 25.0F,
      .allowed_region = ms::ConstraintRegion::inside
    }},
    .boxes = {{.center = {8.0F, 0.0F, 0.5F}, .half_extents = {1.0F, 4.0F, 1.0F}}},
    .cylinders = {{.center = {-8.0F, 0.0F, 0.5F}, .radius = 2.0F, .half_height = 1.0F}},
    .lattice = ms::Lattice{
      .origin = {-16.0F, -16.0F, 0.0F},
      .shape = {16, 16, 1},
      .spacing = {2.0F, 2.0F, 1.2F}
    },
    .walls_block_signals = true
  }
    .carrying(waste, {.diffusion = 50.0F});
  return ms::Model::builder("walled-chamber")
    .inside(device)
    .inoculate(cell_, {{.position = {0.0F, 0.0F, 0.5F}}})
    .without_mechanics();
}
