#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  auto cell_ = ms::Strain{"cell"}
    .grows(0.2F)
    .divides_at(4.0F);
  const ms::Signal dye{"dye"};
  auto device = ms::Layout{
    .boxes = {
      {.low = {0.0F, 0.0F, 0.0F}, .high = {100.0F, 60.0F, 4.0F}},
      {.low = {40.0F, 20.0F, 0.0F}, .high = {60.0F, 40.0F, 1.6F}}
    },
    .size = {100.0F, 60.0F},
    .wall_thickness = 5.0F,
    .ports = {
      {
        .side = ms::GridFace::x_lower,
        .low = 10.0F,
        .high = 50.0F,
        .speed = 30.0F,
        .media = {{dye, 1.0F}}
      },
      {.side = ms::GridFace::x_upper, .low = 10.0F, .high = 50.0F}
    },
    .resolved_flow = true,
    .flow_tolerance = 0.00001F
  }
    .carrying(dye, {.diffusion = 400.0F, .outlet = 0.0F});
  return ms::Model::builder("two-port-layout")
    .inside(device)
    .inoculate(cell_, {{.position = {50.0F, 30.0F, 0.8F}, .fixed = true}})
    .mechanics({.flow_drift = true});
}
