#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Species signal_inside{"signal inside"};
  const ms::Signal signal_{"signal"};
  auto cell_ = ms::Strain{"cell"}
    .grows(2.0F)
    .expresses(
      signal_inside,
      1.0F + 0.1F * (signal_ - signal_inside) * ms::cell::surface_area / 64.0F
    )
    .consumes(signal_, 0.1F * (signal_ - signal_inside) * ms::cell::surface_area)
    .divides_at(ms::uniform(2.5F, 3.0F), ms::Jitter::xy);
  auto device = ms::Chamber{
    .planes = {
      {.point = {0.0F, -16.0F, 0.0F}},
      {.point = {0.0F, 16.0F, 0.0F}, .inward_normal = {0.0F, -1.0F, 0.0F}}
    },
    .lattice = ms::Lattice{
      .origin = {-128.0F, -18.0F, -8.0F},
      .shape = {64, 10, 12},
      .spacing = {4.0F, 4.0F, 4.0F}
    }
  }
    .carrying(signal_, {.diffusion = 10.0F})
    .integrating(ms::SignalIntegrationKind::crank_nicolson)
    .solving({.absolute_tolerance = 1.0e-12F});
  return ms::Model::builder("signaling single_gene")
    .inside(device)
    .inoculate(cell_, {{}});
}
