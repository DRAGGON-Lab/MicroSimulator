#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  auto cell_ = ms::Strain{"cell"}
    .with_radius(1.0F)
    .grows(0.5F)
    .divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy);
  auto device = ms::Dish{.radius = 60.0F};
  return ms::Model::builder("A colony in a dish")
    .resource_name("colony")
    .time_unit(ms::TimeUnit::hour)
    .inside(device)
    .inoculate(cell_, {{}, {
      .position = {4.0F, 0.0F, 0.0F},
      .direction = {0.0F, 1.0F, 0.0F},
      .length = 2.5F,
      .radius = 0.75F,
      .fixed = true
    }})
    .mechanics({.max_iterations = 5000})
    .stepping_by(0.05F);
}
