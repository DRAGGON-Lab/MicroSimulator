#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  auto a = ms::Species{"A"}
    .with_cell_adhesion(
      {.half_density = 0.25F, .binding_rate = 10.0F, .strength = 1.0F}
    );
  auto producer = ms::Strain{"producer"}.expresses(a, 1.0F);
  return ms::Model::builder("cell-adhesion")
    .inoculate(
      producer,
      {{.position = {0.0F, 0.0F, 2.0F}}, {.position = {0.0F, 1.0F, 2.0F}}}
    );
}
