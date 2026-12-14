#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Species a_fraction{"A fraction"};
  const ms::Property a_copies{"A copies"};
  const ms::Species b_fraction{"B fraction"};
  const ms::Property b_copies{"B copies"};
  auto both_plasmids = ms::Strain{"both plasmids"}
    .grows(1.0F)
    .reports(a_fraction, a_copies / 10.0F)
    .reports(b_fraction, b_copies / 10.0F)
    .divides_at(ms::uniform(3.5F, 4.0F))
    .partitioning({a_copies, b_copies})
    .starting_with(a_copies, 5.0F)
    .starting_with(b_copies, 5.0F)
    .becomes(ms::Strain{"A only"}, ms::when(b_copies == 0.0F))
    .becomes(ms::Strain{"B only"}, ms::when(a_copies == 0.0F));
  auto a_only = ms::Strain{"A only"}
    .grows(1.0F)
    .reports(a_fraction, a_copies / 10.0F)
    .reports(b_fraction, b_copies / 10.0F)
    .divides_at(ms::uniform(3.5F, 4.0F))
    .partitioning({a_copies, b_copies});
  auto b_only = ms::Strain{"B only"}
    .grows(1.0F)
    .reports(a_fraction, a_copies / 10.0F)
    .reports(b_fraction, b_copies / 10.0F)
    .divides_at(ms::uniform(3.5F, 4.0F))
    .partitioning({a_copies, b_copies});
  return ms::Model::builder("plasmid segregation")
    .division_orientation(
      ms::planar_turn(ms::uniform(-0.001F, 0.001F), {0.0F, 0.0F, 1.0F})
    )
    .inoculate(both_plasmids, {{}})
    .inoculate(a_only)
    .inoculate(b_only);
}
