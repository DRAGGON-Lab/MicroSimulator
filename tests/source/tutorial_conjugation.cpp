#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  auto recipient = ms::Strain{"recipient"}
    .with_radius(0.4F)
    .grows(1.0F)
    .divides_after_adding(ms::normal(1.9F, 0.45F).at_least(0.1F))
    .becomes(
      ms::Strain{"transconjugant"},
      ms::on_contact_with({ms::Strain{"donor"}, ms::Strain{"transconjugant"}}, 0.1F)
    );
  auto donor = ms::Strain{"donor"}
    .with_radius(0.4F)
    .grows(1.0F)
    .divides_after_adding(ms::normal(1.9F, 0.45F).at_least(0.1F));
  auto transconjugant = ms::Strain{"transconjugant"}
    .with_radius(0.4F)
    .grows(1.0F)
    .divides_after_adding(ms::normal(1.9F, 0.45F).at_least(0.1F));
  return ms::Model::builder("conjugation")
    .division_orientation(
      ms::planar_turn(ms::uniform(-0.001F, 0.001F), {0.0F, 0.0F, 1.0F})
    )
    .inoculate(recipient, {{.position = {-5.0F, 0.0F, 0.0F}, .length = 1.9F}})
    .inoculate(donor, {{.position = {5.0F, 0.0F, 0.0F}, .length = 1.9F}})
    .inoculate(transconjugant);
}
