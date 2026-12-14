#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Species luxi{"LuxI"};
  auto recipient = ms::Strain{"recipient"}
    .with_radius(0.45F)
    .grows(0.3F)
    .divides_after_adding(3.5F)
    .inheriting({luxi}, ms::uniform(0.9F, 1.1F))
    .becomes(ms::Strain{"donor"}, ms::on_contact_with({ms::Strain{"donor"}}, 0.02F));
  const ms::Signal ahl{"AHL"};
  const ms::Species gfp{"GFP"};
  const ms::Property target{"target"};
  const ms::Property plasmids{"plasmids"};
  auto donor = ms::Strain{"donor"}
    .with_radius(0.45F)
    .grows(0.25F)
    .expresses(luxi, 1.5F)
    .secretes(ahl, 0.1F * luxi)
    .degrades(ahl, 0.05F)
    .reports(gfp, ms::min(ahl, 1.0F))
    .division_orientation(ms::isotropic_turn(ms::uniform(-0.001F, 0.001F)))
    .divides_when(ms::cell::length >= target)
    .partitioning({plasmids})
    .anchoring()
    .dies_when(plasmids < 1.0F)
    .starting_with(luxi, 0.0F)
    .starting_with(plasmids, 8.0F)
    .starting_with(target, ms::uniform(3.2F, 3.8F))
    .becomes(recipient, ms::when(plasmids == 0.0F));
  auto device = ms::BiopixelTrap{}
    .with_surface({.friction = 0.002F})
    .flowing(20.0F)
    .carrying(ahl, {.diffusion = 100.0F});
  return ms::Model::builder("biopixel-donors")
    .inside(device)
    .inoculate(recipient, {
      {.position = {20.0F, 0.0F, 0.8F}},
      {.position = {30.0F, 5.0F, 0.8F}, .fixed = true}
    })
    .inoculate(
      donor,
      {{.position = {40.0F, -5.0F, 0.8F}, .properties = {{plasmids, 4.0F}}}}
    )
    .mechanics({.contact_stiffness = 5000.0F, .load = ms::linear_load(8.0F, 1.0F)})
    .refreshing_degradation_every(5, 3.0F);
}
