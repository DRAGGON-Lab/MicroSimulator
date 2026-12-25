#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Species gfp{"GFP"};
  const ms::Species luxi{"LuxI"};
  auto recipient = ms::Strain{"recipient"}
    .with_radius(0.45F)
    .grows(0.3F)
    .reports(gfp, 0.0F)
    .divides_after_adding(3.5F)
    .inheriting({luxi}, ms::uniform(0.9F, 1.1F))
    .becomes(
      ms::Strain{"donor"},
      ms::on_contact_with({ms::Strain{"donor"}}, 1.0F, 0.1F)
    );
  const ms::Signal ahl{"AHL"};
  const ms::Property target{"target"};
  const ms::Property plasmids{"plasmids"};
  auto donor = ms::Strain{"donor"}
    .with_radius(0.45F)
    .grows(0.25F)
    .expresses(luxi, 1.5F)
    .secretes(ahl, 0.1F * luxi)
    .degrades(ahl, 0.05F)
    .reports(gfp, ms::min(ahl, 1.0F))
    .divides_when(ms::cell::length >= target, ms::Jitter::xyz)
    .partitioning({plasmids})
    .anchoring()
    .dies_when(plasmids < 1.0F)
    .starting_with(luxi, 0.0F)
    .starting_with(plasmids, 8.0F)
    .starting_with(target, ms::uniform(3.2F, 3.8F))
    .becomes(recipient, ms::when(plasmids == 0.0F));
  auto device = ms::Layout{
    .boxes = {
      {.low = {0.0F, 0.0F, 0.0F}, .high = {100.0F, 300.0F, 10.0F}},
      {.low = {100.0F, 100.0F, 0.0F}, .high = {185.0F, 200.0F, 1.65F}}
    },
    .size = {185.0F, 300.0F},
    .ports = {{.speed = 20.0F}, {.side = ms::GridFace::y_upper}}
  }
    .with_surface({.friction = 0.002F})
    .carrying(ahl, {.diffusion = 100.0F});
  return ms::Model::builder("biopixel-donors")
    .inside(device)
    .inoculate(recipient, {
      {.position = {120.0F, 150.0F, 0.8F}},
      {.position = {130.0F, 155.0F, 0.8F}, .fixed = true}
    })
    .inoculate(
      donor,
      {{.position = {140.0F, 145.0F, 0.8F}, .properties = {{plasmids, 4.0F}}}}
    )
    .mechanics({.contact_stiffness = 5000.0F, .load = ms::linear_load(8.0F, 1.0F)})
    .refreshing_degradation_every(5, 3.0F);
}
