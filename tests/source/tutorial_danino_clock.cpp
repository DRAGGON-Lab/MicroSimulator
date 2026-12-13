#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Signal nutrient{"nutrient"};
  const ms::Species luxi{"LuxI"};
  const ms::Signal ahl{"AHL"};
  const ms::Species aiia{"AiiA"};
  const ms::Species gfp{"GFP"};
  auto clock = ms::Strain{"clock"}
    .with_radius(0.5F)
    .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
    .expresses(
      luxi,
      25.0F * (0.02F + 8.0F * (ms::pow(ms::max(ahl, 0.0F), 3.0F) / (64.0F + ms::pow(ms::max(ahl, 0.0F), 3.0F)))) - 30.0F * ms::max(luxi, 0.0F)
    )
    .expresses(
      aiia,
      25.0F * (0.02F + 8.0F * (ms::pow(ms::max(ahl, 0.0F), 3.0F) / (64.0F + ms::pow(ms::max(ahl, 0.0F), 3.0F)))) - 7.5F * ms::max(aiia, 0.0F)
    )
    .expresses(
      gfp,
      25.0F * (0.02F + 8.0F * (ms::pow(ms::max(ahl, 0.0F), 3.0F) / (64.0F + ms::pow(ms::max(ahl, 0.0F), 3.0F)))) - 12.5F * ms::max(gfp, 0.0F)
    )
    .consumes(nutrient, ms::growth_yield(0.5F))
    .secretes(ahl, 200.0F * ms::max(luxi, 0.0F) * ms::cell::volume)
    .degrades(ahl, 25.0F * ms::max(aiia, 0.0F))
    .divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy)
    .inheriting({luxi, aiia, gfp}, ms::uniform(0.9F, 1.1F))
    .starting_with(luxi, ms::uniform(0.0F, 0.2F))
    .starting_with(aiia, ms::uniform(0.0F, 0.2F))
    .starting_with(gfp, 0.0F);
  auto device = ms::TrapChannel{
    .trap = {120.0F, 30.0F, 6.0F},
    .channel_width = 40.0F,
    .channel_length = 240.0F,
    .wall_thickness = 2.0F
  }
    .with_fluid({.viscosity = 0.001F, .density = 0.0F})
    .with_surface({.friction = 0.0F, .adhesion = {
      .strength = 0.0F,
      .stiffness = 100.0F,
      .reach = 0.05F,
      .binding_rate = 0.0F,
      .unbinding_rate = 0.0F,
      .force_scale = 0.0F,
      .sites = 1
    }})
    .flowing(20.0F)
    .carrying(
      ahl,
      {.diffusion = 10000.0F, .inlet = 0.0F, .outlet = 0.0F, .initial = 0.0F}
    )
    .carrying(
      nutrient,
      {.diffusion = 20.0F, .inlet = 10.0F, .outlet = 0.0F, .initial = 10.0F}
    )
    .washing_out_beyond(40.0F)
    .resolved_at({4.0F, 4.0F, 3.0F})
    .integrating(ms::SignalIntegrationKind::backward_euler)
    .advecting(ms::SignalAdvectionKind::upwind)
    .solving({
      .max_iterations = 10000,
      .absolute_tolerance = 1.0e-7F,
      .relative_tolerance = 0.00001F
    });
  return ms::Model::builder("danino clock")
    .time_unit(ms::TimeUnit::minute)
    .inside(device)
    .inoculate(clock, {{
      .position = {115.0F, 0.0F, 0.0F},
      .direction = {1.0F, 0.0F, 0.0F},
      .length = 3.5F,
      .fixed = false,
      .species = {},
      .properties = {}
    }})
    .mechanics({
      .contact_stiffness = 10000.0F,
      .wall_stiffness = 20000.0F,
      .axial_stiffness = 1000000.0F,
      .overlap_tolerance = 0.001F,
      .candidate_margin = 0.1F,
      .max_overlap_recovery = 0.05F,
      .max_growth_fraction = 0.25F,
      .max_iterations = 20000,
      .max_refinements = 10,
      .max_step_halvings = 12,
      .contact_parallel_sine_threshold = 0.1F,
      .contact_degeneracy_epsilon = 0.000001F,
      .constraint_degeneracy_epsilon = 0.000001F,
      .pair_resistance = 0.0F,
      .roof_modulus = 0.0F,
      .roof_poisson_ratio = 0.5F,
      .roof_footprint = 0.25F,
      .roof_friction = 0.0F
    })
    .resolving_flow_every(400, {
      .averaging_radius = 4.0F,
      .hindrance = 10.0F,
      .max_volume_fraction = 0.9F,
      .coupling_tolerance = 0.0F,
      .tolerance = 0.000001F,
      .max_iterations = 50000
    })
    .refreshing_degradation_every(10);
}
