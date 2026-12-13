#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Signal nutrient{"nutrient"};
  auto e_coli = ms::Strain{"E. coli"}
    .with_radius(0.5F)
    .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
    .consumes(nutrient, ms::growth_yield(0.5F))
    .divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy);
  auto device = ms::TrapChannel{
    .trap = {40.0F, 20.0F, 1.5F},
    .channel_width = 20.0F,
    .channel_length = 120.0F,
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
      nutrient,
      {.diffusion = 40.0F, .inlet = 10.0F, .outlet = 0.0F, .initial = 10.0F}
    )
    .washing_out_beyond(50.0F)
    .resolved_at({2.0F, 2.0F, 0.75F})
    .integrating(ms::SignalIntegrationKind::backward_euler)
    .advecting(ms::SignalAdvectionKind::upwind)
    .solving({
      .max_iterations = 10000,
      .absolute_tolerance = 1.0e-7F,
      .relative_tolerance = 0.00001F
    });
  return ms::Model::builder("microfluidic trap")
    .time_unit(ms::TimeUnit::minute)
    .inside(device)
    .inoculate(e_coli, {{
      .position = {35.0F, 0.0F, 0.0F},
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
      .load = ms::linear_load(200.0F),
      .contact_parallel_sine_threshold = 0.1F,
      .contact_degeneracy_epsilon = 0.000001F,
      .constraint_degeneracy_epsilon = 0.000001F,
      .pair_resistance = 0.0F,
      .roof_modulus = 0.0F,
      .roof_poisson_ratio = 0.5F,
      .roof_footprint = 0.25F,
      .roof_friction = 0.0F
    })
    .resolving_flow_every(5, {
      .averaging_radius = 4.0F,
      .hindrance = 10.0F,
      .max_volume_fraction = 0.5F,
      .coupling_tolerance = 0.0F,
      .tolerance = 0.000001F,
      .max_iterations = 50000
    })
    .refreshing_degradation_every(1);
}
