#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Species a_fraction{"A fraction"};
  const ms::Property a_copies{"A copies"};
  const ms::Species b_fraction{"B fraction"};
  const ms::Property b_copies{"B copies"};
  auto both_plasmids = ms::Strain{"both plasmids"}
    .with_radius(0.5F)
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
    .with_radius(0.5F)
    .grows(1.0F)
    .reports(a_fraction, a_copies / 10.0F)
    .reports(b_fraction, b_copies / 10.0F)
    .divides_at(ms::uniform(3.5F, 4.0F))
    .partitioning({a_copies, b_copies});
  auto b_only = ms::Strain{"B only"}
    .with_radius(0.5F)
    .grows(1.0F)
    .reports(a_fraction, a_copies / 10.0F)
    .reports(b_fraction, b_copies / 10.0F)
    .divides_at(ms::uniform(3.5F, 4.0F))
    .partitioning({a_copies, b_copies});
  auto device = ms::Substrate{}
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
    .flowing(0.0F)
    .integrating(ms::SignalIntegrationKind::backward_euler)
    .advecting(ms::SignalAdvectionKind::upwind)
    .solving({
      .max_iterations = 10000,
      .absolute_tolerance = 1.0e-7F,
      .relative_tolerance = 0.00001F
    });
  return ms::Model::builder("plasmid segregation")
    .time_unit(ms::TimeUnit::minute)
    .division_orientation(
      ms::planar_turn(ms::uniform(-0.001F, 0.001F), {0.0F, 0.0F, 1.0F})
    )
    .inside(device)
    .inoculate(both_plasmids, {{
      .position = {0.0F, 0.0F, 0.0F},
      .direction = {1.0F, 0.0F, 0.0F},
      .length = 3.5F,
      .fixed = false,
      .species = {},
      .properties = {}
    }})
    .inoculate(a_only)
    .inoculate(b_only)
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
    .refreshing_degradation_every(1);
}
