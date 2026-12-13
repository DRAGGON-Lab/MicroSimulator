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
  return ms::Model::builder("conjugation")
    .time_unit(ms::TimeUnit::minute)
    .division_orientation(
      ms::planar_turn(ms::uniform(-0.001F, 0.001F), {0.0F, 0.0F, 1.0F})
    )
    .inside(device)
    .inoculate(recipient, {{
      .position = {-5.0F, 0.0F, 0.0F},
      .direction = {1.0F, 0.0F, 0.0F},
      .length = 1.9F,
      .fixed = false,
      .species = {},
      .properties = {}
    }})
    .inoculate(donor, {{
      .position = {5.0F, 0.0F, 0.0F},
      .direction = {1.0F, 0.0F, 0.0F},
      .length = 1.9F,
      .fixed = false,
      .species = {},
      .properties = {}
    }})
    .inoculate(transconjugant)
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
