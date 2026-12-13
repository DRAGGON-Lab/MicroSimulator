#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Signal nutrient{"nutrient"};
  auto biofilm = ms::Strain{"biofilm"}
    .with_radius(0.5F)
    .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
    .consumes(nutrient, ms::growth_yield(0.5F))
    .divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy)
    .anchoring();
  auto device = ms::Chamber{
    .planes = {},
    .spheres = {},
    .boxes = {{
      .center = {0.0F, 0.0F, 0.0F},
      .half_extents = {40.0F, 120.0F, 3.0F},
      .coefficient = 1.0F,
      .allowed_region = ms::ConstraintRegion::inside
    }},
    .cylinders = {
      {
        .center = {-20.0F, -60.0F, 0.0F},
        .radius = 10.0F,
        .half_height = 4.0F,
        .coefficient = 1.0F,
        .allowed_region = ms::ConstraintRegion::outside
      },
      {
        .center = {20.0F, -60.0F, 0.0F},
        .radius = 10.0F,
        .half_height = 4.0F,
        .coefficient = 1.0F,
        .allowed_region = ms::ConstraintRegion::outside
      },
      {
        .center = {0.0F, 0.0F, 0.0F},
        .radius = 10.0F,
        .half_height = 4.0F,
        .coefficient = 1.0F,
        .allowed_region = ms::ConstraintRegion::outside
      },
      {
        .center = {-20.0F, 60.0F, 0.0F},
        .radius = 10.0F,
        .half_height = 4.0F,
        .coefficient = 1.0F,
        .allowed_region = ms::ConstraintRegion::outside
      },
      {
        .center = {20.0F, 60.0F, 0.0F},
        .radius = 10.0F,
        .half_height = 4.0F,
        .coefficient = 1.0F,
        .allowed_region = ms::ConstraintRegion::outside
      }
    },
    .lattice = ms::Lattice{
      .origin = {-42.0F, -118.0F, -4.5F},
      .shape = {22, 60, 4},
      .spacing = {4.0F, 4.0F, 3.0F}
    },
    .walls_block_signals = true,
    .y_flow_faces = true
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
    .washing_out_beyond(110.0F)
    .integrating(ms::SignalIntegrationKind::backward_euler)
    .advecting(ms::SignalAdvectionKind::upwind)
    .solving({
      .max_iterations = 10000,
      .absolute_tolerance = 1.0e-7F,
      .relative_tolerance = 0.00001F
    });
  return ms::Model::builder("pillar channel")
    .time_unit(ms::TimeUnit::minute)
    .inside(device)
    .inoculate(biofilm, {
      {
        .position = {-20.0F, -46.0F, 0.0F},
        .direction = {0.0F, 1.0F, 0.0F},
        .length = 3.5F,
        .fixed = true,
        .species = {},
        .properties = {}
      },
      {
        .position = {20.0F, -46.0F, 0.0F},
        .direction = {0.0F, 1.0F, 0.0F},
        .length = 3.5F,
        .fixed = true,
        .species = {},
        .properties = {}
      },
      {
        .position = {0.0F, 14.0F, 0.0F},
        .direction = {0.0F, 1.0F, 0.0F},
        .length = 3.5F,
        .fixed = true,
        .species = {},
        .properties = {}
      }
    })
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
    .resolving_flow_every(100, {
      .averaging_radius = 4.0F,
      .hindrance = 10.0F,
      .max_volume_fraction = 0.9F,
      .coupling_tolerance = 0.0F,
      .tolerance = 0.000001F,
      .max_iterations = 50000
    })
    .refreshing_degradation_every(1);
}
