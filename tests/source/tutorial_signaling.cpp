#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Species signal_inside{"signal inside"};
  const ms::Signal signal_{"signal"};
  auto cell_ = ms::Strain{"cell"}
    .with_radius(0.5F)
    .grows(2.0F)
    .expresses(
      signal_inside,
      1.0F + 0.1F * (signal_ - signal_inside) * ms::cell::surface_area / 64.0F
    )
    .consumes(signal_, 0.1F * (signal_ - signal_inside) * ms::cell::surface_area)
    .divides_at(ms::uniform(2.5F, 3.0F), ms::Jitter::xy);
  auto device = ms::Chamber{
    .planes = {
      {
        .point = {0.0F, -16.0F, 0.0F},
        .inward_normal = {0.0F, 1.0F, 0.0F},
        .coefficient = 1.0F
      },
      {
        .point = {0.0F, 16.0F, 0.0F},
        .inward_normal = {0.0F, -1.0F, 0.0F},
        .coefficient = 1.0F
      }
    },
    .spheres = {},
    .boxes = {},
    .cylinders = {},
    .lattice = ms::Lattice{
      .origin = {-128.0F, -18.0F, -8.0F},
      .shape = {64, 10, 12},
      .spacing = {4.0F, 4.0F, 4.0F}
    },
    .walls_block_signals = false,
    .y_flow_faces = false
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
    .flowing(0.0F)
    .carrying(
      signal_,
      {.diffusion = 10.0F, .inlet = 0.0F, .outlet = 0.0F, .initial = 0.0F}
    )
    .integrating(ms::SignalIntegrationKind::crank_nicolson)
    .advecting(ms::SignalAdvectionKind::upwind)
    .solving({
      .max_iterations = 10000,
      .absolute_tolerance = 1.0e-12F,
      .relative_tolerance = 0.00001F
    });
  return ms::Model::builder("signaling single_gene")
    .time_unit(ms::TimeUnit::minute)
    .inside(device)
    .inoculate(cell_, {{
      .position = {0.0F, 0.0F, 0.0F},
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
    .refreshing_degradation_every(1);
}
