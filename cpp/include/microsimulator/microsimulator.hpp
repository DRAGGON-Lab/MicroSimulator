#pragma once

// MicroSimulator: microbial populations, flow, and solute transport in
// microfluidic devices.
//
// A model is declared from strains and a device and assembled by a builder:
//
//   namespace ms = microsimulator;
//
//   const ms::Signal nutrient{"nutrient"};
//   auto ecoli = ms::Strain{"E. coli"}
//       .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
//       .consumes(nutrient, ms::growth_yield(0.5F))
//       .divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy);
//   auto chip = ms::TrapChannel{}.flowing(20.0F).carrying(nutrient, {.diffusion = 40, .inlet =
//   10}); auto model = ms::Model::builder("trap")
//       .inside(chip)
//       .inoculate(ecoli, {{.position = {35, 0, 0}}})
//       .build();
//   model.run({.steps = 1000, .dt = 0.02F, .output = "trap.json"});

#include "microsimulator/analysis.hpp"         // IWYU pragma: export
#include "microsimulator/checkpoint_file.hpp"  // IWYU pragma: export
#include "microsimulator/design.hpp"           // IWYU pragma: export
#include "microsimulator/environment.hpp"      // IWYU pragma: export
#include "microsimulator/expression.hpp"       // IWYU pragma: export
#include "microsimulator/masks.hpp"            // IWYU pragma: export
#include "microsimulator/model.hpp"            // IWYU pragma: export
#include "microsimulator/replay.hpp"           // IWYU pragma: export
#include "microsimulator/sbml.hpp"             // IWYU pragma: export
#include "microsimulator/scene.hpp"            // IWYU pragma: export
#include "microsimulator/session.hpp"          // IWYU pragma: export
#include "microsimulator/simulation.hpp"       // IWYU pragma: export
#include "microsimulator/strain.hpp"           // IWYU pragma: export
#include "microsimulator/threads.hpp"          // IWYU pragma: export
