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
//       .divides_at(ms::uniform(3.2F, 3.8F));
//   // A channel 20 wide and 120 long, and a trap 40 deep and 20 wide beside
//   // it, both 1.5 high. Media enters across the channel's lower y side.
//   auto chip = ms::Layout{.boxes = {{.low = {0, 0, 0}, .high = {20, 120, 1.5F}},
//                                    {.low = {20, 50, 0}, .high = {60, 70, 1.5F}}},
//                          .size = {60, 120},
//                          .ports = {{.side = ms::GridFace::y_lower, .speed = 20.0F},
//                                    {.side = ms::GridFace::y_upper}}}
//                   .carrying(nutrient, {.diffusion = 40, .inlet = 10});
//   auto model = ms::Model::builder("trap")
//       .inside(chip)
//       .inoculate(ecoli, {{.position = {55, 60, 0.75F}}})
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
#include "microsimulator/strain.hpp"           // IWYU pragma: export
#include "microsimulator/threads.hpp"          // IWYU pragma: export
