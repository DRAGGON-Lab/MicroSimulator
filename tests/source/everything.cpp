#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

ms::ModelBuilder build() {
  const ms::Signal nutrient{"nutrient"};
  const ms::Property copies{"copies"};
  const ms::Species gfp{"GFP"};
  const ms::Signal extracellular_cue{"Extracellular cue"};
  const ms::Species ratio{"ratio"};
  const ms::Property messages{"messages"};
  const ms::Property a_pair{"a pair"};
  auto e_coli_k_12 = ms::Strain{"E. coli K-12"}
    .with_radius(0.4F)
    .grows(
      ms::monod(nutrient, {.rate = 1.5F, .half = 2.0F}) * ms::select(copies > 2.0F, 0.5F, 1.0F)
    )
    .expresses(gfp, 4.0F / (4.0F + ms::pow(gfp, 2.0F)) - -(-gfp))
    .secretes(
      extracellular_cue,
      ms::exp(ms::log(ms::min(gfp, 3.0F) + 1.0F)) + ms::max(ms::pow(2.0F, copies / 10.0F), 0.0F)
    )
    .consumes(nutrient, ms::growth_yield(0.5F))
    .degrades(extracellular_cue, ms::max(ms::abs(gfp - 1.0F), 0.0F))
    .reports(ratio, copies / 10.0F)
    .divides_after_adding(
      ms::normal(1.9F, 0.45F)
        .at_least(0.1F)
        .at_most(4.0F),
      ms::Jitter::xyz
    )
    .splitting_at(ms::uniform(0.4F, 0.6F))
    .reorienting(ms::DivisionAxis::across)
    .inheriting({gfp}, ms::uniform(0.9F, 1.1F))
    .partitioning({copies})
    .sharing({messages})
    .reacts({{messages, 1.0F}}, copies * 0.5F)
    .reacts({{messages, -2.0F}, {a_pair, 1.0F}}, messages * (messages - 1.0F))
    .anchoring()
    .swims(ms::cell::length * 0.1F)
    .tumbles_in_plane(ms::select(copies > 1.0F, 0.1F, 1.0F))
    .sticks_to(ms::Strain{"E. coli K-12"}, 4.0F)
    .sticks_to(ms::Strain{"other"}, 1.5F)
    .slows_diffusion(0.25F)
    .sheds(ms::Strain{"matrix"}, 0.5F)
    .dies_when((ms::cell::length <= 0.5F || copies != 3.0F) && copies != 5.0F)
    .starting_with(gfp, ms::Distribution(1.0F).at_least(0.0F))
    .starting_with(copies, 10.0F)
    .becomes(
      ms::Strain{"other"},
      ms::on_contact_with({ms::Strain{"other"}, ms::Strain{"E. coli K-12"}}, 0.5F, 0.2F)
    )
    .becomes(ms::Strain{"other"}, ms::when(copies < 1.0F));
  auto other = ms::Strain{"other"}
    .grows(0.25F)
    .reports(ratio, 0.0F)
    .chains(800.0F);
  auto matrix = ms::Strain{"matrix"};
  auto device = ms::Layout{
    .boxes = {
      {.low = {0.0F, 0.0F, 0.0F}, .high = {40.0F, 20.0F, 2.0F}},
      {.low = {40.0F, 5.0F, 0.0F}, .high = {80.0F, 15.0F, 2.0F}}
    },
    .size = {80.0F, 20.0F},
    .wall_thickness = 2.0F,
    .ports = {
      {
        .side = ms::GridFace::x_lower,
        .low = 0.0F,
        .high = 20.0F,
        .speed = 5.0F,
        .schedule = {.times = {1.0F, 2.0F}, .values = {8.0F, 5.0F}, .ramp = true},
        .media = {{nutrient, 10.0F}}
      },
      {.side = ms::GridFace::x_upper}
    },
    .resolved_flow = true
  }
    .with_fluid({.viscosity = 0.002F})
    .with_surface({.friction = 0.002F, .adhesion = {
      .strength = 4.0F,
      .binding_rate = 2.0F,
      .unbinding_rate = 0.1F,
      .force_scale = 4.0F,
      .sites = 3
    }})
    .carrying(nutrient, {
      .diffusion = 40.0F,
      .inlet = ms::pulse(1.0F, 10.0F, 2.0F, 4.0F),
      .outlet = 0.5F,
      .initial = 1.0F
    })
    .carrying(extracellular_cue, {
      .diffusion = 25.0F,
      .inlet = ms::InletSchedule(0.0F, {1.0F, 2.0F, 3.0F}, {1.0F, 0.5F, 0.0F}, true)
    })
    .removing_cells_where(ms::abs(ms::cell::y) > 30.0F)
    .removing_cells_where(ms::cell::z > 1.5F)
    .resolved_at({2.0F, 2.0F, 1.0F})
    .advecting(ms::SignalAdvectionKind::van_leer)
    .solving({.max_iterations = 500, .absolute_tolerance = 1.0e-9F});
  return ms::Model::builder("Everything: a \"model\"")
    .resource_name("everything")
    .describing("States a little of everything.")
    .about(
      ms::parse_json(R"json({"authors":[{"givenName":"Ada","familyName":"Lovelace"}],"license":"CC0-1.0","citations":["https://doi.org/10.1000/example"]})json")
    )
    .reference(
      ms::ReferenceSubject::model,
      "",
      "bqmodel:isDescribedBy",
      "https://doi.org/10.1000/example"
    )
    .reference(
      ms::ReferenceSubject::strain,
      "E. coli K-12",
      "bqbiol:hasTaxon",
      "https://identifiers.org/taxonomy:562"
    )
    .reference(
      ms::ReferenceSubject::species,
      "GFP",
      "bqbiol:is",
      "https://identifiers.org/uniprot:P42212"
    )
    .inside(device)
    .inoculate(e_coli_k_12, {
      {
        .position = {5.0F, 10.0F, 0.5F},
        .direction = {0.0F, 1.0F, 0.0F},
        .length = 2.5F,
        .fixed = true,
        .species = {{gfp, 2.0F}},
        .properties = {{copies, 8.0F}}
      },
      {.position = {12.5F, 4.0F, 0.5F}}
    })
    .inoculate(other)
    .inoculate(matrix)
    .mechanics({
      .overlap_tolerance = 0.002F,
      .max_iterations = 100,
      .load = ms::exponential_load(0.01F)
    })
    .solving_flow_to(0.00001F, 50000)
    .refreshing_degradation_every(20, 3.0F)
    .stepping_by(0.01F);
}
