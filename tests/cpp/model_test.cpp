#include <cassert>
#include <cmath>
#include <cstdio>
#include <filesystem>
#include <string>
#include <vector>

#include "core/model_access.hpp"
#include "microsimulator/microsimulator.hpp"

namespace {

namespace ms = microsimulator;

template <typename Function>
std::string model_error(Function&& function) {
  try {
    function();
  } catch (const ms::ModelError& error) {
    return error.what();
  }
  return {};
}

std::filesystem::path scratch(const std::string& name) {
  const auto directory = std::filesystem::temp_directory_path() / "microsimulator_model_test";
  std::filesystem::create_directories(directory);
  return directory / name;
}

ms::Model make_trap(ms::Backend backend = {}) {
  const ms::Signal nutrient{"nutrient"};
  auto ecoli = ms::Strain{"E. coli"}
                   .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
                   .consumes(nutrient, ms::growth_yield(0.5F))
                   .divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy);
  // A channel 20 wide and 120 long, and a trap 40 deep and 20 wide beside it.
  auto chip = ms::Layout{.boxes = {{.low = {0, 0, 0}, .high = {20, 120, 1.5F}},
                                   {.low = {20, 50, 0}, .high = {60, 70, 1.5F}}},
                         .size = {60, 120},
                         .ports = {{.side = ms::GridFace::y_lower, .speed = 20.0F},
                                   {.side = ms::GridFace::y_upper}}}
                  .carrying(nutrient, {.diffusion = 40, .inlet = 10, .initial = 10})
                  .removing_cells_where(ms::abs(ms::cell::y - 60.0F) > 50.0F);
  return ms::Model::builder("trap")
      .on(backend)
      .seed(42)
      .inside(chip)
      .inoculate(ecoli, {{.position = {55, 60, 0.75F}, .length = 3.5F}})
      .mechanics({.load = ms::linear_load(200.0F)})
      .resolving_flow_every(5, {.max_volume_fraction = 0.5F})
      .build();
}

void test_trap_grows_divides_and_feeds_back() {
  auto model = make_trap();
  assert(model.name() == "trap");
  assert(model.cell_count() == 1);
  assert(model.symbols().signals == std::vector<std::string>{"nutrient"});
  assert(model.symbols().properties == std::vector<std::string>{"division length"});
  const ms::Signal nutrient{"nutrient"};
  const auto field = model[nutrient];
  assert(field.shape().x > 10 && field.shape().z == 4);

  // The founder is no longer than the length drawn for it.
  const ms::Property target{"division length"};
  const auto founder = model.cells()[0];
  assert(founder[target] >= 3.2F && founder[target] <= 3.8F);
  assert(founder.length() <= founder[target]);
  assert(founder.strain() == "E. coli");

  std::size_t divisions = 0;
  bool resolved = false;
  for (int step = 0; step < 150; ++step) {
    model.step(0.02F);
    divisions += model.last_step().divisions;
    resolved = resolved || model.last_step().flow_resolved;
    assert(model.last_step().contacts.has_value());
  }
  assert(model.completed_steps() == 150);
  assert(std::abs(model.time() - 3.0) < 1.0e-4);
  assert(divisions >= 2);
  assert(model.cell_count() == 1 + divisions);
  assert(resolved);
  for (const auto cell : model.cells()) {
    assert(cell.growth_rate() > 0.0F && cell.growth_rate() < 1.0F);
    assert(cell[target] >= 3.2F && cell[target] <= 3.8F);
    assert(cell.direction().z == 0.0F);
  }
  // The cells have taken nutrient up.
  float least = 10.0F;
  for (const auto level : model[nutrient].data()) {
    least = std::min(least, level);
  }
  assert(least < 10.0F);
}

void test_runs_repeat_and_resume_exactly() {
  const auto whole = scratch("whole.json");
  const auto half = scratch("half.json");
  const auto resumed = scratch("resumed.json");
  auto reference = make_trap();
  const auto report =
      reference.run({.steps = 120, .dt = 0.02F, .output = whole, .overwrite = true});
  assert(report.completed_steps == 120);
  assert(report.stop_reason == ms::StopReason::step_limit);
  assert(report.cell_count == reference.cell_count());

  auto first = make_trap();
  first.run({.steps = 60, .dt = 0.02F, .output = half, .overwrite = true});
  auto second = ms::Model::load(half);
  assert(second.completed_steps() == 60);
  assert(second.name() == "trap");
  second.run({.steps = 60, .dt = 0.02F, .output = resumed, .overwrite = true});

  // A model resumed from its checkpoint reaches the state of one that never
  // stopped, and its definition survives the round trip.
  const auto expected = microsimulator::detail::ModelAccess::simulation(reference).checkpoint();
  const auto actual = microsimulator::detail::ModelAccess::simulation(second).checkpoint();
  assert(expected.world.cells.size() == actual.world.cells.size());
  for (std::size_t index = 0; index < expected.world.cells.size(); ++index) {
    const auto& left = expected.world.cells[index];
    const auto& right = actual.world.cells[index];
    assert(left.id == right.id);
    assert(left.position.x == right.position.x && left.position.y == right.position.y);
    assert(left.length == right.length);
    assert(left.properties == right.properties);
  }
  assert(expected.signal_grid->levels == actual.signal_grid->levels);
  assert(ms::model_definition_to_json(second.definition()) ==
         ms::model_definition_to_json(reference.definition()));

  // The file refuses to be overwritten unless asked.
  bool refused = false;
  try {
    reference.run({.steps = 1, .dt = 0.02F, .output = whole});
  } catch (const std::runtime_error&) {
    refused = true;
  }
  assert(refused);
}

void test_periodic_checkpoints_and_cell_count_stop() {
  const auto output = scratch("periodic.json");
  auto model = make_trap();
  const auto report = model.run({.steps = 400,
                                 .dt = 0.02F,
                                 .output = output,
                                 .checkpoint_every = 25,
                                 .until_cells = 4,
                                 .overwrite = true});
  assert(report.stop_reason == ms::StopReason::cell_count);
  assert(report.cell_count >= 4);
  assert(report.completed_steps < 400);
  assert(report.periodic_checkpoints.size() == report.completed_steps / 25);
  assert(report.periodic_checkpoints.front().filename() == "periodic.step-00000025.json");
  const auto document = ms::load_checkpoint(output);
  const auto* run = document.provenance.find("run");
  assert(run != nullptr && run->find("stop_reason")->as_string() == "cell_count");
  assert(ms::detail::channel_metadata(document).signals->at(0) == "nutrient");
}

void test_dish_colony_without_signals() {
  auto colony = ms::Strain{"colony"}.grows(1.0F).divides_at(ms::uniform(3.2F, 3.8F));
  auto model = ms::Model::builder("dish")
                   .inside(ms::Dish{.radius = 30.0F, .height = 2.0F})
                   .inoculate(colony, {{.position = {0, 0, 0}}, {.position = {5, 0, 0}}})
                   .build();
  model.run({.steps = 100, .dt = 0.02F});
  assert(model.cell_count() >= 6);
  for (const auto cell : model.cells()) {
    assert(std::hypot(cell.position().x, cell.position().y) < 30.0F);
    assert(cell.growth_rate() == 1.0F);
  }
}

void test_uneven_division_draws_each_fraction_from_the_strain() {
  const auto colony = [](std::uint64_t seed) {
    auto cell = ms::Strain{"cell"}
                    .grows(1.0F)
                    .divides_at(4.0F, ms::Jitter::none)
                    .splitting_at(ms::uniform(0.2F, 0.4F));
    auto model = ms::Model::builder("uneven")
                     .seed(seed)
                     .inoculate(cell, {{.position = {0, 0, 0}, .length = 3.9F}})
                     .without_mechanics()
                     .build();
    // The founder passes its division length in the first step, and the
    // rules divide it in the second.
    model.step(0.05F);
    model.step(0.05F);
    return model;
  };
  const auto model = colony(7);
  assert(model.cell_count() == 2);
  // The daughters share what the two new caps leave of the parent's
  // centerline, the one at its lower end taking the drawn share.
  const auto lower = model.cells()[0].position().x < model.cells()[1].position().x ? 0U : 1U;
  const auto first = model.cells()[lower].length();
  const auto second = model.cells()[1U - lower].length();
  // The daughters have grown for one step since, from these lengths.
  const auto born = [](float length) { return ((length + 1.0F) / 1.05F) - 1.0F; };
  const auto fraction = born(first) / (born(first) + born(second));
  assert(fraction >= 0.2F && fraction <= 0.4F);
  assert(colony(7).cells()[lower].length() == first);
  assert(colony(8).cells()[lower].length() != first);

  // The rule is part of the definition a document holds.
  const auto document = ms::model_definition_to_json(model.definition());
  assert(ms::model_definition_from_json(document).strains[0].rules().division_fraction->second ==
         0.4F);

  // A draw that could reach zero or one divides nothing a cell could be.
  for (const auto& fraction_rule :
       {ms::Distribution{0.0F}, ms::uniform(0.5F, 1.0F), ms::normal(0.5F, 0.1F)}) {
    auto rules = ms::Strain{"cell"}.grows(1.0F).rules();
    rules.division_fraction = fraction_rule;
    bool rejected = false;
    try {
      static_cast<void>(
          ms::Model::builder("uneven").inoculate(ms::Strain::from_rules(rules), {{}}).build());
    } catch (const ms::ModelError& error) {
      rejected = error.path() == ".strains[0].divisionFraction";
    }
    assert(rejected);
  }
  static_cast<void>(
      ms::Strain{"cell"}.splitting_at(ms::normal(0.5F, 0.1F).at_least(0.3F).at_most(0.7F)));
}

void test_species_inheritance_reports_and_degradation() {
  const ms::Signal ahl{"AHL"};
  const ms::Species luxi{"LuxI"};
  const ms::Species shown{"shown"};
  ms::Chamber bath;
  bath.lattice =
      ms::Lattice{.origin = {-8, -8, -2}, .shape = {.x = 9, .y = 9, .z = 3}, .spacing = {2, 2, 2}};
  auto clock = ms::Strain{"clock"}
                   .grows(0.5F)
                   .expresses(luxi, 2.0F - luxi)
                   .secretes(ahl, 4.0F * luxi * ms::cell::volume)
                   .degrades(ahl, 3.0F * luxi)
                   .reports(shown, luxi * 2.0F)
                   .divides_at(ms::uniform(3.0F, 3.4F))
                   .inheriting({luxi}, ms::noisy(0.5F, 0.5F))
                   .starting_with(luxi, 1.0F);
  auto model = ms::Model::builder("clock")
                   .inside(bath.carrying(ahl, {.diffusion = 1.0F}))
                   .inoculate(clock, {{.position = {0, 0, 0}, .length = 2.0F}})
                   .without_mechanics()
                   .build();
  assert((model.symbols().species == std::vector<std::string>{"LuxI", "shown"}));
  assert(model.cells()[0][luxi] == 1.0F);
  assert(model.cells()[0][shown] == 2.0F);
  model.step(0.01F);
  const auto after = model.cells()[0];
  assert(after[luxi] > 1.0F);
  assert(std::abs(after[shown] - 2.0F * after[luxi]) < 1.0e-5F);
  // The cells secrete AHL, and their biomass gives the grid a loss rate.
  float total = 0.0F;
  for (const auto level : model[ahl].data()) {
    total += level;
  }
  assert(total > 0.0F);
  const auto& reaction =
      microsimulator::detail::ModelAccess::simulation(model).signal_grid()->spec().reaction;
  assert(reaction.has_value());
  float loss = 0.0F;
  for (const auto rate : reaction->loss_rates) {
    assert(rate >= 0.0F);
    loss += rate;
  }
  assert(loss > 0.0F);

  // Each daughter starts with half of what the parent held.
  while (model.cell_count() == 1) {
    model.step(0.02F);
  }
  assert(model.last_step().divisions == 1);
  const auto parent_level = model.cells()[0][luxi];
  assert(std::abs(model.cells()[0][luxi] - model.cells()[1][luxi]) < 1.0e-6F);
  assert(parent_level > 0.0F);
}

void test_strains_change_on_contact_and_partition_counts() {
  const ms::Property copies_a{"copies a"};
  const ms::Property copies_b{"copies b"};
  const ms::Strain donor = ms::Strain{"donor"}.grows(1.0F).divides_at(ms::uniform(3.4F, 3.6F));
  const ms::Strain transconjugant =
      ms::Strain{"transconjugant"}.grows(1.0F).divides_at(ms::uniform(3.4F, 3.6F));
  const ms::Strain recipient =
      ms::Strain{"recipient"}
          .grows(1.0F)
          .divides_at(ms::uniform(3.4F, 3.6F))
          .partitioning({copies_a, copies_b})
          .starting_with(copies_a, 6.0F)
          .starting_with(copies_b, 2.0F)
          .becomes(transconjugant, ms::on_contact_with({donor, transconjugant}, 1.0e6F));
  auto model = ms::Model::builder("conjugation")
                   .inoculate(recipient, {{.position = {-1.9F, 0, 0}, .length = 3.0F}})
                   .inoculate(donor, {{.position = {1.9F, 0, 0}, .length = 3.0F}})
                   .inoculate(transconjugant)
                   .build();
  assert(model.cell_count(recipient) == 1);
  model.step(0.02F);
  // The two founders touch end to end, so the recipient changes at once.
  assert(model.last_step().transitions == 1);
  assert(model.cell_count(recipient) == 0);
  assert(model.cell_count(transconjugant) == 1);
  assert(model.cell_count(donor) == 1);

  ms::Model alone = ms::Model::builder("plasmids")
                        .seed(7)
                        .inoculate(ms::Strain{"host"}
                                       .grows(1.0F)
                                       .divides_at(ms::uniform(3.4F, 3.6F))
                                       .partitioning({copies_a, copies_b})
                                       .starting_with(copies_a, 6.0F)
                                       .starting_with(copies_b, 2.0F),
                                   {{.position = {0, 0, 0}, .length = 3.0F}})
                        .build();
  while (alone.cell_count() < 16) {
    alone.step(0.02F);
  }
  float total_a = 0.0F;
  float total_b = 0.0F;
  bool uneven = false;
  for (const auto cell : alone.cells()) {
    // Every cell keeps eight copies in all, whatever their kinds.
    assert(cell[copies_a] + cell[copies_b] == 8.0F);
    assert(cell[copies_a] == std::round(cell[copies_a]));
    uneven = uneven || cell[copies_a] != 6.0F;
    total_a += cell[copies_a];
    total_b += cell[copies_b];
  }
  assert(uneven);
  assert(total_a + total_b == 8.0F * static_cast<float>(alone.cell_count()));
}

void test_condition_transition_death_and_inlet_schedule() {
  const ms::Signal inducer{"inducer"};
  const ms::Strain induced = ms::Strain{"induced"}.dies_when(ms::cell::length > 100.0F);
  const ms::Strain naive = ms::Strain{"naive"}.becomes(induced, ms::when(inducer > 2.0F));
  ms::Chamber channel;
  channel.lattice =
      ms::Lattice{.origin = {-4, -4, -1}, .shape = {.x = 5, .y = 5, .z = 2}, .spacing = {2, 2, 2}};
  channel.ports = {{.side = ms::GridFace::y_lower, .speed = 0.0F}, {.side = ms::GridFace::y_upper}};
  auto model = ms::Model::builder("induction")
                   .inside(channel.carrying(
                       inducer, {.diffusion = 50.0F, .inlet = ms::pulse(0.0F, 20.0F, 0.1F, 10.0F)}))
                   .inoculate(naive, {{.position = {0, 0, 0}}})
                   .inoculate(induced)
                   .without_mechanics()
                   .build();
  model.run({.steps = 5, .dt = 0.02F});
  assert(model.cell_count(naive) == 1);
  model.run({.steps = 200, .dt = 0.02F});
  assert(model.cell_count(induced) == 1);
  // The inlet medium stands across the whole lower y face.
  const auto& boundary =
      microsimulator::detail::ModelAccess::simulation(model).signal_grid()->spec().y_lower;
  assert(boundary.patches.size() == 1 && boundary.patches[0].values == std::vector<float>{20.0F});

  auto dying = ms::Model::builder("death")
                   .inoculate(ms::Strain{"mortal"}.grows(1.0F).dies_when(ms::cell::length > 4.0F),
                              {{.position = {0, 0, 0}}, {.position = {0, 9, 0}, .length = 1.0F}})
                   .build();
  dying.run({.steps = 20, .dt = 0.02F});
  assert(dying.cell_count() == 1);
}

// A port holds what it states until its schedule begins and the last listed
// value after it ends. Between two listed times it keeps the first value, or
// follows the straight line to the second.
void test_port_schedule() {
  ms::Port port;
  port.speed = 5.0F;
  port.pressure = 9.0F;
  const auto at = [&](double time) { return ms::detail::port_value(port, time); };
  assert(at(1.0) == 5.0F);
  port.schedule = {.times = {1.0F, 2.0F, 4.0F}, .values = {10.0F, -2.0F, 6.0F}};
  assert(at(0.999) == 5.0F && at(1.0) == 10.0F && at(1.999) == 10.0F);
  assert(at(2.0) == -2.0F && at(3.0) == -2.0F && at(4.0) == 6.0F && at(100.0) == 6.0F);
  port.schedule.ramp = true;
  assert(at(0.999) == 5.0F && at(1.0) == 10.0F && at(1.25) == 7.0F);
  assert(at(2.0) == -2.0F && at(2.5) == 0.0F && at(4.0) == 6.0F && at(100.0) == 6.0F);
  port.speed.reset();
  assert(at(0.0) == 9.0F);
}

// How many of a thousand cells change over a time of one half, each beside one
// neighbor across `gap`, at the rate 2. The neighbor lies above the cell and
// crosses it at the angle of `sine`.
std::size_t changed_across(float gap, int steps, float sine = 0.0F, float length = 2.0F,
                           float reach = 0.2F) {
  constexpr int pairs = 1000;
  const ms::Strain changed{"changed"};
  const ms::Strain source{"source"};
  const ms::Strain target =
      ms::Strain{"target"}.becomes(changed, ms::on_contact_with({source}, 2.0F, reach));
  std::vector<ms::Founder> targets;
  std::vector<ms::Founder> sources;
  for (int pair = 0; pair < pairs; ++pair) {
    const auto x = 10.0F * static_cast<float>(pair % 40);
    const auto y = 10.0F * static_cast<float>(pair / 40);
    // Rods along each other have two contact points and are one neighbor.
    targets.push_back({.position = {x, y, 0}, .length = length, .fixed = true});
    sources.push_back({.position = {x, y, 1.0F + gap},
                       .direction = {std::sqrt(1.0F - (sine * sine)), sine, 0},
                       .length = length,
                       .fixed = true});
  }
  auto model = ms::Model::builder("pairs")
                   .inside(ms::Environment{ms::Chamber{}})
                   .inoculate(target, targets)
                   .inoculate(source, sources)
                   .inoculate(changed)
                   .build();
  for (int step = 0; step < steps; ++step) {
    model.step(0.5F / static_cast<float>(steps));
  }
  return model.cell_count(changed);
}

void test_change_on_contact_fades_with_the_gap() {
  // The chance is 1 - exp(-rate * share * time), within four deviations of the
  // count of a thousand draws, whatever the step.
  const auto close = [](std::size_t count, double share) {
    const auto chance = 1.0 - std::exp(-2.0 * share * 0.5);
    return std::abs(static_cast<double>(count) - (1000.0 * chance)) <
           4.0 * std::sqrt(1000.0 * chance * (1.0 - chance));
  };
  for (const auto steps : {1, 10}) {
    assert(close(changed_across(-0.05F, steps), 1.0));
    assert(close(changed_across(0.0F, steps), 1.0));
    assert(close(changed_across(0.1F, steps), 0.5));
    assert(close(changed_across(0.15F, steps), 0.25));
    assert(changed_across(0.21F, steps) == 0);
    // The gap is where the two come nearest, which for long cells that cross
    // at a small angle is not where their contact points are.
    assert(close(changed_across(0.0F, steps, 0.06F, 8.0F, 0.02F), 1.0));
    assert(close(changed_across(0.01F, steps, 0.06F, 8.0F, 0.02F), 0.5));
  }
}

// How many particles four hundred cells shed in a step that are held at a
// height between a floor and a roof one away from the middle. A cell sheds
// three, level with its center, if each finds room.
std::size_t particles_shed_at(float height) {
  const ms::Strain matrix = ms::Strain{"matrix"}.with_radius(0.5F);
  ms::BoxConstraintInit walls;
  walls.half_extents = {200.0F, 200.0F, 1.0F};
  walls.allowed_region = ms::ConstraintRegion::inside;
  ms::Chamber chamber;
  chamber.boxes = {walls};
  std::vector<ms::Founder> founders;
  for (int index = 0; index < 400; ++index) {
    founders.push_back({.position = {static_cast<float>(10 * (index % 20)) - 95.0F,
                                     static_cast<float>(10 * (index / 20)) - 95.0F, height},
                        .length = 2.0F,
                        .fixed = true});
  }
  auto model = ms::Model::builder("ledge")
                   .seed(7)
                   .inside(ms::Environment{chamber})
                   .inoculate(ms::Strain{"cell"}.with_radius(0.5F).sheds(matrix, 1000.0F), founders)
                   .inoculate(matrix)
                   .stepping_by(0.001F)
                   .build();
  model.step(0.001F);
  return model.cell_count(matrix);
}

void test_shedding_fades_into_a_wall() {
  assert(particles_shed_at(0.5F) == 1200);
  // A place is kept half the time, and one in 256 particles is dropped after
  // eight.
  const auto halfway = particles_shed_at(0.75F);
  assert(halfway < 1200 && halfway > 1180);
  // One place in ten is kept. The count is within four deviations.
  const auto chance = 1.0 - std::pow(0.9, 8);
  assert(std::abs(static_cast<double>(particles_shed_at(0.95F)) - (1200.0 * chance)) <
         4.0 * std::sqrt(1200.0 * chance * (1.0 - chance)));
  // On either side of the surface next to nothing is shed.
  assert(particles_shed_at(0.9999F) < 10);
  assert(particles_shed_at(1.0001F) == 0);
}

// A held cell stays over the place its founder is attached at, which lies
// anywhere along the founder.
void test_anchored_lineage_keeps_its_place() {
  const auto biofilm = ms::Strain{"biofilm"}
                           .grows(1.0F)
                           .divides_at(3.0F, ms::Jitter::none)
                           .splitting_at(ms::uniform(0.3F, 0.7F))
                           .anchoring();
  bool before = false;
  bool after = false;
  for (std::uint64_t seed = 0; seed < 16; ++seed) {
    auto model = ms::Model::builder("place")
                     .seed(seed)
                     .inoculate(biofilm, {{.position = {2, 1, 0}, .length = 2.9F, .fixed = true}})
                     .build();
    const auto place = model.cells()[0][ms::Property{"anchor x"}];
    assert(std::abs(place - 2.0F) <= 0.5F * 2.9F + 0.5F);
    before = before || place < 2.0F;
    after = after || place > 2.0F;
    while (model.cell_count() < 8) {
      model.step(0.02F);
      std::size_t held = 0;
      for (const auto cell : model.cells()) {
        if (cell.fixed()) {
          ++held;
          assert(std::abs(cell.position().x - place) <= (0.5F * cell.length()) + 0.5F + 1.0e-4F);
        }
      }
      assert(held == 1);
    }
  }
  assert(before && after);
}

void test_anchored_lineage_stays_and_releases_its_daughters() {
  auto biofilm = ms::Strain{"biofilm"}.grows(1.0F).divides_at(ms::uniform(3.2F, 3.6F)).anchoring();
  auto model = ms::Model::builder("anchor")
                   .inoculate(biofilm, {{.position = {2, 1, 0}, .length = 3.0F, .fixed = true}})
                   .build();
  while (model.cell_count() < 8) {
    model.step(0.02F);
  }
  std::size_t fixed = 0;
  for (const auto cell : model.cells()) {
    if (cell.fixed()) {
      ++fixed;
      // The one fixed cell has stayed within a cell length of its anchor.
      assert(std::hypot(cell.position().x - 2.0F, cell.position().y - 1.0F) < 4.0F);
    }
  }
  assert(fixed == 1);

  // A model with no strain carries its medium alone.
  const ms::Signal dye{"dye"};
  ms::Chamber bath;
  bath.lattice = ms::Lattice{.origin = {0, 0, 0}, .shape = {.x = 4, .y = 4, .z = 1}};
  auto empty = ms::Model::builder("bath")
                   .inside(bath.carrying(dye, {.diffusion = 1.0F, .initial = 2.0F}))
                   .build();
  empty.run({.steps = 3, .dt = 0.01F});
  assert(empty.cell_count() == 0);
  assert(empty[dye](1, 1, 0) == 2.0F);
}

void test_declaration_errors_name_what_was_written() {
  const ms::Signal nutrient{"nutrient"};
  const ms::Species gfp{"gfp"};
  const ms::Property target{"target"};
  const auto build = [](const ms::Strain& strain, ms::Environment environment = {}) {
    return model_error([&] {
      static_cast<void>(
          ms::Model::builder("broken").inside(std::move(environment)).inoculate(strain).build());
    });
  };
  assert(build(ms::Strain{"E. coli"}.grows(ms::monod(nutrient))) ==
         "strain 'E. coli' grows: it reads signal 'nutrient', which no device carries");
  assert(build(ms::Strain{"E. coli"}.consumes(nutrient, 1.0F)) ==
         "strain 'E. coli' exchanges signal 'nutrient', which no device carries");
  assert(build(ms::Strain{"E. coli"}.reacts({}, 1.0F)) ==
         "a reaction of strain 'E. coli' changes nothing");
  assert(build(ms::Strain{"E. coli"}.reacts({{target, 0.5F}}, 1.0F)) ==
         "a reaction of strain 'E. coli' changes 'target' by an amount that is not a whole number");
  const ms::Strain coli{"E. coli"};
  assert(build(ms::Strain{"E. coli"}.sticks_to(ms::Strain{"S. mutans"}, 1.0F)) ==
         "strain 'E. coli' holds on to 'S. mutans', which the model does not inoculate");
  assert(build(ms::Strain{"E. coli"}.sticks_to(coli, 1.0e3F)) ==
         "cells hold on to each other harder than a contact can pull: the force must stay below "
         "0.1 of the contact stiffness");
  assert(model_error([&] {
           static_cast<void>(ms::Model::builder("broken")
                                 .without_mechanics()
                                 .inoculate(ms::Strain{"E. coli"}.sticks_to(coli, 1.0F))
                                 .build());
         }) == "strain 'E. coli' holds on to other cells, which needs the model's mechanics");
  assert(build(ms::Strain{"E. coli"}.partitioning({target}).sharing({target})) ==
         "strain 'E. coli' both copies and shares out 'target' at division");
  assert(build(ms::Strain{"E. coli"}.grows(ms::cell::volume_change_rate)) ==
         "strain 'E. coli' grows: it reads the volume change rate, which exists only inside a "
         "step's rates");
  assert(build(ms::Strain{"E. coli"}.becomes(ms::Strain{"ghost"}, ms::when(ms::cell::x > 0))) ==
         "strain 'E. coli' becomes 'ghost', which the model does not inoculate");
  assert(build(ms::Strain{"E. coli"}.expresses(gfp, 1.0F).reports(gfp, 2.0F)) ==
         "strain 'E. coli' both expresses and reports 'gfp'");
  assert(model_error([] {
           const ms::Strain twice{"twice"};
           static_cast<void>(
               ms::Model::builder("double").inoculate(twice).inoculate(twice).build());
         }) == "strain 'twice' is named twice");
  assert(!model_error([] { static_cast<void>(ms::Strain{""}); }).empty());
  assert(!model_error([] { static_cast<void>(ms::uniform(2.0F, 1.0F)); }).empty());
  assert(!model_error([] { static_cast<void>(ms::growth_yield(0.0F)); }).empty());
}

void test_definition_json_round_trip() {
  const auto model = make_trap();
  const auto encoded = ms::model_definition_to_json(model.definition());
  const auto text = ms::canonical_json(encoded);
  const auto decoded = ms::model_definition_from_json(ms::parse_json(text));
  assert(ms::model_definition_to_json(decoded) == encoded);
  assert(ms::normalize_document(encoded) == encoded);
  assert(encoded.find("kind")->as_string() == "Model");
  assert(encoded.find("apiVersion")->as_string() == ms::document_api_version);

  // A run holds the model inline, and resolves to itself.
  const auto run = ms::run_definition_to_json(model.run_definition());
  assert(run.find("kind")->as_string() == "Run");
  assert(ms::normalize_document(run) == run);
  assert(ms::run_definition_to_json(ms::resolve_document(run)) == run);
  assert(*run.find("spec")->find("model")->find("spec") == *encoded.find("spec"));

  // A document that states only a name normalizes to every default, and a
  // model built from nothing but defaults writes the same document.
  const auto sparse = ms::parse_json(
      R"({"apiVersion": "microsimulator.org/v1alpha1", "kind": "Model",
          "metadata": {"name": "empty"}})");
  const auto defaults = ms::normalize_document(sparse);
  assert(ms::normalize_document(defaults) == defaults);
  ms::ModelDefinition empty;
  empty.name = "empty";
  assert(ms::model_definition_to_json(empty) == defaults);

  // A run document's own settings win over its model's.
  const auto stated = ms::parse_json(
      R"({"apiVersion": "microsimulator.org/v1alpha1", "kind": "Run",
          "metadata": {"name": "colony-seed-7"},
          "spec": {"model": {"metadata": {"name": "colony"},
                             "spec": {"strains": [{"name": "cell", "founders": [{}]}],
                                      "numerics": {"timeStep": 0.05}}},
                   "seed": "7", "timeStep": 0.1, "stop": {"steps": 3.0}}})");
  const auto resolved = ms::resolve_document(stated);
  assert(resolved.seed == 7 && resolved.stop.steps == 3U);
  assert(resolved.model.time_step == 0.05F);
  ms::Model built(resolved);
  assert(built.definition().seed == 7 && built.definition().time_step == 0.1F);
  assert(built.cell_count() == 1);
  assert(built.run_definition().resource_name == "colony-seed-7");

  const auto rejects = [](std::string_view text, std::string_view path) {
    try {
      static_cast<void>(ms::resolve_document(ms::parse_json(text)));
    } catch (const ms::JsonError& error) {
      return std::string_view(error.what()).starts_with(std::string(path) + ": ");
    }
    return false;
  };
  assert(rejects(R"({"name": "x"})", "$"));
  assert(rejects(R"({"apiVersion": "microsimulator.org/v1", "kind": "Model",
                     "metadata": {"name": "x"}})",
                 "$.apiVersion"));
  assert(rejects(R"({"apiVersion": "microsimulator.org/v1alpha1", "kind": "Model",
                     "metadata": {"name": "Not A Name"}})",
                 "$.metadata.name"));
  assert(rejects(R"({"apiVersion": "microsimulator.org/v1alpha1", "kind": "Model",
                     "metadata": {"name": "x"}, "spec": {"strains": [{"name": "a", "growht": 1}]}})",
                 "$.spec.strains[0]"));
  assert(rejects(R"({"apiVersion": "microsimulator.org/v1alpha1", "kind": "Model",
                     "metadata": {"name": "x"},
                     "spec": {"numerics": {"signals": {"solver": {"maxIterations": 0}}}}})",
                 "$.spec.numerics.signals.solver.maxIterations"));
  assert(rejects(R"({"apiVersion": "microsimulator.org/v1alpha1", "kind": "Run",
                     "metadata": {"name": "x"}, "spec": {"seed": "7"}})",
                 "$.spec"));
  assert(rejects(R"({"apiVersion": "microsimulator.org/v1alpha1", "kind": "Run",
                     "metadata": {"name": "x"}, "spec": {"model": {}, "seed": 7}})",
                 "$.spec.seed"));

  // Saving omits schema defaults. Reading and normalizing restores the full model.
  const auto file = scratch("trap.model.json");
  ms::write_document(file, encoded);
  const auto saved = ms::read_document(file);
  assert(saved == ms::compact_document(encoded));
  assert(ms::normalize_document(saved) == encoded);

  // Validation reports where a document goes wrong: a member the reader
  // rejects, and a rule the model cannot run.
  assert(ms::validate_document(encoded).empty());
  assert(ms::validate_document(run).empty());
  assert(ms::validate_document(stated).empty());
  const auto issues = [](std::string_view text) {
    return ms::validate_document(ms::parse_json(text));
  };
  const auto misspelled = issues(R"({"apiVersion": "microsimulator.org/v1alpha1", "kind": "Model",
                 "metadata": {"name": "x"}, "spec": {"strains": [{"name": "a", "growht": 1}]}})");
  assert(misspelled.size() == 1 && misspelled[0].path == "$.spec.strains[0]" &&
         misspelled[0].message == "unknown keys ['growht']");
  const auto unfed = issues(R"({"apiVersion": "microsimulator.org/v1alpha1", "kind": "Model",
                 "metadata": {"name": "x"},
                 "spec": {"strains": [{"name": "a"},
                                      {"name": "b", "growth": {"signal": "nutrient"}}]}})");
  assert(unfed.size() == 1 && unfed[0].path == "$.spec.strains[1].growth");
  assert(unfed[0].message.find("which no device carries") != std::string::npos);
  const auto inline_run = issues(R"({"apiVersion": "microsimulator.org/v1alpha1", "kind": "Run",
                 "metadata": {"name": "x"},
                 "spec": {"model": {"spec": {"strains": [{"name": "a"}, {"name": "a"}]}}}})");
  assert(inline_run.size() == 1 && inline_run[0].path == "$.spec.model.spec.strains[1].name");

  // Each spec, and the path of what stops it, or nothing for one that runs.
  const std::vector<std::pair<std::string, std::string_view>> specs{
      // A founder that names a species twice.
      {R"({"strains": [{"name": "c", "founders": [{"species": [{"name": "a", "value": 1}, {"name": "a", "value": 2}]}]}]})",
       "$.spec.strains[0].founders[0].species[1].name"},
      // A port that names a signal twice.
      {R"({"environment": {"device": {"type": "Layout", "boxes": [{"low": [0, 0, 0], "high": [10, 10, 2]}], "size": [10, 10], "ports": [{"low": 1, "high": 2, "media": [{"name": "s", "value": 1}, {"name": "s", "value": 1}]}]}, "media": [{"signal": "s", "diffusion": 1}]}})",
       "$.spec.environment.device.ports[0].media[1].name"},
      // A normal distribution with a negative deviation.
      {R"({"strains": [{"name": "c", "initialSpecies": [{"name": "a", "value": {"type": "Normal", "mean": 1, "deviation": -1}}]}]})",
       "$.spec.strains[0].initialSpecies[0].value"},
      // A distribution whose bounds are reversed.
      {R"({"strains": [{"name": "c", "inheritance": [{"name": "a", "value": {"type": "Constant", "value": 3, "minimum": 2, "maximum": 1}}]}]})",
       "$.spec.strains[0].inheritance[0].value"},
      // A transition with no trigger.
      {R"({"strains": [{"name": "c", "transitions": [{"target": "c"}]}]})",
       "$.spec.strains[0].transitions[0]"},
      // A negative inlet concentration.
      {R"({"environment": {"media": [{"signal": "s", "diffusion": 1, "inlet": {"initial": -1}}]}})",
       "$.spec.environment.media[0].inlet"},
      // A negative outlet concentration.
      {R"({"environment": {"media": [{"signal": "s", "outlet": -1}]}})",
       "$.spec.environment.media[0]"},
      // A lattice spacing of zero.
      {R"({"numerics": {"lattice": {"spacing": [1, 0, 1]}}})", "$.spec.numerics.lattice.spacing"},
      // A negative solver tolerance.
      {R"({"numerics": {"signals": {"solver": {"absoluteTolerance": -1}}}})",
       "$.spec.numerics.signals.solver"},
      // A strain named twice.
      {R"({"strains": [{"name": "cell", "founders": [{}]}, {"name": "cell", "founders": [{}]}]})",
       "$.spec.strains[1].name"},
      // Mechanics with no stiffness.
      {R"({"mechanics": {"contactStiffness": 0}})", "$.spec.mechanics"},
      // A contact solve with no iterations.
      {R"({"numerics": {"contact": {"maxIterations": 0}}})", "$.spec.mechanics"},
      // A stall load below the free load.
      {R"({"mechanics": {"load": {"freeLoad": 2, "stallLoad": 1}}})", "$.spec.mechanics"},
      // Flow re-solved in a dish.
      {R"({"numerics": {"flow": {"resolveInterval": 5}}, "environment": {"device": {"type": "Dish"}, "media": [{"signal": "s", "diffusion": 1}]}})",
       "$.spec.numerics.flow.resolveInterval"},
      // Flow re-solved with no media.
      {R"({"numerics": {"flow": {"resolveInterval": 5}}, "environment": {"device": {"type": "Layout", "boxes": [{"low": [0, 0, 0], "high": [10, 10, 2]}], "size": [10, 10], "ports": [{"side": "YLower", "speed": 5}, {"side": "YUpper"}]}}})",
       "$.spec.numerics.flow.resolveInterval"},
      // A chamber that carries signals with no lattice.
      {R"({"environment": {"media": [{"signal": "s", "diffusion": 1}]}})", "$.spec"},
      // A strain that degrades a signal no medium carries.
      {R"({"strains": [{"name": "c", "degradation": [{"name": "s", "value": 1}]}]})",
       "$.spec.strains[0].degradation"},
      // A reaction by half a molecule.
      {R"({"strains": [{"name": "c", "reactions": [{"changes": [{"name": "n", "value": 0.5}], "propensity": 1}]}]})",
       "$.spec.strains[0].reactions"},
      // A reaction whose propensity reads a signal no medium carries.
      {R"({"strains": [{"name": "c", "reactions": [{"changes": [{"name": "n", "value": 1}], "propensity": {"signal": "x"}}]}]})",
       "$.spec.strains[0].reactions"},
      // A property both copied and shared out.
      {R"({"strains": [{"name": "c", "partitions": [["n"]], "shares": ["n"]}]})",
       "$.spec.strains[0].shares"},
      // An exchange that reads a property.
      {R"({"strains": [{"name": "c", "exchange": [{"name": "s", "value": {"property": "p"}}]}], "environment": {"device": {"type": "Layout", "boxes": [{"low": [0, 0, 0], "high": [10, 10, 2]}], "size": [10, 10], "ports": [{"side": "YLower", "speed": 5}, {"side": "YUpper"}]}, "media": [{"signal": "s", "diffusion": 1}]}})",
       ""},
      // A death that reads a signal no medium carries.
      {R"({"strains": [{"name": "c", "death": {"signal": "x"}}]})", "$.spec.strains[0].death"},
      // A division condition that reads a signal no medium carries.
      {R"({"strains": [{"name": "c", "divisionCondition": {"signal": "x"}}]})",
       "$.spec.strains[0].divisionCondition"},
      // A removal that reads a signal no medium carries.
      {R"({"environment": {"removal": {"signal": "x"}}})", "$.spec.environment.removal"},
      // A transition whose condition reads a signal no medium carries.
      {R"({"strains": [{"name": "c", "transitions": [{"target": "c", "condition": {"signal": "x"}}]}]})",
       "$.spec.strains[0].transitions"},
      // A reserved property in a partition.
      {R"({"strains": [{"name": "c", "partitions": [["anchor x"]]}]})",
       "$.spec.strains[0].partitions"},
      // A reserved property on a founder.
      {R"({"strains": [{"name": "c", "founders": [{"properties": [{"name": "anchor z", "value": 1}]}]}]})",
       "$.spec.strains[0].founders"},
      // A port that carries a signal no medium carries.
      {R"({"environment": {"device": {"type": "Layout", "boxes": [{"low": [0, 0, 0], "high": [10, 10, 2]}], "size": [10, 10], "ports": [{"low": 1, "high": 5, "speed": 1, "media": [{"name": "x", "value": 1}]}, {"side": "YUpper", "low": 1, "high": 5}]}, "media": [{"signal": "s", "diffusion": 1}]}})",
       "$.spec"},
      // An empty model.
      {R"({})", ""},
      // Mechanics that are off, whatever they state.
      {R"({"mechanics": {"enabled": false, "contactStiffness": -1}})", ""},
      // Flow re-solved in a channel with flow.
      {R"({"numerics": {"flow": {"resolveInterval": 5}}, "environment": {"device": {"type": "Layout", "boxes": [{"low": [0, 0, 0], "high": [10, 10, 2]}], "size": [10, 10], "ports": [{"side": "YLower", "speed": 5}, {"side": "YUpper"}]}, "media": [{"signal": "s", "diffusion": 1}]}})",
       ""},
      // Flow re-solved through a chamber's ports.
      {R"({"numerics": {"flow": {"resolveInterval": 5}}, "environment": {"device": {"type": "Chamber", "lattice": {"shape": [4, 4, 2]}, "ports": [{"side": "YLower", "speed": 5}, {"side": "YUpper"}]}, "media": [{"signal": "s", "diffusion": 1}]}})",
       ""},
      // A division condition beside a division length.
      {R"({"strains": [{"name": "c", "divisionLength": {"type": "Constant", "value": 3}, "divisionCondition": {"op": "Greater", "args": [{"cell": "Length"}, 3]}}]})",
       "$.spec.strains[0].divisionCondition"},
      // A reference to the division length.
      {R"({"strains": [{"name": "c", "divisionLength": {"type": "Constant", "value": 3}}], "references": [{"subject": {"type": "Property", "name": "division length"}, "qualifier": "bqbiol:is", "resource": "https://example.org/length"}]})",
       ""},
      // A count written as a real.
      {R"({"numerics": {"contact": {"maxIterations": 5}}})", ""},
  };
  for (const auto& [spec, path] : specs) {
    const auto found = issues(R"({"apiVersion": "microsimulator.org/v1alpha1", "kind": "Model",
                   "metadata": {"name": "x"}, "spec": )" +
                              spec + "}");
    assert(found.empty() == path.empty() && (path.empty() || found[0].path == path));
  }

  bool rejected = false;
  try {
    static_cast<void>(ms::Model::load(scratch("missing.json")));
  } catch (const std::exception&) {
    rejected = true;
  }
  assert(rejected);
}

}  // namespace

// A run's own stop rule, cadence, output, and time step run it, and whoever
// starts the run may give each in its place.
void test_run_options_follow_the_run_and_its_overrides() {
  auto run = make_trap().run_definition();
  const auto refused = [&run](const ms::RunOverrides& overrides) {
    return model_error([&] { (void)ms::run_options(run, "documents", overrides); });
  };
  assert(refused({}) == "a step count is required unless the run states stop.steps");
  assert(refused({.steps = 4}) == "an output path is required unless the run states one");
  assert(refused({.steps = 4, .output = "out.json"}) ==
         "a time step is required unless the model or run states one");

  run.stop = {.steps = 200, .cell_count = 64};
  run.checkpoint_every = 50;
  run.output = "results/trap.json";
  run.time_step = 0.05F;
  const auto stated = ms::run_options(run, "documents");
  assert(stated.steps == 200 && stated.until_cells == 64 && stated.checkpoint_every == 50);
  assert(stated.dt == 0.05F && !stated.overwrite && stated.report_every == 0);
  assert(stated.output == std::filesystem::path("documents") / "results" / "trap.json");

  const auto given = ms::run_options(run, "documents",
                                     {.steps = 8,
                                      .dt = 0.1F,
                                      .output = "elsewhere.json",
                                      .checkpoint_every = 0,
                                      .until_cells = 2,
                                      .overwrite = true,
                                      .report_every = 4});
  assert(given.steps == 8 && given.until_cells == 2 && given.checkpoint_every == 0);
  assert(given.dt == 0.1F && given.overwrite && given.report_every == 4);
  assert(given.output == "elsewhere.json");
}

void test_coating_checks_before_document_export() {
  const ms::Signal bare{"EPS"};
  const auto eps = bare.with_coating(2, 0.05F, 0, {});
  const auto other = eps.with_coating(2, 0.05F, 0, {}, false);
  ms::RunDefinition run;
  run.model.name = "identity";
  run.model.environment.carrying(eps, {.diffusion = 1});
  run.model.strains.emplace_back("source").secretes(bare, 1);
  run.model.strains.emplace_back("sink").degrades(eps, 1);
  (void)ms::model_definition_to_json(run.model);
  (void)ms::run_definition_to_json(run);

  // Exporting a definition need not instantiate a Model. Reject before
  // the codec drops material data from the strain references.
  run.model.strains.back().consumes(other, 1).consumes(bare, 2);
  const auto message = "conflicting coating definitions for 'EPS'";
  assert(model_error([&] { (void)ms::model_definition_to_json(run.model); }) == message);
  assert(model_error([&] { (void)ms::run_definition_to_json(run); }) == message);
}

int main() {
  test_coating_checks_before_document_export();
  test_trap_grows_divides_and_feeds_back();
  test_runs_repeat_and_resume_exactly();
  test_periodic_checkpoints_and_cell_count_stop();
  test_dish_colony_without_signals();
  test_uneven_division_draws_each_fraction_from_the_strain();
  test_species_inheritance_reports_and_degradation();
  test_strains_change_on_contact_and_partition_counts();
  test_condition_transition_death_and_inlet_schedule();
  test_port_schedule();
  test_change_on_contact_fades_with_the_gap();
  test_shedding_fades_into_a_wall();
  test_anchored_lineage_keeps_its_place();
  test_anchored_lineage_stays_and_releases_its_daughters();
  test_declaration_errors_name_what_was_written();
  test_definition_json_round_trip();
  test_run_options_follow_the_run_and_its_overrides();
  return 0;
}
