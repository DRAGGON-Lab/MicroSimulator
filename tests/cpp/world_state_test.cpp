#include <algorithm>
#include <cassert>
#include <cmath>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

#include "core/simulation.hpp"

namespace {

bool close(float left, float right, float tolerance = 1.0e-6F) {
  return std::abs(left - right) <= tolerance;
}

void test_growth_uses_stable_ids() {
  microsimulator::Simulation simulation;
  microsimulator::CellInit initial;
  initial.length = 4.0F;
  initial.radius = 0.5F;
  initial.growth_rate = 0.25F;

  const auto id = simulation.add_cell(initial);
  simulation.step(0.5F);

  assert(id == 1);
  assert(simulation.cell_count() == 1);
  assert(close(simulation.cell(id).length, 4.625F));
  assert(std::abs(simulation.time() - 0.5) <= 1.0e-12);
  simulation.validate();
}

void test_invalid_growth_result_is_rejected_atomically() {
  for (const auto [growth_rate, dt] : {std::pair{-2.0F, 1.0F}, std::pair{1.0e30F, 1.0e30F}}) {
    microsimulator::Simulation simulation;
    microsimulator::CellInit stable;
    stable.length = 2.0F;
    stable.growth_rate = 0.5F;
    microsimulator::CellInit unstable;
    unstable.position = {5.0F, 0.0F, 0.0F};
    unstable.length = 4.0F;
    unstable.growth_rate = growth_rate;
    const auto stable_id = simulation.add_cell(stable);
    const auto unstable_id = simulation.add_cell(unstable);

    bool rejected = false;
    try {
      simulation.step(dt);
    } catch (const std::runtime_error&) {
      rejected = true;
    }
    assert(rejected);
    assert(simulation.cell(stable_id).length == 2.0F);
    assert(simulation.cell(unstable_id).length == 4.0F);
    assert(simulation.time() == 0.0);
    simulation.validate();
  }
}

void test_division_reuses_slot_but_not_identity() {
  microsimulator::Simulation simulation;
  microsimulator::CellInit initial;
  initial.position = {2.0F, 3.0F, 0.0F};
  initial.direction = {2.0F, 0.0F, 0.0F};
  initial.length = 4.0F;
  initial.radius = 0.5F;
  initial.growth_rate = 0.75F;
  initial.cell_type = 7;

  const auto parent = simulation.add_cell(initial);
  const auto [first, second] = simulation.divide(parent);
  const auto first_cell = simulation.cell(first);
  const auto second_cell = simulation.cell(second);

  assert(simulation.cell_count() == 2);
  assert(first == 2);
  assert(second == 3);
  assert(first_cell.slot == 0);
  assert(second_cell.slot == 1);
  assert(close(first_cell.length, 1.5F));
  assert(close(second_cell.length, 1.5F));
  assert(close(first_cell.position.x, 0.75F));
  assert(close(second_cell.position.x, 3.25F));
  assert(first_cell.cell_type == 7);
  assert(close(first_cell.growth_rate, 0.75F));
  assert(simulation.lineage_parent(first) == parent);
  assert(simulation.lineage_parent(second) == parent);

  bool parent_is_gone = false;
  try {
    static_cast<void>(simulation.cell(parent));
  } catch (const std::out_of_range&) {
    parent_is_gone = true;
  }
  assert(parent_is_gone);
  simulation.validate();
}

void test_division_preserves_capsule_extent() {
  microsimulator::Simulation simulation(
      {.backend = microsimulator::Backend::cpu(), .species_count = 2});
  microsimulator::CellInit initial;
  initial.position = {2.0F, 3.0F, 0.0F};
  initial.direction = {2.0F, 0.0F, 0.0F};
  initial.length = 6.0F;
  initial.radius = 0.5F;
  initial.species = {2.0F, 3.0F};

  const auto parent = simulation.add_cell(initial);
  const auto [first, second] = simulation.divide(parent);
  const auto first_cell = simulation.cell(first);
  const auto second_cell = simulation.cell(second);

  assert(close(first_cell.length, 2.5F));
  assert(close(second_cell.length, 2.5F));
  assert(close(first_cell.position.x, 0.25F));
  assert(close(second_cell.position.x, 3.75F));
  assert(first_cell.species == initial.species);
  assert(second_cell.species == initial.species);
  assert(close(first_cell.position.x - (first_cell.length * 0.5F), -1.0F));
  assert(close(second_cell.position.x + (second_cell.length * 0.5F), 5.0F));
  assert(close((second_cell.position.x - (second_cell.length * 0.5F)) -
                   (first_cell.position.x + (first_cell.length * 0.5F)),
               1.0F));
  assert(simulation.lineage_parent(first) == parent);
  assert(simulation.lineage_parent(second) == parent);
  simulation.validate();
}

void test_uneven_division_shares_the_centerline_by_its_fraction() {
  microsimulator::Simulation simulation;
  microsimulator::CellInit initial;
  initial.position = {2.0F, 3.0F, 0.0F};
  initial.direction = {2.0F, 0.0F, 0.0F};
  initial.length = 6.0F;
  initial.radius = 0.5F;

  const auto parent = simulation.add_cell(initial);
  const auto [first, second] = simulation.divide(parent, 0.25F);
  const auto first_cell = simulation.cell(first);
  const auto second_cell = simulation.cell(second);

  assert(close(first_cell.length, 1.25F));
  assert(close(second_cell.length, 3.75F));
  assert(close(first_cell.position.x, -0.375F));
  assert(close(second_cell.position.x, 3.125F));
  // The outer tips are the parent's, and the inner caps touch.
  assert(close(first_cell.position.x - (first_cell.length * 0.5F), -1.0F));
  assert(close(second_cell.position.x + (second_cell.length * 0.5F), 5.0F));
  assert(close((second_cell.position.x - (second_cell.length * 0.5F)) -
                   (first_cell.position.x + (first_cell.length * 0.5F)),
               1.0F));
  simulation.validate();
}

void test_a_fraction_outside_zero_and_one_divides_nothing() {
  microsimulator::Simulation simulation;
  microsimulator::CellInit initial;
  initial.length = 6.0F;
  const auto parent = simulation.add_cell(initial);

  for (const auto fraction : {0.0F, 1.0F, -0.25F, 1.25F, std::numeric_limits<float>::quiet_NaN()}) {
    bool rejected = false;
    try {
      static_cast<void>(simulation.divide(parent, fraction));
    } catch (const std::invalid_argument&) {
      rejected = true;
    }
    assert(rejected);
    assert(simulation.cell_count() == 1);
    assert(close(simulation.cell(parent).length, 6.0F));
  }
  simulation.validate();
}

void test_invalid_state_fails_explicitly() {
  microsimulator::Simulation simulation;
  microsimulator::CellInit invalid;
  invalid.radius = 0.0F;

  bool rejected = false;
  try {
    static_cast<void>(simulation.add_cell(invalid));
  } catch (const std::invalid_argument&) {
    rejected = true;
  }
  assert(rejected);

  rejected = false;
  try {
    simulation.step(-0.1F);
  } catch (const std::invalid_argument&) {
    rejected = true;
  }
  assert(rejected);
}

void test_geometry_can_be_updated_by_stable_id() {
  microsimulator::Simulation simulation;
  const auto first = simulation.add_cell(microsimulator::CellInit{});
  const auto second = simulation.add_cell(microsimulator::CellInit{});
  simulation.set_cell_geometry(second, {1.0F, 2.0F, 3.0F}, {0.0F, 2.0F, 0.0F}, 4.0F);

  assert(simulation.cell(first).slot == 0);
  const auto updated = simulation.cell(second);
  assert(updated.id == second);
  assert(updated.slot == 1);
  assert(close(updated.position.x, 1.0F));
  assert(close(updated.position.y, 2.0F));
  assert(close(updated.position.z, 3.0F));
  assert(close(updated.direction.y, 1.0F));
  assert(close(updated.length, 4.0F));
}

void test_fixed_state_is_mutable_persistent_and_inherited() {
  microsimulator::Simulation simulation;
  microsimulator::CellInit initial;
  initial.length = 4.0F;
  initial.growth_rate = 0.25F;
  initial.fixed = true;
  const auto parent = simulation.add_cell(initial);

  assert(simulation.cell(parent).fixed);
  simulation.set_cell_fixed(parent, false);
  assert(!simulation.cell(parent).fixed);
  simulation.set_cell_fixed(parent, true);
  simulation.step(0.5F);
  assert(close(simulation.cell(parent).length, 4.625F));

  const auto [first, second] = simulation.divide(parent);
  assert(simulation.cell(first).fixed);
  assert(simulation.cell(second).fixed);
  const auto checkpoint = simulation.checkpoint();
  microsimulator::Simulation restored(checkpoint, microsimulator::Backend::cpu());
  assert(restored.cell(first).fixed);
  assert(restored.cell(second).fixed);
  restored.validate();
}

void test_removal_backfills_slots_and_keeps_lineage() {
  microsimulator::WorldState state(0, 2);
  microsimulator::CellInit cell;
  cell.species = {1.0F, 2.0F};
  const auto first = state.add_cell(cell);
  cell.position = {5.0F, 0.0F, 0.0F};
  cell.species = {3.0F, 4.0F};
  const auto second = state.add_cell(cell);
  cell.position = {9.0F, 0.0F, 0.0F};
  cell.species = {5.0F, 6.0F};
  const auto third = state.add_cell(cell);
  const auto daughters = state.divide(first);

  state.remove_cell(second);
  assert(state.size() == 3);
  assert(!state.contains(second));
  assert(state.contains(third));
  const auto moved = state.cell(daughters.second);
  assert(moved.slot == 1);
  const auto untouched = state.cell(third);
  assert(untouched.slot == 2);
  assert(untouched.position.x == 9.0F);
  assert(untouched.species[0] == 5.0F);
  assert(state.lineage_parent(daughters.first) == first);

  const auto checkpoint = state.checkpoint();
  checkpoint.validate();
  const microsimulator::WorldState restored(checkpoint);
  assert(restored.size() == 3);
  assert(restored.lineage_parent(daughters.second) == first);

  bool rejected = false;
  try {
    state.remove_cell(second);
  } catch (const std::exception&) {
    rejected = true;
  }
  assert(rejected);
  state.validate();
}

void test_properties_are_inherited_moved_and_restored() {
  microsimulator::Simulation simulation(
      {.backend = microsimulator::Backend::cpu(), .species_count = 1, .property_count = 2});
  assert(simulation.property_count() == 2);
  microsimulator::CellInit initial;
  initial.length = 6.0F;
  initial.species = {4.0F};
  initial.properties = {3.5F, -1.0F};
  const auto parent = simulation.add_cell(initial);
  const auto unset = simulation.add_cell({.position = {0.0F, 5.0F, 0.0F}});
  assert((simulation.cell(unset).properties == std::vector<float>{0.0F, 0.0F}));

  // Growth dilutes species and leaves properties as they are.
  simulation.step(0.1F);
  assert(simulation.cell(parent).species[0] < 4.0F);
  assert((simulation.cell(parent).properties == std::vector<float>{3.5F, -1.0F}));

  const auto [first, second] = simulation.divide(parent);
  assert((simulation.cell(first).properties == std::vector<float>{3.5F, -1.0F}));
  assert((simulation.cell(second).properties == std::vector<float>{3.5F, -1.0F}));
  simulation.set_property(second, 0, 9.0F);
  simulation.set_properties(unset, std::vector<float>{1.0F, 2.0F});
  assert((simulation.cell(second).properties == std::vector<float>{9.0F, -1.0F}));
  assert((simulation.cell(first).properties == std::vector<float>{3.5F, -1.0F}));

  // Removal moves the last cell's row into the freed slot.
  simulation.remove_cell(first);
  assert((simulation.cell(second).properties == std::vector<float>{9.0F, -1.0F}));
  assert((simulation.cell(unset).properties == std::vector<float>{1.0F, 2.0F}));

  const microsimulator::Simulation restored(simulation.checkpoint(),
                                            microsimulator::Backend::cpu());
  assert(restored.property_count() == 2);
  assert((restored.cell(second).properties == std::vector<float>{9.0F, -1.0F}));

  bool rejected = false;
  try {
    simulation.set_property(second, 2, 0.0F);
  } catch (const std::out_of_range&) {
    rejected = true;
  }
  assert(rejected);
  rejected = false;
  try {
    simulation.add_cell({.properties = {1.0F}});
  } catch (const std::invalid_argument&) {
    rejected = true;
  }
  assert(rejected);
  simulation.validate();
}

void test_unavailable_backends_do_not_fall_back() {
  assert(microsimulator::backend_device_count(microsimulator::BackendKind::cpu) == 1);
  assert(microsimulator::backend_available(microsimulator::BackendKind::cpu, 0));
  assert(!microsimulator::backend_available(microsimulator::BackendKind::cpu, 1));
  bool invalid_cpu_device_rejected = false;
  try {
    microsimulator::Simulation simulation(
        {.backend = {.kind = microsimulator::BackendKind::cpu, .device_index = 1}});
  } catch (const std::out_of_range&) {
    invalid_cpu_device_rejected = true;
  }
  assert(invalid_cpu_device_rejected);

  for (const auto backend :
       {microsimulator::BackendKind::metal, microsimulator::BackendKind::cuda}) {
    if (microsimulator::backend_available(backend)) {
      microsimulator::Simulation simulation({.backend = {.kind = backend}});
      assert(simulation.backend_info().kind == backend);
      assert(simulation.backend_info().device_index == 0);
      assert(microsimulator::backend_device_count(backend) >= 1);
      continue;
    }
    bool rejected = false;
    try {
      microsimulator::Simulation simulation({.backend = {.kind = backend}});
    } catch (const std::runtime_error&) {
      rejected = true;
    }
    assert(rejected);
  }
}

}  // namespace

// The cells of a chain from its lower end to its upper, by its joints.
std::vector<microsimulator::CellId> chain_from(const microsimulator::WorldState& state,
                                               microsimulator::CellId first) {
  std::vector<microsimulator::CellId> chain{first};
  for (;;) {
    const auto joints = state.joints();
    const auto next = std::ranges::find(joints, chain.back(), &microsimulator::Joint::cell);
    if (next == joints.end()) {
      return chain;
    }
    chain.push_back(next->next);
  }
}

void test_joined_daughters_keep_a_chain_in_order() {
  microsimulator::WorldState state;
  const auto founder = state.add_cell({.length = 16.0F});
  const auto [low, high] = state.divide(founder, 0.5F, true);
  // The first daughter of the upper cell takes the joint to the lower one,
  // and the second daughter of the lower cell takes the joint to the upper.
  const auto [third, fourth] = state.divide(high, 0.5F, true);
  const auto [first, second] = state.divide(low, 0.5F, true);
  assert((chain_from(state, first) == std::vector{first, second, third, fourth}));
  float behind = -INFINITY;
  for (const auto id : chain_from(state, first)) {
    const auto cell = state.cell(id);
    assert(cell.position.x > behind);
    behind = cell.position.x;
  }
  const microsimulator::WorldState restored(state.checkpoint());
  assert((chain_from(restored, first) == std::vector{first, second, third, fourth}));

  // Daughters that part leave the joints of their parent in place.
  const auto [fifth, sixth] = state.divide(second, 0.5F);
  assert((chain_from(state, first) == std::vector{first, fifth}));
  assert((chain_from(state, sixth) == std::vector{sixth, third, fourth}));
  // A chain parts where a cell leaves it.
  state.remove_cell(third);
  assert((chain_from(state, sixth) == std::vector{sixth}));
  assert(state.joints().size() == 1);

  bool rejected = false;
  try {
    state.set_joints({{.cell = first, .next = fourth}, {.cell = sixth, .next = fourth}});
  } catch (const std::invalid_argument&) {
    rejected = true;
  }
  assert(rejected);
}

int main() {
  test_joined_daughters_keep_a_chain_in_order();
  test_growth_uses_stable_ids();
  test_invalid_growth_result_is_rejected_atomically();
  test_division_reuses_slot_but_not_identity();
  test_division_preserves_capsule_extent();
  test_uneven_division_shares_the_centerline_by_its_fraction();
  test_a_fraction_outside_zero_and_one_divides_nothing();
  test_invalid_state_fails_explicitly();
  test_geometry_can_be_updated_by_stable_id();
  test_fixed_state_is_mutable_persistent_and_inherited();
  test_removal_backfills_slots_and_keeps_lineage();
  test_properties_are_inherited_moved_and_restored();
  test_unavailable_backends_do_not_fall_back();
  return 0;
}
