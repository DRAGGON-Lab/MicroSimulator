#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <tuple>

#include "../find_contacts.hpp"
#include "core/simulation.hpp"
#include "microsimulator/contact_graph.hpp"

namespace {

bool close(float actual, float expected, float tolerance = 1.0e-5F) {
  return std::abs(actual - expected) <= tolerance;
}

microsimulator::CellId add_capsule(microsimulator::WorldState& state, microsimulator::Vec3 center,
                                   microsimulator::Vec3 axis, float length = 2.0F,
                                   float radius = 0.5F) {
  microsimulator::CellInit cell;
  cell.position = center;
  cell.direction = axis;
  cell.length = length;
  cell.radius = radius;
  return state.add_cell(cell);
}

void test_separated_capsules_have_no_contact() {
  microsimulator::WorldState state;
  add_capsule(state, {0.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F});
  add_capsule(state, {4.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F});

  const auto graph = microsimulator::test::find_cell_contacts(state);
  assert(graph.cell_count() == 2);
  assert(graph.empty());
  assert(graph.incident_contact_indices(0).empty());
  assert(graph.incident_contact_indices(1).empty());
}

void test_end_on_contact_has_signed_separation() {
  microsimulator::WorldState state;
  add_capsule(state, {0.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F});
  add_capsule(state, {2.9F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F});

  const auto graph = microsimulator::test::find_cell_contacts(state);
  assert(graph.size() == 1);
  const auto& contact = graph.contacts().front();
  assert(contact.first_id == 1);
  assert(contact.second_id == 2);
  assert(contact.ordinal == 0);
  assert(close(contact.signed_separation, -0.1F));
  assert(close(contact.normal.x, 1.0F));
  assert(close(contact.point_on_first.x, 1.5F));
}

void test_parallel_overlap_uses_two_contacts() {
  microsimulator::WorldState state;
  add_capsule(state, {0.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F}, 4.0F);
  add_capsule(state, {0.0F, 0.8F, 0.0F}, {1.0F, 0.0F, 0.0F}, 4.0F);

  const auto graph = microsimulator::test::find_cell_contacts(state);
  assert(graph.size() == 2);
  const auto contacts = graph.contacts();
  assert(contacts[0].ordinal == 0);
  assert(contacts[1].ordinal == 1);
  assert(close(contacts[0].point_on_first.x, -2.0F));
  assert(close(contacts[1].point_on_first.x, 2.0F));
  for (const auto& contact : contacts) {
    assert(close(contact.signed_separation, -0.2F));
    assert(close(contact.normal.y, 1.0F));
  }
  assert(graph.incident_contact_indices(0).size() == 2);
  assert(graph.incident_contact_indices(1).size() == 2);
  assert(graph.neighbor_ids(0).size() == 1);
  assert(graph.neighbor_ids(0).front() == 2);
  assert(graph.neighbor_ids(1).size() == 1);
  assert(graph.neighbor_ids(1).front() == 1);
}

void test_neighbors_use_sorted_stable_ids_after_division() {
  microsimulator::WorldState state;
  const auto parent = add_capsule(state, {0.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F}, 4.0F);
  const auto neighbor = add_capsule(state, {0.0F, 0.8F, 0.0F}, {1.0F, 0.0F, 0.0F}, 4.0F);
  const auto [first_daughter, second_daughter] = state.divide(parent);

  const auto graph = microsimulator::test::find_cell_contacts(state);
  assert(state.cell(first_daughter).slot == 0);
  assert(first_daughter > neighbor);
  assert(second_daughter > first_daughter);
  assert(graph.neighbor_ids(0).size() == 2);
  assert(graph.neighbor_ids(0)[0] == neighbor);
  assert(graph.neighbor_ids(0)[1] == second_daughter);

  const auto neighbor_slot = state.cell(neighbor).slot;
  assert(graph.neighbor_ids(neighbor_slot).size() == 2);
  assert(graph.neighbor_ids(neighbor_slot)[0] == first_daughter);
  assert(graph.neighbor_ids(neighbor_slot)[1] == second_daughter);
}

void test_neighbor_lookup_checks_slot_bounds() {
  const microsimulator::ContactGraph graph(0, {});
  bool rejected = false;
  try {
    static_cast<void>(graph.neighbor_ids(0));
  } catch (const std::out_of_range&) {
    rejected = true;
  }
  assert(rejected);
}

void test_skew_and_coincident_contacts_have_finite_normals() {
  microsimulator::WorldState skew;
  add_capsule(skew, {0.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F});
  add_capsule(skew, {0.0F, 0.0F, 0.0F}, {0.0F, 1.0F, 0.0F});
  const auto skew_graph = microsimulator::test::find_cell_contacts(skew);
  const auto skew_contact = skew_graph.contacts().front();
  assert(close(skew_contact.normal.z, 1.0F));
  assert(close(microsimulator::norm(skew_contact.normal), 1.0F));

  microsimulator::WorldState coincident;
  add_capsule(coincident, {0.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F}, 4.0F);
  add_capsule(coincident, {0.0F, 0.0F, 0.0F}, {-1.0F, 0.0F, 0.0F}, 4.0F);
  const auto graph = microsimulator::test::find_cell_contacts(coincident);
  const auto contacts = graph.contacts();
  assert(contacts.size() == 2);
  for (const auto& contact : contacts) {
    assert(std::isfinite(contact.normal.x));
    assert(std::isfinite(contact.normal.y));
    assert(std::isfinite(contact.normal.z));
    assert(close(microsimulator::norm(contact.normal), 1.0F));
    assert(close(contact.signed_separation, -1.0F));
  }
}

// What a pair's contacts push the second capsule with, in units of the contact
// stiffness: the force and the moment about its center.
struct Push {
  std::array<double, 6> parts{};
};

Push push_on_second(const microsimulator::Vec3& center, const microsimulator::Vec3& axis) {
  microsimulator::WorldState state;
  add_capsule(state, {0.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F}, 3.0F);
  add_capsule(state, center, axis, 3.0F);
  const auto graph = microsimulator::test::find_cell_contacts(state);
  Push push;
  for (const auto& contact : graph.contacts()) {
    const double force = contact.weight * std::max(0.0F, -contact.signed_separation);
    const std::array<double, 3> normal{contact.normal.x, contact.normal.y, contact.normal.z};
    const std::array<double, 3> arm{contact.point_on_first.x - center.x,
                                    contact.point_on_first.y - center.y,
                                    contact.point_on_first.z - center.z};
    for (std::size_t axis_index = 0; axis_index < 3; ++axis_index) {
      const auto next = (axis_index + 1) % 3;
      const auto last = (axis_index + 2) % 3;
      push.parts.at(axis_index) += force * normal.at(axis_index);
      push.parts.at(3 + axis_index) +=
          force * (arm.at(next) * normal.at(last) - arm.at(last) * normal.at(next));
    }
  }
  return push;
}

// Moves the second capsule in equal small steps and asserts that no step
// changes the push by more than a bounded slope allows.
template <typename Place>
void assert_push_has_no_jump(Place place) {
  constexpr int steps = 2000;
  constexpr double most_change = 0.03;
  auto last = place(0.0F);
  for (int step = 1; step <= steps; ++step) {
    const auto next = place(static_cast<float>(step) / static_cast<float>(steps));
    for (std::size_t part = 0; part < next.parts.size(); ++part) {
      assert(std::abs(next.parts.at(part) - last.parts.at(part)) < most_change);
    }
    last = next;
  }
}

void test_push_has_no_jump_as_capsules_cross_turn_and_slide() {
  // One centerline passes through the other.
  assert_push_has_no_jump(
      [](float at) { return push_on_second({0.3F, 0.0F, 1.0F - 2.0F * at}, {0.0F, 1.0F, 0.0F}); });
  // Stacked capsules turn from side by side to across each other.
  assert_push_has_no_jump([](float at) {
    const float angle = 0.4F * at;
    return push_on_second({0.0F, 0.0F, 0.9F}, {std::cos(angle), std::sin(angle), 0.0F});
  });
  // Capsules side by side slide past each other's ends.
  assert_push_has_no_jump(
      [](float at) { return push_on_second({4.0F * at, 0.9F, 0.0F}, {1.0F, 0.0F, 0.0F}); });
}

void test_capsules_whose_centerlines_meet_do_not_push() {
  for (const auto part : push_on_second({0.0F, 0.0F, 0.0F}, {0.0F, 1.0F, 0.0F}).parts) {
    assert(std::abs(part) < 1.0e-6);
  }
}

void test_contact_graph_has_no_per_cell_limit() {
  microsimulator::WorldState state;
  constexpr std::size_t capsule_count = 31;
  for (std::size_t index = 0; index < capsule_count; ++index) {
    add_capsule(state, {0.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F});
  }

  const auto graph = microsimulator::test::find_cell_contacts(state);
  const auto pair_count = capsule_count * (capsule_count - 1) / 2;
  assert(graph.size() == pair_count * 2);
  assert(graph.incident_contact_indices(0).size() == (capsule_count - 1) * 2);
  assert(graph.incident_contact_indices(0).size() > 24);
}

void test_distant_cells_do_not_touch() {
  microsimulator::WorldState sparse;
  constexpr std::size_t capsule_count = 2048;
  for (std::size_t index = 0; index < capsule_count; ++index) {
    add_capsule(sparse, {static_cast<float>(index) * 10.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F});
  }
  assert(microsimulator::test::find_cell_contacts(sparse).empty());
}

void test_sweep_and_prune_matches_exhaustive_oracle() {
  microsimulator::WorldState state;
  constexpr std::size_t capsule_count = 257;
  for (std::size_t index = 0; index < capsule_count; ++index) {
    const auto x = static_cast<float>((index * 37) % 101) * 0.21F;
    const auto y = static_cast<float>((index * 53) % 89) * 0.19F;
    const auto z = static_cast<float>((index * 29) % 47) * 0.17F;
    const auto axis_x = static_cast<float>((index * 7) % 13) + 1.0F;
    const auto axis_y = static_cast<float>((index * 11) % 17) + 1.0F;
    const auto axis_z = static_cast<float>((index * 5) % 19) + 1.0F;
    const auto length = 0.25F + static_cast<float>(index % 11) * 0.3F;
    const auto radius = 0.15F + static_cast<float>(index % 5) * 0.07F;
    add_capsule(state, {x, y, z}, {axis_x, axis_y, axis_z}, length, radius);
  }

  for (const auto margin : {0.0F, 0.01F, 0.5F}) {
    microsimulator::ContactParameters parameters;
    parameters.activation_margin = margin;
    const auto actual = microsimulator::test::find_cell_contacts(state, parameters);
    const auto expected = microsimulator::test::find_cell_contacts_exhaustive(state, parameters);
    assert(actual.size() == expected.size());
    for (std::size_t index = 0; index < expected.size(); ++index) {
      assert(actual.contacts()[index].first_id == expected.contacts()[index].first_id);
      assert(actual.contacts()[index].second_id == expected.contacts()[index].second_id);
      assert(actual.contacts()[index].ordinal == expected.contacts()[index].ordinal);
      assert(close(actual.contacts()[index].signed_separation,
                   expected.contacts()[index].signed_separation));
    }
  }
}

void test_contacts_are_sorted_by_stable_identity() {
  microsimulator::WorldState state;
  const auto old = add_capsule(state, {0.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F}, 4.0F);
  add_capsule(state, {0.0F, 0.2F, 0.0F}, {1.0F, 0.0F, 0.0F}, 4.0F);
  static_cast<void>(state.divide(old));

  const auto graph = microsimulator::test::find_cell_contacts(state);
  const auto contacts = graph.contacts();
  auto previous =
      std::tuple{microsimulator::invalid_cell_id, microsimulator::invalid_cell_id, std::uint8_t{0}};
  for (const auto& contact : contacts) {
    const auto key = std::tuple{contact.first_id, contact.second_id, contact.ordinal};
    assert(contact.first_id < contact.second_id);
    assert(previous < key);
    previous = key;
  }
}

void test_pair_order_reverses_the_contact_normal() {
  microsimulator::WorldState forward;
  add_capsule(forward, {0.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F}, 4.0F);
  add_capsule(forward, {0.0F, 0.8F, 0.0F}, {-1.0F, 0.0F, 0.0F}, 4.0F);
  const auto forward_graph = microsimulator::test::find_cell_contacts(forward);

  microsimulator::WorldState reversed;
  add_capsule(reversed, {0.0F, 0.8F, 0.0F}, {-1.0F, 0.0F, 0.0F}, 4.0F);
  add_capsule(reversed, {0.0F, 0.0F, 0.0F}, {1.0F, 0.0F, 0.0F}, 4.0F);
  const auto reversed_graph = microsimulator::test::find_cell_contacts(reversed);

  assert(forward_graph.size() == reversed_graph.size());
  for (std::size_t index = 0; index < forward_graph.size(); ++index) {
    const auto& forward_contact = forward_graph.contacts()[index];
    const auto& reversed_contact = reversed_graph.contacts()[index];
    assert(close(forward_contact.signed_separation, reversed_contact.signed_separation));
    assert(close(forward_contact.normal.x, -reversed_contact.normal.x));
    assert(close(forward_contact.normal.y, -reversed_contact.normal.y));
    assert(close(forward_contact.normal.z, -reversed_contact.normal.z));
  }
}

void test_invalid_parameters_are_rejected() {
  microsimulator::WorldState state;
  microsimulator::ContactParameters parameters;
  parameters.activation_margin = -1.0F;
  bool rejected = false;
  try {
    static_cast<void>(microsimulator::test::find_cell_contacts(state, parameters));
  } catch (const std::invalid_argument&) {
    rejected = true;
  }
  assert(rejected);
}

void test_simulation_exposes_the_backend_contact_contract() {
  microsimulator::Simulation simulation;
  microsimulator::CellInit first;
  first.length = 4.0F;
  microsimulator::CellInit second = first;
  second.position.y = 0.8F;
  simulation.add_cell(first);
  simulation.add_cell(second);

  const auto graph = simulation.find_cell_contacts();
  assert(graph.cell_count() == 2);
  assert(graph.size() == 2);
}

}  // namespace

// The gap between two cells is the least distance between their centerlines
// less their radii, however their contact points lie.
void test_gap_is_the_least_distance() {
  for (const auto sine : {0.0F, 0.03F, 0.05F, 0.07F, 0.2F}) {
    const auto cosine = std::sqrt(1.0F - (sine * sine));
    microsimulator::WorldState state;
    state.add_cell({.position = {}, .direction = {1.0F, 0.0F, 0.0F}, .length = 3.0F, .radius = 0.5F});
    // The second cell's near end lies 1.05 above the first cell's axis.
    state.add_cell({.position = {0.0F, 1.05F + (1.5F * sine), 0.0F},
                    .direction = {cosine, sine, 0.0F},
                    .length = 3.0F,
                    .radius = 0.5F});
    const auto graph = microsimulator::test::find_cell_contacts(state, {.activation_margin = 0.4F});
    assert(!graph.empty());
    for (const auto& contact : graph.contacts()) {
      assert(std::abs(contact.gap - 0.05F) < 1.0e-5F);
    }
  }
}

int main() {
  test_gap_is_the_least_distance();
  test_separated_capsules_have_no_contact();
  test_end_on_contact_has_signed_separation();
  test_parallel_overlap_uses_two_contacts();
  test_neighbors_use_sorted_stable_ids_after_division();
  test_neighbor_lookup_checks_slot_bounds();
  test_skew_and_coincident_contacts_have_finite_normals();
  test_push_has_no_jump_as_capsules_cross_turn_and_slide();
  test_capsules_whose_centerlines_meet_do_not_push();
  test_contact_graph_has_no_per_cell_limit();
  test_distant_cells_do_not_touch();
  test_sweep_and_prune_matches_exhaustive_oracle();
  test_contacts_are_sorted_by_stable_identity();
  test_pair_order_reverses_the_contact_normal();
  test_invalid_parameters_are_rejected();
  test_simulation_exposes_the_backend_contact_contract();
  return 0;
}
