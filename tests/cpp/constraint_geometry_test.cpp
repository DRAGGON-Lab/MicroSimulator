#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <stdexcept>

#include "../find_contacts.hpp"
#include "core/simulation.hpp"
#include "microsimulator/constraints.hpp"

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

void test_constraint_ids_and_validation() {
  microsimulator::ConstraintSet constraints;
  microsimulator::PlaneConstraintInit plane;
  plane.inward_normal = {0.0F, 2.0F, 0.0F};
  const auto plane_id = constraints.add_plane(plane);
  microsimulator::SphereConstraintInit sphere;
  const auto sphere_id = constraints.add_sphere(sphere);
  assert(plane_id == 1);
  assert(sphere_id == 2);
  assert(constraints.size() == 2);
  assert(close(constraints.planes()[0].inward_normal.y, 1.0F));

  plane.inward_normal = {};
  bool rejected = false;
  try {
    static_cast<void>(constraints.add_plane(plane));
  } catch (const std::invalid_argument&) {
    rejected = true;
  }
  assert(rejected);
}

void test_external_contact_graph_rejects_invalid_location_tag() {
  microsimulator::ExternalContact contact;
  contact.cell_id = 1;
  contact.cell_slot = 0;
  contact.constraint_id = 1;
  contact.location = static_cast<microsimulator::RodContactLocation>(255);
  contact.normal = {1.0F, 0.0F, 0.0F};

  bool rejected = false;
  try {
    static_cast<void>(microsimulator::ExternalContactGraph(1, {contact}));
  } catch (const std::invalid_argument&) {
    rejected = true;
  }
  assert(rejected);
}

void test_parallel_plane_contact_uses_two_endpoints() {
  microsimulator::WorldState state;
  add_capsule(state, {0.0F, 0.4F, 0.0F}, {1.0F, 0.0F, 0.0F});
  microsimulator::ConstraintSet constraints;
  microsimulator::PlaneConstraintInit plane;
  plane.inward_normal = {0.0F, 1.0F, 0.0F};
  const auto plane_id = constraints.add_plane(plane);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 2);
  assert(graph.incident_contact_indices(0).size() == 2);
  for (const auto& contact : graph.contacts()) {
    assert(contact.constraint_id == plane_id);
    assert(contact.constraint_kind == microsimulator::ExternalConstraintKind::plane);
    assert(close(contact.signed_separation, -0.1F));
    assert(close(contact.normal.y, -1.0F));
    assert(close(contact.point_on_cell.y, -0.1F));
  }
}

void test_perpendicular_plane_emits_one_endpoint() {
  microsimulator::WorldState state;
  add_capsule(state, {0.0F, 1.0F, 0.0F}, {0.0F, 1.0F, 0.0F});
  microsimulator::ConstraintSet constraints;
  microsimulator::PlaneConstraintInit plane;
  plane.inward_normal = {0.0F, 1.0F, 0.0F};
  constraints.add_plane(plane);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 1);
  assert(graph.contacts()[0].location == microsimulator::RodContactLocation::negative);
  assert(graph.contacts()[0].location == microsimulator::RodContactLocation::negative);
  assert(close(graph.contacts()[0].signed_separation, -0.5F));
}

void test_outside_and_inside_spheres_have_typed_orientation() {
  microsimulator::WorldState outside_state;
  add_capsule(outside_state, {1.2F, 0.0F, 0.0F}, {0.0F, 1.0F, 0.0F}, 0.0F);
  microsimulator::ConstraintSet outside_constraints;
  microsimulator::SphereConstraintInit outside;
  outside.radius = 1.0F;
  const auto outside_id = outside_constraints.add_sphere(outside);
  const auto outside_graph =
      microsimulator::test::find_external_contacts(outside_state, outside_constraints);
  assert(outside_graph.size() == 2);
  for (const auto& contact : outside_graph.contacts()) {
    assert(contact.constraint_id == outside_id);
    assert(contact.constraint_kind == microsimulator::ExternalConstraintKind::sphere);
    assert(close(contact.signed_separation, -0.3F));
    assert(close(contact.normal.x, -1.0F));
    assert(close(contact.point_on_cell.x, 0.7F));
  }

  microsimulator::WorldState inside_state;
  add_capsule(inside_state, {4.8F, 0.0F, 0.0F}, {0.0F, 1.0F, 0.0F}, 0.0F);
  microsimulator::ConstraintSet inside_constraints;
  microsimulator::SphereConstraintInit inside;
  inside.radius = 5.0F;
  inside.allowed_region = microsimulator::ConstraintRegion::inside;
  inside_constraints.add_sphere(inside);
  const auto inside_graph =
      microsimulator::test::find_external_contacts(inside_state, inside_constraints);
  assert(inside_graph.size() == 2);
  for (const auto& contact : inside_graph.contacts()) {
    assert(close(contact.signed_separation, -0.3F));
    assert(close(contact.normal.x, 1.0F));
    assert(close(contact.point_on_cell.x, 5.3F));
  }
}

void test_outside_sphere_detects_midspan_capsule_contact() {
  microsimulator::WorldState state;
  add_capsule(state, {0.0F, 1.25F, 0.0F}, {1.0F, 0.0F, 0.0F}, 3.5F);
  microsimulator::ConstraintSet constraints;
  microsimulator::SphereConstraintInit sphere;
  const auto sphere_id = constraints.add_sphere(sphere);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 1);
  const auto& contact = graph.contacts()[0];
  assert(contact.constraint_id == sphere_id);
  assert(contact.constraint_kind == microsimulator::ExternalConstraintKind::sphere);
  assert(contact.location == microsimulator::RodContactLocation::interior);
  assert(close(contact.point_on_cell.x, 0.0F));
  assert(close(contact.point_on_cell.y, 0.75F));
  assert(close(contact.normal.x, 0.0F));
  assert(close(contact.normal.y, -1.0F));
  assert(close(contact.weight, 1.0F));
  assert(close(contact.signed_separation, -0.25F));
}

void test_box_ids_validation_and_checkpoint() {
  microsimulator::ConstraintSet constraints;
  microsimulator::BoxConstraintInit box;
  box.half_extents = {2.0F, 1.0F, 3.0F};
  const auto box_id = constraints.add_box(box);
  assert(box_id == 1);
  assert(constraints.size() == 1);
  assert(close(constraints.boxes()[0].half_extents.y, 1.0F));

  box.half_extents = {1.0F, 0.0F, 1.0F};
  bool rejected = false;
  try {
    static_cast<void>(constraints.add_box(box));
  } catch (const std::invalid_argument&) {
    rejected = true;
  }
  assert(rejected);

  box.half_extents = {1.0F, 1.0F, 1.0F};

  const auto checkpoint = constraints.checkpoint();
  assert(checkpoint.boxes.size() == 1);
  const microsimulator::ConstraintSet restored(checkpoint);
  assert(restored.boxes().size() == 1);
  assert(close(restored.boxes()[0].half_extents.z, 3.0F));
}

void test_outside_box_face_contact_uses_two_endpoints() {
  microsimulator::WorldState state;
  add_capsule(state, {1.4F, 0.0F, 0.0F}, {0.0F, 1.0F, 0.0F});
  microsimulator::ConstraintSet constraints;
  microsimulator::BoxConstraintInit box;
  box.half_extents = {1.0F, 2.0F, 2.0F};
  const auto box_id = constraints.add_box(box);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 2);
  for (const auto& contact : graph.contacts()) {
    assert(contact.constraint_id == box_id);
    assert(contact.constraint_kind == microsimulator::ExternalConstraintKind::box);
    assert(close(contact.signed_separation, -0.1F));
    assert(close(contact.normal.x, -1.0F));
    assert(close(contact.point_on_cell.x, 0.9F));
  }
}

void test_outside_box_corner_contact_has_diagonal_normal() {
  microsimulator::WorldState state;
  add_capsule(state, {1.3F, 1.3F, 0.0F}, {0.0F, 0.0F, 1.0F}, 0.0F);
  microsimulator::ConstraintSet constraints;
  microsimulator::BoxConstraintInit box;
  constraints.add_box(box);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 2);
  const auto diagonal = 1.0F / std::sqrt(2.0F);
  // The edge is rounded by a twentieth of the cell's radius.
  const auto separation = 0.325F * std::sqrt(2.0F) - 0.025F - 0.5F;
  for (const auto& contact : graph.contacts()) {
    assert(close(contact.signed_separation, separation));
    assert(close(contact.normal.x, -diagonal));
    assert(close(contact.normal.y, -diagonal));
    assert(close(microsimulator::norm(contact.normal), 1.0F));
  }
}

void test_inside_box_confines_like_a_chamber() {
  microsimulator::WorldState state;
  add_capsule(state, {4.8F, 0.0F, 0.0F}, {0.0F, 1.0F, 0.0F}, 0.0F);
  microsimulator::ConstraintSet constraints;
  microsimulator::BoxConstraintInit box;
  box.half_extents = {5.0F, 5.0F, 5.0F};
  box.allowed_region = microsimulator::ConstraintRegion::inside;
  constraints.add_box(box);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 2);
  for (const auto& contact : graph.contacts()) {
    assert(close(contact.signed_separation, -0.3F));
    assert(close(contact.normal.x, 1.0F));
    assert(close(contact.point_on_cell.x, 5.3F));
  }
}

void test_outside_box_detects_midspan_capsule_contact() {
  microsimulator::WorldState state;
  add_capsule(state, {0.0F, 1.25F, 0.0F}, {1.0F, 0.0F, 0.0F}, 3.5F);
  microsimulator::ConstraintSet constraints;
  microsimulator::BoxConstraintInit box;
  box.half_extents = {1.0F, 1.0F, 5.0F};
  const auto box_id = constraints.add_box(box);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 1);
  const auto& contact = graph.contacts()[0];
  assert(contact.constraint_id == box_id);
  assert(contact.constraint_kind == microsimulator::ExternalConstraintKind::box);
  assert(contact.location == microsimulator::RodContactLocation::interior);
  assert(close(contact.point_on_cell.x, 0.0F));
  assert(close(contact.point_on_cell.y, 0.75F));
  assert(close(contact.normal.x, 0.0F));
  assert(close(contact.normal.y, -1.0F));
  assert(close(contact.weight, 1.0F));
  assert(close(contact.signed_separation, -0.25F));
}

void test_outside_box_tilted_face_contact_keeps_both_endpoints() {
  microsimulator::WorldState state;
  add_capsule(state, {1.3F, 0.0F, 0.0F}, {0.1F, 1.0F, 0.0F}, 1.0F);
  microsimulator::ConstraintSet constraints;
  microsimulator::BoxConstraintInit box;
  box.half_extents = {1.0F, 2.0F, 3.0F};
  constraints.add_box(box);

  // Both ends are inside the face at different depths. One row per end keeps
  // the solve from trading the deeper end's overlap for the shallower end's.
  const auto half_reach = 0.5F * 0.1F / std::sqrt(1.01F);
  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 2);
  const auto contacts = graph.contacts();
  assert(contacts[0].location == microsimulator::RodContactLocation::negative);
  assert(contacts[1].location == microsimulator::RodContactLocation::positive);
  assert(close(contacts[0].signed_separation, -0.2F - half_reach));
  assert(close(contacts[1].signed_separation, -0.2F + half_reach));
  for (const auto& contact : contacts) {
    assert(close(contact.normal.x, -1.0F));
  }
}

void test_outside_box_clear_endpoint_emits_no_row() {
  microsimulator::WorldState state;
  add_capsule(state, {1.4F, 0.0F, 0.0F}, {0.6F, 0.8F, 0.0F}, 1.0F);
  microsimulator::ConstraintSet constraints;
  microsimulator::BoxConstraintInit box;
  box.half_extents = {1.0F, 2.0F, 3.0F};
  constraints.add_box(box);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 1);
  const auto& contact = graph.contacts()[0];
  assert(contact.location == microsimulator::RodContactLocation::negative);
  assert(close(contact.signed_separation, -0.4F));
}

void test_cylinder_ids_validation_and_checkpoint() {
  microsimulator::ConstraintSet constraints;
  microsimulator::CylinderConstraintInit cylinder;
  cylinder.radius = 2.0F;
  cylinder.half_height = 3.0F;
  const auto cylinder_id = constraints.add_cylinder(cylinder);
  assert(cylinder_id == 1);
  assert(constraints.size() == 1);
  assert(close(constraints.cylinders()[0].half_height, 3.0F));

  cylinder.radius = 0.0F;
  bool rejected = false;
  try {
    static_cast<void>(constraints.add_cylinder(cylinder));
  } catch (const std::invalid_argument&) {
    rejected = true;
  }
  assert(rejected);

  cylinder.radius = 2.0F;
  cylinder.half_height = -1.0F;
  rejected = false;
  try {
    static_cast<void>(constraints.add_cylinder(cylinder));
  } catch (const std::invalid_argument&) {
    rejected = true;
  }
  assert(rejected);

  const auto checkpoint = constraints.checkpoint();
  assert(checkpoint.cylinders.size() == 1);
  const microsimulator::ConstraintSet restored(checkpoint);
  assert(restored.cylinders().size() == 1);
  assert(close(restored.cylinders()[0].radius, 2.0F));
}

void test_outside_cylinder_barrel_contact_uses_two_endpoints() {
  microsimulator::WorldState state;
  add_capsule(state, {1.4F, 0.0F, 0.0F}, {0.0F, 0.0F, 1.0F});
  microsimulator::ConstraintSet constraints;
  microsimulator::CylinderConstraintInit cylinder;
  cylinder.half_height = 2.0F;
  const auto cylinder_id = constraints.add_cylinder(cylinder);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 2);
  for (const auto& contact : graph.contacts()) {
    assert(contact.constraint_id == cylinder_id);
    assert(contact.constraint_kind == microsimulator::ExternalConstraintKind::cylinder);
    assert(close(contact.signed_separation, -0.1F));
    assert(close(contact.normal.x, -1.0F));
    assert(close(contact.point_on_cell.x, 0.9F));
  }
}

void test_outside_cylinder_rim_contact_has_blended_normal() {
  microsimulator::WorldState state;
  add_capsule(state, {1.3F, 0.0F, 1.3F}, {0.0F, 1.0F, 0.0F}, 0.0F);
  microsimulator::ConstraintSet constraints;
  microsimulator::CylinderConstraintInit cylinder;
  constraints.add_cylinder(cylinder);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 2);
  const auto diagonal = 1.0F / std::sqrt(2.0F);
  // The edge is rounded by a twentieth of the cell's radius.
  const auto separation = 0.325F * std::sqrt(2.0F) - 0.025F - 0.5F;
  for (const auto& contact : graph.contacts()) {
    assert(close(contact.signed_separation, separation));
    assert(close(contact.normal.x, -diagonal));
    assert(close(contact.normal.z, -diagonal));
    assert(close(microsimulator::norm(contact.normal), 1.0F));
  }
}

void test_outside_cylinder_cap_contact_points_axially() {
  microsimulator::WorldState state;
  add_capsule(state, {0.5F, 0.0F, 1.4F}, {1.0F, 0.0F, 0.0F}, 0.0F);
  microsimulator::ConstraintSet constraints;
  microsimulator::CylinderConstraintInit cylinder;
  constraints.add_cylinder(cylinder);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 2);
  for (const auto& contact : graph.contacts()) {
    assert(close(contact.signed_separation, -0.1F));
    assert(close(contact.normal.z, -1.0F));
    assert(close(contact.point_on_cell.z, 0.9F));
  }
}

void test_inside_cylinder_confines_like_a_dish() {
  microsimulator::WorldState state;
  add_capsule(state, {4.8F, 0.0F, 0.0F}, {0.0F, 1.0F, 0.0F}, 0.0F);
  microsimulator::ConstraintSet constraints;
  microsimulator::CylinderConstraintInit cylinder;
  cylinder.radius = 5.0F;
  cylinder.half_height = 5.0F;
  cylinder.allowed_region = microsimulator::ConstraintRegion::inside;
  constraints.add_cylinder(cylinder);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 2);
  for (const auto& contact : graph.contacts()) {
    assert(close(contact.signed_separation, -0.3F));
    assert(close(contact.normal.x, 1.0F));
    assert(close(contact.point_on_cell.x, 5.3F));
  }
}

void test_outside_cylinder_detects_midspan_capsule_contact() {
  microsimulator::WorldState state;
  add_capsule(state, {0.0F, 1.25F, 0.0F}, {1.0F, 0.0F, 0.0F}, 3.5F);
  microsimulator::ConstraintSet constraints;
  microsimulator::CylinderConstraintInit cylinder;
  cylinder.center = {0.4F, 0.0F, 0.0F};
  cylinder.half_height = 5.0F;
  const auto cylinder_id = constraints.add_cylinder(cylinder);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 1);
  const auto& contact = graph.contacts()[0];
  assert(contact.constraint_id == cylinder_id);
  assert(contact.constraint_kind == microsimulator::ExternalConstraintKind::cylinder);
  assert(contact.location == microsimulator::RodContactLocation::interior);
  // The slight preference for the middle of the cell moves the point, and with
  // it the normal, by this much.
  assert(close(contact.point_on_cell.x, 0.4F, 3.0e-3F));
  assert(close(contact.point_on_cell.y, 0.75F));
  assert(close(contact.normal.x, 0.0F, 3.0e-3F));
  assert(close(contact.normal.y, -1.0F));
  assert(close(contact.weight, 1.0F));
  assert(close(contact.signed_separation, -0.25F));
}

void test_obstacles_do_not_push_centerlines_deep_inside() {
  microsimulator::SphereConstraintInit sphere;
  microsimulator::BoxConstraintInit box;
  microsimulator::CylinderConstraintInit cylinder;
  std::array<microsimulator::ConstraintSet, 3> bodies;
  bodies[0].add_sphere(sphere);
  bodies[1].add_box(box);
  bodies[2].add_cylinder(cylinder);
  for (const auto& body : bodies) {
    microsimulator::WorldState state;
    add_capsule(state, {}, {0.0F, 1.0F, 0.0F}, 0.5F);
    const auto graph = microsimulator::test::find_external_contacts(state, body);
    assert(graph.size() == 2);
    for (const auto& contact : graph.contacts()) {
      assert(close(microsimulator::norm(contact.normal), 1.0F));
      assert(contact.weight == 0.0F);
    }
  }
}

// A body far from the origin has a center that binary32 rounds against, and the
// push on a centerline inside it is still exactly zero.
void test_distant_obstacles_do_not_push_centerlines_inside() {
  const microsimulator::Vec3 center{3.0F, -8.5F, 0.7F};
  microsimulator::SphereConstraintInit sphere;
  sphere.center = center;
  sphere.radius = 10.0F;
  microsimulator::BoxConstraintInit box;
  box.center = center;
  box.half_extents = {50.0F, 10.0F, 50.0F};
  microsimulator::CylinderConstraintInit cylinder;
  cylinder.center = center;
  cylinder.radius = 10.0F;
  cylinder.half_height = 50.0F;
  std::array<microsimulator::ConstraintSet, 3> bodies;
  bodies[0].add_sphere(sphere);
  bodies[1].add_box(box);
  bodies[2].add_cylinder(cylinder);
  for (const auto& body : bodies) {
    for (const float depth : {0.05F, 0.1F, 0.2F, 0.3F, 0.5F}) {
      microsimulator::WorldState state;
      add_capsule(state, {3.0F, 1.5F - depth, 0.7F}, {0.0F, 1.0F, 0.0F}, 0.0F);
      const auto graph = microsimulator::test::find_external_contacts(state, body);
      assert(graph.size() == 2);
      for (const auto& contact : graph.contacts()) {
        assert(contact.weight == 0.0F);
      }
    }
  }
}

void test_obstacle_pushes_a_centerline_just_inside_its_nearest_face() {
  microsimulator::WorldState state;
  add_capsule(state, {0.5F, 0.9875F, 0.0F}, {1.0F, 0.0F, 0.0F}, 0.0F);
  microsimulator::ConstraintSet constraints;
  microsimulator::BoxConstraintInit box;
  box.half_extents = {2.0F, 1.0F, 3.0F};
  constraints.add_box(box);

  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  assert(graph.size() == 2);
  for (const auto& contact : graph.contacts()) {
    assert(close(contact.signed_separation, -0.5125F));
    assert(close(contact.normal.y, -1.0F));
    assert(close(contact.weight, 0.5F));
  }
}

// What an obstacle's contacts push a cell with, in units of the wall
// stiffness: the force and the moment about its center.
std::array<double, 6> push_on_cell(const microsimulator::ConstraintSet& constraints,
                                   const microsimulator::Vec3& center,
                                   const microsimulator::Vec3& axis) {
  microsimulator::WorldState state;
  add_capsule(state, center, axis, 3.0F);
  const auto graph = microsimulator::test::find_external_contacts(state, constraints);
  std::array<double, 6> push{};
  for (const auto& contact : graph.contacts()) {
    const double force = contact.weight * std::max(0.0F, -contact.signed_separation);
    const std::array<double, 3> normal{contact.normal.x, contact.normal.y, contact.normal.z};
    const std::array<double, 3> arm{contact.point_on_cell.x - center.x,
                                    contact.point_on_cell.y - center.y,
                                    contact.point_on_cell.z - center.z};
    for (std::size_t part = 0; part < 3; ++part) {
      const auto next = (part + 1) % 3;
      const auto last = (part + 2) % 3;
      push.at(part) += force * normal.at(part);
      push.at(3 + part) +=
          force * (arm.at(next) * normal.at(last) - arm.at(last) * normal.at(next));
    }
  }
  return push;
}

void test_obstacle_push_has_no_jump_as_a_cell_tips_over_an_edge() {
  microsimulator::BoxConstraintInit box;
  box.half_extents = {5.0F, 5.0F, 5.0F};
  microsimulator::BoxConstraintInit thin_wall;
  thin_wall.half_extents = {0.4F, 5.0F, 5.0F};
  microsimulator::CylinderConstraintInit cylinder;
  cylinder.radius = 5.0F;
  cylinder.half_height = 5.0F;
  std::array<microsimulator::ConstraintSet, 3> bodies;
  bodies[0].add_box(box);
  bodies[1].add_cylinder(cylinder);
  bodies[2].add_box(thin_wall);
  const std::array<float, 3> places{5.0F, 5.0F, 0.1F};
  constexpr int steps = 4000;
  // A push that moves from one end of the cell to the other changes by 0.075.
  constexpr double most_change = 0.02;
  for (std::size_t body = 0; body < bodies.size(); ++body) {
    const auto at = [&](int step) {
      const float angle = 0.6F * (2.0F * static_cast<float>(step) / steps - 1.0F);
      return push_on_cell(bodies.at(body), {places.at(body), 0.0F, 5.45F},
                          {std::cos(angle), 0.0F, std::sin(angle)});
    };
    auto last = at(0);
    for (int step = 1; step <= steps; ++step) {
      const auto next = at(step);
      for (std::size_t part = 0; part < next.size(); ++part) {
        assert(std::abs(next.at(part) - last.at(part)) < most_change);
      }
      last = next;
    }
  }
}

void test_simulation_exposes_cpu_constraint_graph() {
  microsimulator::Simulation simulation;
  microsimulator::CellInit cell;
  cell.position.y = 0.4F;
  cell.length = 2.0F;
  simulation.add_cell(cell);
  microsimulator::PlaneConstraintInit plane;
  plane.inward_normal = {0.0F, 1.0F, 0.0F};
  simulation.add_plane_constraint(plane);
  const auto graph = simulation.find_external_contacts();
  assert(graph.size() == 2);
}

}  // namespace

int main() {
  test_constraint_ids_and_validation();
  test_external_contact_graph_rejects_invalid_location_tag();
  test_parallel_plane_contact_uses_two_endpoints();
  test_perpendicular_plane_emits_one_endpoint();
  test_outside_and_inside_spheres_have_typed_orientation();
  test_outside_sphere_detects_midspan_capsule_contact();
  test_box_ids_validation_and_checkpoint();
  test_outside_box_face_contact_uses_two_endpoints();
  test_outside_box_corner_contact_has_diagonal_normal();
  test_inside_box_confines_like_a_chamber();
  test_outside_box_detects_midspan_capsule_contact();
  test_outside_box_tilted_face_contact_keeps_both_endpoints();
  test_outside_box_clear_endpoint_emits_no_row();
  test_cylinder_ids_validation_and_checkpoint();
  test_outside_cylinder_barrel_contact_uses_two_endpoints();
  test_outside_cylinder_rim_contact_has_blended_normal();
  test_outside_cylinder_cap_contact_points_axially();
  test_inside_cylinder_confines_like_a_dish();
  test_outside_cylinder_detects_midspan_capsule_contact();
  test_obstacles_do_not_push_centerlines_deep_inside();
  test_distant_obstacles_do_not_push_centerlines_inside();
  test_obstacle_pushes_a_centerline_just_inside_its_nearest_face();
  test_obstacle_push_has_no_jump_as_a_cell_tips_over_an_edge();
  test_simulation_exposes_cpu_constraint_graph();
  return 0;
}
