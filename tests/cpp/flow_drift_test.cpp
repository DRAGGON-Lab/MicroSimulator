#include "cpu/kernels/flow_drift.hpp"

#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace {

namespace device = microsimulator::device;
using device::uint;
using device::Vec3f;

constexpr float radius = 0.5F;

// A lattice over [0, 12] x [0, 12], one site deep, with a velocity along x
// that is given at each site center and the same on both faces of a site.
struct Lattice {
  uint sites{0};
  float spacing{0.0F};
  std::vector<std::uint8_t> solid;
  std::vector<float> x_faces;
  std::vector<float> y_faces;
  std::vector<float> z_faces;
  std::vector<device::ExternalConstraint> walls;

  template <typename Velocity>
  Lattice(uint count, const Velocity& velocity)
      : sites(count),
        spacing(12.0F / static_cast<float>(count)),
        solid(std::size_t{count} * count, 0),
        x_faces(std::size_t{count + 1} * count),
        y_faces(std::size_t{count} * (count + 1), 0.0F),
        z_faces(std::size_t{count} * count * 2, 0.0F) {
    for (uint x = 0; x <= sites; ++x) {
      for (uint y = 0; y < sites; ++y) {
        x_faces[(std::size_t{x} * sites) + y] = velocity(center(y));
      }
    }
  }

  [[nodiscard]] float center(uint site) const {
    return (static_cast<float>(site) + 0.5F) * spacing;
  }

  [[nodiscard]] device::DriftSurroundings around(float x, float y) const {
    device::DriftField field{};
    field.data.shape = {sites, sites, 1, walls.empty() ? 0U : 1U};
    field.data.origin = {0.5F * spacing, 0.5F * spacing, 0.0F, 0.0F};
    field.data.spacing = {spacing, spacing, 2.0F, 0.0F};
    field.solid = solid.data();
    field.x_faces = x_faces.data();
    field.y_faces = y_faces.data();
    field.z_faces = z_faces.data();
    field.constraints = walls.data();
    field.constraint_count = static_cast<uint>(walls.size());
    field.degeneracy_epsilon = 1.0e-6F;
    return device::drift_surroundings(Vec3f{x, y, 0.0F}, radius, field);
  }
};

bool close(float actual, float expected, float tolerance = 2.0e-5F) {
  return std::abs(actual - expected) <= tolerance;
}

// Where the velocity rises in a straight line, a cell feels it as it is, on
// sites finer and coarser than the cell and wherever it lies between them.
void test_a_shear_is_felt_as_it_is() {
  for (const uint sites : {3U, 6U, 12U, 48U}) {
    const Lattice shear(sites, [](float y) { return 0.25F * y; });
    for (const float y : {5.5F, 6.0F, 6.3F}) {
      const auto felt = shear.around(6.1F, y);
      assert(close(felt.velocity.x, 0.25F * y));
      assert(close(felt.gradient[1].x, 0.25F));
      assert(felt.gradient[0].x == 0.0F);
      assert(felt.gradient[2].x == 0.0F);
    }
  }
}

// Fluid that moves alike everywhere turns no cell, not even by rounding.
void test_a_uniform_flow_has_no_gradient() {
  const Lattice stream(30, [](float) { return 0.7F; });
  for (const float place : {0.0F, 0.31F, 5.77F, 12.0F, 14.0F}) {
    const auto felt = stream.around(place, place);
    assert(close(felt.velocity.x, 0.7F));
    for (const auto& along : felt.gradient) {
      assert(along.x == 0.0F && along.y == 0.0F && along.z == 0.0F);
    }
  }
}

// A velocity that grows without bound towards a line, as the shallow flow does
// towards the corner of a wall, is felt by a cell beside the line all the same
// as the sites get finer.
void test_a_steep_flow_settles_as_the_sites_get_finer() {
  const auto steep = [](float y) { return std::pow(std::abs(y - 6.0F), -1.0F / 3.0F); };
  std::vector<float> speeds;
  for (const uint sites : {96U, 192U, 384U}) {
    speeds.push_back(Lattice(sites, steep).around(6.0F, 6.0F).velocity.x);
  }
  // The mean of |t|^(-1/3) in a tent of radius R is 9/5 R^(-1/3).
  const auto exact = 1.8F * std::pow(device::flow_reach * radius, -1.0F / 3.0F);
  assert(std::abs(speeds[1] - exact) < std::abs(speeds[0] - exact));
  assert(std::abs(speeds[2] - exact) < std::abs(speeds[1] - exact));
  assert(close(speeds[2], exact, 0.05F * exact));
}

// A cell loses touch with the flow in a straight line, wholly one radius deep.
void test_touch_fades_in_a_wall() {
  Lattice stream(48, [](float y) { return y < 3.0F ? 0.0F : 1.0F; });
  for (uint x = 0; x < stream.sites; ++x) {
    for (uint y = 0; y < stream.sites; ++y) {
      stream.solid[(std::size_t{x} * stream.sites) + y] = stream.center(y) < 3.0F ? 1 : 0;
    }
  }
  device::ExternalConstraint wall{};
  wall.kind = device::constraint_box;
  wall.allowed_region = device::region_outside;
  wall.geometry = {6.0F, -7.0F, 0.0F, 0.0F};
  wall.parameters = {20.0F, 10.0F, 20.0F, 0.0F};
  stream.walls.push_back(wall);
  assert(close(stream.around(6.0F, 3.5F).velocity.x, 1.0F));
  assert(close(stream.around(6.0F, 3.0F).velocity.x, 1.0F));
  assert(close(stream.around(6.0F, 2.75F).velocity.x, 0.5F));
  assert(stream.around(6.0F, 2.5F).velocity.x == 0.0F);
  // The mean leaves the wall out, so the wall itself makes no shear.
  assert(stream.around(6.0F, 2.75F).gradient[1].x == 0.0F);
}

}  // namespace

int main() {
  test_a_shear_is_felt_as_it_is();
  test_a_uniform_flow_has_no_gradient();
  test_a_steep_flow_settles_as_the_sites_get_finer();
  test_touch_fades_in_a_wall();
  return 0;
}
