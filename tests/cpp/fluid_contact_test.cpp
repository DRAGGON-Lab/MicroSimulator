#include "core/fluid_contact.hpp"

#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

#include "core/model_access.hpp"
#include "microsimulator/microsimulator.hpp"

namespace {

namespace ms = microsimulator;

constexpr float radius = 0.5F;

bool close(float actual, float expected) {
  return std::abs(actual - expected) <= 1.0e-5F;
}

// A grid from -5 to 5 on every axis, whose sites inside the walls are solid.
ms::SignalGridSpec walled_grid(const ms::ConstraintSet& walls, float spacing) {
  ms::SignalGridSpec grid;
  const auto sites = static_cast<std::uint32_t>(std::lround(10.0F / spacing)) + 1;
  grid.signal_count = 1;
  grid.shape = {.x = sites, .y = sites, .z = sites};
  grid.origin = {-5.0F, -5.0F, -5.0F};
  grid.spacing = {spacing, spacing, spacing};
  grid.diffusion = {1.0F};
  for (std::uint32_t x = 0; x < sites; ++x) {
    for (std::uint32_t y = 0; y < sites; ++y) {
      for (std::uint32_t z = 0; z < sites; ++z) {
        const ms::Vec3 site{-5.0F + (spacing * static_cast<float>(x)),
                            -5.0F + (spacing * static_cast<float>(y)),
                            -5.0F + (spacing * static_cast<float>(z))};
        grid.obstacles.push_back(ms::detail::depth_in_walls(walls, site) > 0.0F ? 1 : 0);
      }
    }
  }
  return grid;
}

ms::FluidContact contact_at(const ms::SignalGridSpec& grid, const ms::ConstraintSet& walls,
                            ms::Vec3 position) {
  ms::WorldState state;
  state.add_cell({.position = position, .length = 2.0F, .radius = radius});
  return ms::detail::fluid_contacts(grid, walls, state).front();
}

void test_depth() {
  ms::ConstraintSet block;
  block.add_box({.center = {}, .half_extents = {2.0F, 3.0F, 4.0F}});
  assert(ms::detail::depth_in_walls(block, {2.5F, 0.0F, 0.0F}) == 0.0F);
  assert(close(ms::detail::depth_in_walls(block, {1.75F, 0.0F, 0.0F}), 0.25F));
  assert(close(ms::detail::depth_in_walls(block, {0.0F, 2.5F, 0.0F}), 0.5F));

  ms::ConstraintSet pillar;
  pillar.add_cylinder({.center = {1.0F, 0.0F, 0.0F}, .radius = 2.0F, .half_height = 3.0F});
  assert(close(ms::detail::depth_in_walls(pillar, {2.5F, 0.0F, 0.0F}), 0.5F));
  assert(close(ms::detail::depth_in_walls(pillar, {1.0F, 0.0F, 2.75F}), 0.25F));

  ms::ConstraintSet room;
  room.add_box({.center = {},
                .half_extents = {2.0F, 2.0F, 2.0F},
                .allowed_region = ms::ConstraintRegion::inside});
  assert(ms::detail::depth_in_walls(room, {1.9F, 0.0F, 0.0F}) == 0.0F);
  assert(close(ms::detail::depth_in_walls(room, {2.3F, 2.4F, 0.0F}), 0.5F));

  // Planes and spheres block no signal.
  ms::ConstraintSet floor;
  floor.add_plane({.point = {}, .inward_normal = {0.0F, 0.0F, 1.0F}});
  floor.add_sphere({.center = {}, .radius = 2.0F});
  assert(ms::detail::depth_in_walls(floor, {0.0F, 0.0F, -1.0F}) == 0.0F);
}

// The room for a sphere is the distance of its center from the nearest surface
// over its radius, also past the edges of a wall.
void test_room_between_walls() {
  const auto room = [](const ms::ConstraintSet& walls, ms::Vec3 center) {
    return ms::detail::room_between_walls(walls, center, radius);
  };
  assert(room({}, {}) == 1.0F);

  ms::ConstraintSet block;
  block.add_box({.center = {}, .half_extents = {1.0F, 1.0F, 1.0F}});
  assert(room(block, {1.6F, 0.0F, 0.0F}) == 1.0F);
  assert(close(room(block, {1.25F, 0.0F, 0.0F}), 0.5F));
  assert(close(room(block, {1.1F, 1.1F, 0.0F}), std::sqrt(0.02F) / radius));
  assert(close(room(block, {1.1F, 1.1F, 1.1F}), std::sqrt(0.03F) / radius));
  assert(room(block, {0.9F, 0.0F, 0.0F}) == 0.0F);

  ms::ConstraintSet pillar;
  pillar.add_cylinder({.center = {}, .radius = 2.0F, .half_height = 3.0F});
  assert(close(room(pillar, {0.0F, 2.25F, 0.0F}), 0.5F));
  assert(close(room(pillar, {2.1F, 0.0F, 3.1F}), std::sqrt(0.02F) / radius));

  ms::ConstraintSet chamber;
  chamber.add_box({.center = {},
                   .half_extents = {2.0F, 2.0F, 2.0F},
                   .allowed_region = ms::ConstraintRegion::inside});
  assert(close(room(chamber, {1.8F, 1.9F, 0.0F}), 0.2F));
  assert(room(chamber, {2.1F, 0.0F, 0.0F}) == 0.0F);

  ms::ConstraintSet curved;
  curved.add_plane({.point = {}, .inward_normal = {0.0F, 0.0F, 1.0F}});
  curved.add_sphere({.center = {5.0F, 0.0F, 0.0F}, .radius = 2.0F});
  curved.add_sphere({.center = {}, .radius = 9.0F, .allowed_region = ms::ConstraintRegion::inside});
  assert(close(room(curved, {0.0F, 0.0F, 0.3F}), 0.6F));
  assert(close(room(curved, {2.8F, 0.0F, 0.4F}),
               (std::hypot(2.2F, 0.4F) - 2.0F) / radius));
  assert(close(room(curved, {0.0F, 8.9F, 1.0F}), (9.0F - std::hypot(8.9F, 1.0F)) / radius));
}

// The touch of a cell pushed straight into a block falls in a line, and its
// place on the grid does not leave the fluid.
void test_touch_fades() {
  ms::ConstraintSet walls;
  walls.add_box({.center = {}, .half_extents = {2.0F, 2.0F, 2.0F}});
  // On the coarse grid the solid sites say little about where the wall is.
  for (const auto spacing : {0.25F, 1.0F, 2.5F}) {
    const auto grid = walled_grid(walls, spacing);
    const auto resting = contact_at(grid, walls, {2.0F + radius, 0.3F, 0.1F});
    assert(resting.share == 1.0F);
    for (const auto depth : {0.0F, 0.1F, 0.25F, 0.4F, 0.5F, 0.75F}) {
      const auto contact = contact_at(grid, walls, {2.0F - depth, 0.3F, 0.1F});
      assert(close(contact.share, std::max(0.0F, 1.0F - (depth / radius))));
      if (contact.share > 0.0F) {
        assert(!ms::signal_grid_stencil(grid, contact.position).entirely_solid);
      }
    }
  }
}

void test_open_fluid() {
  ms::ConstraintSet walls;
  walls.add_box({.center = {}, .half_extents = {2.0F, 2.0F, 2.0F}});
  auto grid = walled_grid(walls, 1.0F);
  const auto beside = contact_at(grid, walls, {2.7F, 0.3F, 0.1F});
  assert(beside.position.x == 2.7F && beside.position.y == 0.3F && beside.position.z == 0.1F);

  // Walls that do not block signals leave a cell in them in touch.
  grid.obstacles.clear();
  const auto inside = contact_at(grid, walls, {0.0F, 0.0F, 0.0F});
  assert(inside.share == 1.0F && inside.position.x == 0.0F);

  bool thrown = false;
  try {
    static_cast<void>(contact_at(grid, walls, {6.0F, 0.0F, 0.0F}));
  } catch (const std::out_of_range&) {
    thrown = true;
  }
  assert(thrown);
}

// A model runs on with a cell buried in a pillar: the cell takes up nothing,
// where one in the open does, and the report counts it.
void test_model_with_a_buried_cell() {
  const ms::Signal nutrient{"nutrient"};
  const auto run = [&](float x) {
    auto eater =
        ms::Strain{"eater"}.consumes(nutrient, 0.01F * ms::Expr{nutrient}).degrades(nutrient, 0.5F);
    auto chamber = ms::Chamber{.cylinders = {{.center = {}, .radius = 3.0F, .half_height = 6.0F}},
                               .lattice = ms::Lattice{.origin = {-10.0F, -10.0F, -2.0F},
                                                      .shape = {.x = 21, .y = 21, .z = 5},
                                                      .spacing = {1.0F, 1.0F, 1.0F}},
                               .walls_block_signals = true}
                       .carrying(nutrient, {.diffusion = 1.0F, .initial = 10.0F});
    auto model = ms::Model::builder("pillar")
                     .inside(chamber)
                     .inoculate(eater, {{.position = {x, 0.0F, 0.0F}, .length = 2.0F}})
                     .without_mechanics()
                     .refreshing_degradation_every(1, 2.0F)
                     .build();
    const auto amount = [&] {
      const auto levels = ms::detail::ModelAccess::simulation(model).signal_levels();
      return std::accumulate(levels.begin(), levels.end(), 0.0);
    };
    const auto before = amount();
    model.step(0.1F);
    return std::pair{before - amount(), model.last_step().cells_in_walls};
  };
  const auto [buried_loss, buried] = run(0.0F);
  assert(buried == 1);
  assert(std::abs(buried_loss) < 0.02);
  const auto [open_loss, open] = run(6.0F);
  assert(open == 0);
  assert(open_loss > 0.1);
}

// A cell slows diffusion by the volume it fills, which fades as its center goes
// deep into a pillar.
void test_slowing_fades() {
  const ms::Signal nutrient{"nutrient"};
  // The least share of its diffusivity that the signal keeps anywhere.
  const auto least_share = [&](float x) {
    auto chamber = ms::Chamber{.cylinders = {{.center = {}, .radius = 3.0F, .half_height = 6.0F}},
                               .lattice = ms::Lattice{.origin = {-10.0F, -10.0F, -2.0F},
                                                      .shape = {.x = 21, .y = 21, .z = 5},
                                                      .spacing = {1.0F, 1.0F, 1.0F}},
                               .walls_block_signals = true}
                       .carrying(nutrient, {.diffusion = 1.0F, .initial = 10.0F});
    auto model = ms::Model::builder("pillar")
                     .inside(chamber)
                     .inoculate(ms::Strain{"slow"}.slows_diffusion(0.1F),
                                {{.position = {x, 0.0F, 0.0F}, .length = 2.0F}})
                     .without_mechanics()
                     .refreshing_degradation_every(1, 4.0F)
                     .build();
    model.step(0.1F);
    const auto& share =
        ms::detail::ModelAccess::simulation(model).signal_grid()->spec().diffusion_share;
    return *std::min_element(share.begin(), share.end());
  };
  // The tent of radius 4 loses touch where the center is 1.6 deep.
  const auto open = least_share(3.0F);
  const auto pressed = least_share(2.2F);
  const auto nearly_lost = least_share(1.45F);
  assert(open < 1.0F);
  assert(pressed > open && pressed < nearly_lost);
  assert(nearly_lost < 1.0F);
  assert(least_share(1.35F) == 1.0F);
}

}  // namespace

int main() {
  test_depth();
  test_room_between_walls();
  test_touch_fades();
  test_open_fluid();
  test_model_with_a_buried_cell();
  test_slowing_fades();
  return 0;
}
