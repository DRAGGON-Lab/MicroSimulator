#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

#include "microsimulator/constraints.hpp"
#include "microsimulator/environment.hpp"
#include "microsimulator/expression.hpp"
#include "microsimulator/signals.hpp"

namespace {

namespace ms = microsimulator;
using ms::detail::DeviceFlow;
using ms::detail::DeviceProjection;

template <typename Function>
std::string model_error(Function&& function) {
  try {
    function();
  } catch (const ms::ModelError& error) {
    return error.what();
  }
  return {};
}

bool close(float actual, float expected) {
  return std::abs(actual - expected) <= 1.0e-5F * (1.0F + std::abs(expected));
}

bool close(ms::Vec3 actual, ms::Vec3 expected) {
  return close(actual.x, expected.x) && close(actual.y, expected.y) && close(actual.z, expected.z);
}

bool same_shape(ms::GridShape shape, std::uint32_t x, std::uint32_t y, std::uint32_t z) {
  return shape.x == x && shape.y == y && shape.z == z;
}

bool is_box(const ms::BoxConstraintInit& box, ms::Vec3 center, ms::Vec3 half_extents,
            ms::ConstraintRegion region) {
  return close(box.center, center) && close(box.half_extents, half_extents) &&
         box.allowed_region == region;
}

bool is_plane(const ms::PlaneConstraintInit& plane, float z, float normal_z) {
  return close(plane.point, {0.0F, 0.0F, z}) &&
         close(plane.inward_normal, {0.0F, 0.0F, normal_z});
}

bool solid(const ms::SignalGridSpec& grid, std::uint32_t x, std::uint32_t y, std::uint32_t z) {
  return grid.obstacles[(((static_cast<std::size_t>(x) * grid.shape.y) + y) * grid.shape.z) + z] !=
         0;
}

std::size_t solid_count(const ms::SignalGridSpec& grid) {
  return std::accumulate(grid.obstacles.begin(), grid.obstacles.end(), std::size_t{0});
}

bool same_patch(const ms::GridFacePatch& patch, std::uint32_t begin, std::uint32_t end,
                std::uint32_t depth) {
  return patch.begin[0] == begin && patch.begin[1] == 0 && patch.end[0] == end &&
         patch.end[1] == depth;
}

bool held_at_zero(const ms::GridBoundary& boundary, std::size_t signal_count) {
  return boundary.kind == ms::GridBoundaryKind::fixed &&
         boundary.values == std::vector<float>(signal_count, 0.0F);
}

// Whether media runs from a speed port across the whole of one side to a
// pressure port across the whole of another, each opening the sites from
// `begin` up to `end` of its face.
bool flows_through(const DeviceProjection& projection, ms::GridFace inlet, ms::GridFace outlet,
                   std::array<std::uint32_t, 2> begin, std::array<std::uint32_t, 2> end) {
  const auto& ports = projection.ports;
  const auto whole = [&](const ms::FlowPort& port) {
    const auto& patches = projection.grid.boundary(port.face).patches;
    return port.patch.begin == begin && port.patch.end == end && patches.size() == 1 &&
           patches[0].region.begin == port.patch.begin && patches[0].region.end == port.patch.end;
  };
  return projection.flow == DeviceFlow::ports && ports.size() == 2 && ports[0].face == inlet &&
         ports[0].kind == ms::FlowPortKind::speed && ports[0].value == 0.0F &&
         ports[1].face == outlet && ports[1].kind == ms::FlowPortKind::pressure &&
         ports[1].value == 0.0F && whole(ports[0]) && whole(ports[1]);
}

bool closed(const ms::GridBoundary& boundary) {
  return boundary.kind == ms::GridBoundaryKind::no_flux && boundary.values.empty() &&
         boundary.patches.empty();
}

// What every projection with a grid states for the model to fill in.
void check_grid_defaults(const ms::SignalGridSpec& grid, std::uint32_t signal_count) {
  const ms::SignalGridSpec defaults;
  assert(grid.signal_count == signal_count);
  assert(grid.diffusion == std::vector<float>(signal_count, 0.0F));
  assert(grid.obstacles.size() ==
         static_cast<std::size_t>(grid.shape.x) * grid.shape.y * grid.shape.z);
  assert(grid.advection_scheme == defaults.advection_scheme);
  assert(grid.solver.max_iterations == defaults.solver.max_iterations);
  assert(!grid.reaction.has_value() && !grid.velocity_field.has_value());
  assert(closed(grid.z_lower) && closed(grid.z_upper));
}

void check_grid_untouched(const ms::SignalGridSpec& grid) {
  assert(grid.signal_count == 0);
  assert(same_shape(grid.shape, 1, 1, 1));
  assert(grid.diffusion.empty() && grid.obstacles.empty());
  assert(closed(grid.x_lower) && closed(grid.x_upper));
  assert(closed(grid.y_lower) && closed(grid.y_upper));
}

// A channel along y, 4 high, with a cavity 2 high off its upper x side that
// reaches the window's edge.
ms::Layout two_box_layout() {
  ms::Layout layout;
  layout.boxes = {{.low = {10.0F, 0.0F, 0.0F}, .high = {30.0F, 60.0F, 4.0F}},
                  {.low = {30.0F, 20.0F, 0.0F}, .high = {40.0F, 40.0F, 2.0F}}};
  layout.size = {40.0F, 60.0F};
  layout.wall_thickness = 5.0F;
  return layout;
}

void check_layout_walls(const DeviceProjection& projection) {
  assert(projection.spheres.empty() && projection.cylinders.empty());
  assert(projection.planes.size() == 2);
  assert(is_plane(projection.planes[0], 0.0F, 1.0F));
  assert(is_plane(projection.planes[1], 4.0F, -1.0F));
  assert(projection.boxes.size() == 5);
  const auto outside = ms::ConstraintRegion::outside;
  assert(is_box(projection.boxes[0], {37.5F, 7.5F, 2.0F}, {7.5F, 12.5F, 7.0F}, outside));
  assert(is_box(projection.boxes[1], {37.5F, 30.0F, 5.5F}, {7.5F, 10.0F, 3.5F}, outside));
  assert(is_box(projection.boxes[2], {2.5F, 30.0F, 2.0F}, {7.5F, 35.0F, 7.0F}, outside));
  assert(is_box(projection.boxes[3], {37.5F, 52.5F, 2.0F}, {7.5F, 12.5F, 7.0F}, outside));
  assert(is_box(projection.boxes[4], {20.0F, 30.0F, 2.0F}, {20.0F, 30.0F, 2.0F},
                ms::ConstraintRegion::inside));
}

void test_layout_along_an_axis() {
  auto layout = two_box_layout();
  layout.ports = {{.side = ms::GridFace::y_lower, .speed = 0.0F}, {.side = ms::GridFace::y_upper}};
  assert(close(ms::detail::default_spacing(layout), {1.25F, 1.25F, 1.0F}));

  const auto projection = ms::detail::project_device(layout, true, {2.0F, 2.0F, 1.0F}, 2);
  const auto& grid = projection.grid;
  check_grid_defaults(grid, 2);
  check_layout_walls(projection);
  // Site centers start half a step outside the window, and the outer rows
  // along y continue the fluid through the ports.
  assert(close(grid.origin, {-1.0F, -1.0F, -0.5F}));
  assert(same_shape(grid.shape, 22, 32, 6));
  std::size_t outer = 0;
  for (std::uint32_t x = 0; x < 22; ++x) {
    for (std::uint32_t z = 0; z < 6; ++z) {
      assert(solid(grid, x, 0, z) == solid(grid, x, 1, z));
      assert(solid(grid, x, 31, z) == solid(grid, x, 30, z));
      outer += (solid(grid, x, 0, z) ? 1U : 0U) + (solid(grid, x, 31, z) ? 1U : 0U);
    }
  }
  assert(solid_count(grid) == 2660 + outer);
  assert(solid(grid, 5, 1, 1) && !solid(grid, 6, 1, 1));
  assert(!solid(grid, 15, 1, 4) && solid(grid, 15, 1, 5));
  assert(!solid(grid, 16, 16, 2) && solid(grid, 16, 16, 3));
  assert(solid(grid, 16, 6, 1));
  // The cavity ends at the window's upper x side, which is a wall.
  assert(!solid(grid, 20, 16, 1) && solid(grid, 21, 16, 1));
  assert(!solid(grid, 15, 30, 1));

  // A whole side opens the sites whose centers lie along the window.
  assert(flows_through(projection, ms::GridFace::y_lower, ms::GridFace::y_upper, {1, 0}, {21, 6}));
  assert(closed(grid.x_lower) && closed(grid.x_upper));

  auto reversed = layout;
  reversed.ports = {{.side = ms::GridFace::y_upper, .speed = 0.0F},
                    {.side = ms::GridFace::y_lower}};
  const auto upstream = ms::detail::project_device(reversed, true, {2.0F, 2.0F, 1.0F}, 1);
  assert(flows_through(upstream, ms::GridFace::y_upper, ms::GridFace::y_lower, {1, 0}, {21, 6}));
  assert(upstream.grid.obstacles == grid.obstacles);

  const auto walls_only = ms::detail::project_device(layout, false, {}, 2);
  check_grid_untouched(walls_only.grid);
  check_layout_walls(walls_only);
  assert(walls_only.flow == DeviceFlow::none);
}

void test_layout_with_ports() {
  auto layout = two_box_layout();
  layout.ports = {
      {.side = ms::GridFace::y_lower, .low = 10.0F, .high = 30.0F, .speed = 3.0F},
      {.side = ms::GridFace::x_upper, .low = 20.0F, .high = 40.0F, .pressure = 0.5F},
      {.side = ms::GridFace::y_upper, .low = 10.0F, .high = 20.0F},
      {.side = ms::GridFace::y_upper, .low = 22.0F, .high = 30.0F, .speed = -1.0F},
  };

  const auto projection = ms::detail::project_device(layout, true, {2.0F, 2.0F, 1.0F}, 2);
  const auto& grid = projection.grid;
  check_grid_defaults(grid, 2);
  check_layout_walls(projection);
  // Every side has a layer of sites half a step outside the window.
  assert(close(grid.origin, {-1.0F, -1.0F, -0.5F}));
  assert(same_shape(grid.shape, 22, 32, 6));
  assert(solid_count(grid) == 2828);
  // The geometry continues outward through each port and nowhere else.
  assert(!solid(grid, 10, 0, 1) && solid(grid, 5, 0, 1) && !solid(grid, 6, 0, 1));
  assert(!solid(grid, 21, 15, 1) && solid(grid, 21, 15, 3));
  assert(solid(grid, 21, 10, 1) && !solid(grid, 21, 11, 1));
  assert(!solid(grid, 10, 31, 1) && solid(grid, 11, 31, 1) && !solid(grid, 12, 31, 1));
  assert(solid(grid, 10, 31, 5));

  assert(projection.flow == DeviceFlow::ports);
  assert(projection.ports.size() == 4);
  const auto& ports = projection.ports;
  assert(ports[0].face == ms::GridFace::y_lower && same_patch(ports[0].patch, 6, 16, 6));
  assert(ports[0].kind == ms::FlowPortKind::speed && ports[0].value == 3.0F);
  assert(ports[1].face == ms::GridFace::x_upper && same_patch(ports[1].patch, 11, 21, 6));
  assert(ports[1].kind == ms::FlowPortKind::pressure && ports[1].value == 0.5F);
  assert(ports[2].face == ms::GridFace::y_upper && same_patch(ports[2].patch, 6, 11, 6));
  assert(ports[2].kind == ms::FlowPortKind::pressure && ports[2].value == 0.0F);
  assert(ports[3].face == ms::GridFace::y_upper && same_patch(ports[3].patch, 12, 16, 6));
  assert(ports[3].kind == ms::FlowPortKind::speed && ports[3].value == -1.0F);

  assert(closed(grid.x_lower));
  const std::vector<float> zeros(2, 0.0F);
  assert(held_at_zero(grid.y_lower, 2) && grid.y_lower.patches.size() == 1);
  assert(same_patch(grid.y_lower.patches[0].region, 6, 16, 6));
  assert(grid.y_lower.patches[0].values == zeros);
  assert(held_at_zero(grid.x_upper, 2) && grid.x_upper.patches.size() == 1);
  assert(same_patch(grid.x_upper.patches[0].region, 11, 21, 6));
  assert(held_at_zero(grid.y_upper, 2) && grid.y_upper.patches.size() == 2);
  assert(same_patch(grid.y_upper.patches[0].region, 6, 11, 6));
  assert(same_patch(grid.y_upper.patches[1].region, 12, 16, 6));
  assert(grid.y_upper.patches[1].values == zeros);
  grid.validate_lattice();

  auto narrow = two_box_layout();
  narrow.ports = {{.side = ms::GridFace::y_lower, .low = 10.0F, .high = 10.5F},
                  {.side = ms::GridFace::y_upper, .low = 10.0F, .high = 20.0F}};
  assert(model_error([&] {
           static_cast<void>(ms::detail::project_device(narrow, true, {2.0F, 2.0F, 1.0F}, 1));
         }) == "a port spans no site of the grid; refine the grid");
}

std::string layout_error(const ms::Layout& layout) {
  return model_error([&] { static_cast<void>(ms::detail::project_device(layout, false, {}, 0)); });
}

template <typename Change>
std::string changed_layout_error(Change&& change) {
  auto layout = two_box_layout();
  change(layout);
  return layout_error(layout);
}

std::string ports_error(std::vector<ms::Port> ports) {
  auto layout = two_box_layout();
  layout.ports = std::move(ports);
  return layout_error(layout);
}

void test_layout_validation() {
  const auto infinity = std::numeric_limits<float>::infinity();
  assert(changed_layout_error([](ms::Layout& layout) { layout.size[0] = 0.0F; }) ==
         "a layout device's size must be two positive finite extents");
  assert(changed_layout_error([](ms::Layout& layout) { layout.wall_thickness = 0.0F; }) ==
         "a layout device's wall thickness must be positive and finite");
  assert(changed_layout_error([](ms::Layout& layout) { layout.boxes.clear(); }) ==
         "a layout device needs at least one fluid box");
  assert(changed_layout_error([&](ms::Layout& layout) { layout.boxes[0].high.z = infinity; }) ==
         "a fluid box's corners must be finite");
  assert(changed_layout_error([](ms::Layout& layout) { layout.boxes[1].low.z = 1.0F; }) ==
         "a fluid box must rise from the floor at z = 0");
  assert(changed_layout_error([](ms::Layout& layout) { layout.boxes[1].high.x = 30.0F; }) ==
         "a fluid box's high corner must lie beyond its low corner");
  assert(changed_layout_error([](ms::Layout& layout) { layout.boxes[1].high.x = 41.0F; }) ==
         "a fluid box must lie inside the window");
  // The lower x side cuts no fluid.
  assert(changed_layout_error([](ms::Layout& layout) {
           layout.ports = {{.side = ms::GridFace::x_lower, .speed = 1.0F},
                           {.side = ms::GridFace::x_upper}};
         }) == "a layout port must open onto fluid");
  assert(model_error([] {
           static_cast<void>(ms::detail::project_device(two_box_layout(), true, {}, 1));
         }) == "lattice spacing must be positive and finite");
  assert(model_error([] { static_cast<void>(ms::detail::default_spacing(ms::Layout{})); }) ==
         "a layout device needs at least one fluid box");

  const ms::Port outlet{.side = ms::GridFace::y_upper, .low = 10.0F, .high = 30.0F};
  assert(ports_error({{.side = ms::GridFace::z_lower, .low = 10.0F, .high = 30.0F}, outlet}) ==
         "a port's side must be a lower or upper x or y face");
  assert(ports_error({{.side = ms::GridFace::y_lower, .low = 10.0F, .high = infinity}, outlet}) ==
         "a port's span must be finite");
  assert(ports_error({{.side = ms::GridFace::y_lower, .low = 10.0F, .high = 41.0F}, outlet}) ==
         "a port's span must lie along its side");
  assert(ports_error({{.side = ms::GridFace::y_lower, .low = 30.0F, .high = 10.0F}, outlet}) ==
         "a port's span must lie along its side");
  assert(
      ports_error({{.side = ms::GridFace::y_lower, .low = 10.0F, .high = 30.0F, .speed = infinity},
                   outlet}) == "a port's speed must be finite");
  assert(ports_error(
             {{.side = ms::GridFace::y_lower, .low = 10.0F, .high = 30.0F, .pressure = infinity},
              outlet}) == "a port's pressure must be finite");
  assert(ports_error({{.side = ms::GridFace::y_lower,
                       .low = 10.0F,
                       .high = 30.0F,
                       .media = {{ms::Signal{"dye"}, -1.0F}}},
                      outlet}) == "a port's values must be finite and non-negative");
  assert(ports_error({outlet, {.side = ms::GridFace::y_upper, .low = 25.0F, .high = 35.0F}}) ==
         "ports on one side must not overlap");
  assert(ports_error({{.side = ms::GridFace::x_lower, .low = 10.0F, .high = 30.0F}, outlet}) ==
         "a layout port must open onto fluid");
  assert(ports_error({{.side = ms::GridFace::x_upper, .low = 0.0F, .high = 20.0F}, outlet}) ==
         "a layout port must open onto fluid");
  assert(
      ports_error({{.side = ms::GridFace::y_lower, .low = 10.0F, .high = 30.0F, .speed = 1.0F},
                   {.side = ms::GridFace::y_upper, .low = 10.0F, .high = 30.0F, .speed = -1.0F}}) ==
      "a device with ports needs one that holds a pressure");
}

void test_dish() {
  const ms::Dish device{.radius = 30.0F, .height = 2.0F, .center = {5.0F, -3.0F, 1.0F}};
  assert(close(ms::detail::default_spacing(device), {2.0F, 2.0F, 1.0F}));

  const auto projection = ms::detail::project_device(device, true, {2.0F, 2.0F, 1.0F}, 1);
  const auto& grid = projection.grid;
  check_grid_defaults(grid, 1);
  assert(close(grid.origin, {-28.0F, -36.0F, -1.5F}));
  assert(same_shape(grid.shape, 34, 34, 6));
  assert(solid_count(grid) == 5504);
  // The site nearest the axis is fluid through the dish's height alone.
  for (std::uint32_t z = 0; z < grid.shape.z; ++z) {
    assert(solid(grid, 16, 16, z) == (z < 2 || z >= 4));
  }
  // The dish's bounding box holds fluid along its axes and none at its corners.
  assert(!solid(grid, 2, 16, 2) && solid(grid, 1, 16, 2));
  assert(solid(grid, 2, 2, 2) && solid(grid, 31, 31, 3));

  assert(projection.flow == DeviceFlow::none && projection.ports.empty());
  for (const auto face : {ms::GridFace::x_lower, ms::GridFace::x_upper, ms::GridFace::y_lower,
                          ms::GridFace::y_upper}) {
    assert(closed(grid.boundary(face)));
  }

  assert(projection.planes.empty() && projection.spheres.empty() && projection.boxes.empty());
  assert(projection.cylinders.size() == 1);
  const auto& wall = projection.cylinders[0];
  assert(close(wall.center, {5.0F, -3.0F, 1.0F}));
  assert(wall.radius == 30.0F && wall.half_height == 1.0F);
  assert(wall.allowed_region == ms::ConstraintRegion::inside);

  const auto walls_only = ms::detail::project_device(device, false, {}, 1);
  check_grid_untouched(walls_only.grid);
  assert(walls_only.cylinders.size() == 1);

  assert(model_error([] {
           static_cast<void>(ms::detail::project_device(ms::Dish{.radius = 0.0F}, false, {}, 0));
         }) == "a dish's radius and height must be positive and finite");
}

void test_substrate() {
  const ms::Environment environment;
  const auto& device = environment.device();
  assert(std::holds_alternative<ms::Substrate>(device));
  const auto floor = ms::detail::project_device(device, false, {}, 0);
  assert(floor.planes.size() == 1);
  assert(is_plane(floor.planes.front(), 0.0F, 1.0F));
  assert(ms::detail::project_device(ms::Chamber{}, false, {}, 0).planes.empty());
  assert(model_error([&] { static_cast<void>(ms::detail::project_device(device, true, {}, 1)); }) ==
         "a substrate has no signal lattice. Use a chamber with a lattice");
}

void test_chamber() {
  ms::Chamber chamber;
  chamber.planes = {{.point = {0.0F, 0.0F, 0.0F}, .inward_normal = {0.0F, 0.0F, 1.0F}}};
  chamber.spheres = {{.center = {5.0F, 5.0F, 2.0F}, .radius = 3.0F}};
  chamber.boxes = {{.center = {5.0F, 5.0F, 2.0F},
                    .half_extents = {4.2F, 4.2F, 1.8F},
                    .allowed_region = ms::ConstraintRegion::inside},
                   {.center = {5.0F, 5.0F, 2.0F}, .half_extents = {1.0F, 1.0F, 5.0F}}};
  chamber.cylinders = {{.center = {2.5F, 2.5F, 2.0F}, .radius = 1.2F, .half_height = 0.8F}};
  assert(close(ms::detail::default_spacing(chamber), {1.0F, 1.0F, 1.0F}));

  const auto walls_only = ms::detail::project_device(chamber, false, {}, 1);
  check_grid_untouched(walls_only.grid);
  assert(walls_only.planes.size() == 1 && walls_only.spheres.size() == 1);
  assert(walls_only.boxes.size() == 2 && walls_only.cylinders.size() == 1);
  assert(close(walls_only.boxes[0].half_extents, {4.2F, 4.2F, 1.8F}));
  assert(walls_only.boxes[0].allowed_region == ms::ConstraintRegion::inside);
  assert(walls_only.cylinders[0].radius == 1.2F);
  assert(walls_only.spheres[0].radius == 3.0F);

  assert(model_error([&] {
           static_cast<void>(ms::detail::project_device(chamber, true, {1.0F, 1.0F, 1.0F}, 1));
         }) == "a chamber that carries signals needs a lattice");

  chamber.lattice = ms::Lattice{.origin = {0.5F, 0.5F, 0.5F},
                                .shape = {.x = 10, .y = 10, .z = 4},
                                .spacing = {1.0F, 1.0F, 1.0F}};
  auto finer = chamber;
  finer.lattice->spacing = {0.5F, 0.5F, 0.25F};
  assert(close(ms::detail::default_spacing(finer), {0.5F, 0.5F, 0.25F}));

  // The lattice is the chamber's own, whatever spacing is asked for, and its
  // walls leave the signals alone unless the chamber says they block them.
  const auto open = ms::detail::project_device(chamber, true, {7.0F, 7.0F, 7.0F}, 2);
  check_grid_defaults(open.grid, 2);
  assert(close(open.grid.origin, {0.5F, 0.5F, 0.5F}));
  assert(same_shape(open.grid.shape, 10, 10, 4));
  assert(close(open.grid.spacing, {1.0F, 1.0F, 1.0F}));
  assert(solid_count(open.grid) == 0);
  assert(open.flow == DeviceFlow::none);
  assert(closed(open.grid.y_lower) && closed(open.grid.y_upper));

  chamber.walls_block_signals = true;
  chamber.ports = {{.side = ms::GridFace::y_lower, .speed = 0.0F}, {.side = ms::GridFace::y_upper}};
  const auto projection = ms::detail::project_device(chamber, true, {7.0F, 7.0F, 7.0F}, 2);
  const auto& grid = projection.grid;
  check_grid_defaults(grid, 2);
  // 144 sites outside the container, 16 inside the pillar, 10 inside the post.
  assert(solid_count(grid) == 170);
  assert(solid(grid, 0, 5, 1) && !solid(grid, 1, 5, 1));
  assert(solid(grid, 4, 4, 0) && solid(grid, 5, 5, 3) && !solid(grid, 3, 5, 1));
  assert(solid(grid, 2, 2, 1) && solid(grid, 2, 2, 2) && !solid(grid, 2, 2, 0));
  // A whole side of a chamber's lattice opens every site of its face.
  assert(flows_through(projection, ms::GridFace::y_lower, ms::GridFace::y_upper, {0, 0}, {10, 4}));
  assert(held_at_zero(grid.y_lower, 2) && held_at_zero(grid.y_upper, 2));
  assert(closed(grid.x_lower) && closed(grid.x_upper));

  // A chamber has no wall beside a partial opening, so it takes none.
  chamber.ports[0].low = 2.0F;
  chamber.ports[0].high = 5.0F;
  assert(model_error([&] {
           static_cast<void>(ms::detail::project_device(chamber, true, {1.0F, 1.0F, 1.0F}, 2));
         }) == "a chamber's port opens its whole side and states no span");
}

}  // namespace

int main() {
  test_layout_along_an_axis();
  test_layout_with_ports();
  test_layout_validation();
  test_dish();
  test_substrate();
  test_chamber();
  return 0;
}
