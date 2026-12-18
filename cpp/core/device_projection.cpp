#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <utility>
#include <variant>
#include <vector>

#include "microsimulator/constraints.hpp"
#include "microsimulator/environment.hpp"
#include "microsimulator/expression.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/types.hpp"

namespace microsimulator {
namespace {

using detail::DeviceFlow;
using detail::DeviceProjection;

// A point or a corner in device coordinates. Geometry is laid out in double
// precision and narrowed where it enters the engine's single-precision inputs.
struct Point {
  double x{0.0};
  double y{0.0};
  double z{0.0};
};

// A wall block from its low corner to its high corner.
struct Block {
  Point low;
  Point high;
};

// The sites of a lattice along one axis: the first center and the count.
struct AxisSites {
  double origin{0.0};
  double count{1.0};
};

constexpr std::array<GridFace, 4> sides{GridFace::x_lower, GridFace::x_upper, GridFace::y_lower,
                                        GridFace::y_upper};

[[nodiscard]] bool all_finite(std::initializer_list<float> values) noexcept {
  return std::ranges::all_of(values, [](float value) { return std::isfinite(value); });
}

[[nodiscard]] bool all_positive(std::initializer_list<float> values) noexcept {
  return std::ranges::all_of(values,
                             [](float value) { return std::isfinite(value) && value > 0.0F; });
}

[[nodiscard]] Vec3 narrowed(Point point) noexcept {
  return {static_cast<float>(point.x), static_cast<float>(point.y), static_cast<float>(point.z)};
}

[[nodiscard]] bool on_x_side(GridFace side) noexcept {
  return side == GridFace::x_lower || side == GridFace::x_upper;
}

[[nodiscard]] bool lower_side(GridFace side) noexcept {
  return side == GridFace::x_lower || side == GridFace::y_lower;
}

[[nodiscard]] bool is_side(GridFace face) noexcept {
  return std::ranges::find(sides, face) != sides.end();
}

[[nodiscard]] GridFace opposite(GridFace side) noexcept {
  switch (side) {
    case GridFace::x_lower:
      return GridFace::x_upper;
    case GridFace::x_upper:
      return GridFace::x_lower;
    case GridFace::y_lower:
      return GridFace::y_upper;
    default:
      return GridFace::y_lower;
  }
}

void require_spacing(Vec3 spacing) {
  if (!all_positive({spacing.x, spacing.y, spacing.z})) {
    throw ModelError("lattice spacing must be positive and finite");
  }
}

// The whole number nearest a quotient, a tie going to the even one.
[[nodiscard]] double nearest(double value) noexcept {
  return std::nearbyint(value);
}

// Sites whose centers span `low` to `high` half a step inside each end, and
// two more sites beyond each end.
[[nodiscard]] AxisSites padded(double low, double high, double step) noexcept {
  return {.origin = low - (1.5 * step), .count = std::max(1.0, nearest((high - low) / step)) + 4.0};
}

[[nodiscard]] BoxConstraintInit box_between(const Block& block, ConstraintRegion region) noexcept {
  return {
      .center = narrowed({(block.low.x + block.high.x) * 0.5, (block.low.y + block.high.y) * 0.5,
                          (block.low.z + block.high.z) * 0.5}),
      .half_extents =
          narrowed({(block.high.x - block.low.x) * 0.5, (block.high.y - block.low.y) * 0.5,
                    (block.high.z - block.low.z) * 0.5}),
      .coefficient = 1.0F,
      .allowed_region = region,
  };
}

[[nodiscard]] PlaneConstraintInit plane_at(double z, float normal_z) noexcept {
  return {.point = narrowed({0.0, 0.0, z}),
          .inward_normal = {0.0F, 0.0F, normal_z},
          .coefficient = 1.0F};
}

// Gives a grid its lattice and one zero per signal wherever the model states
// a value later, with every site fluid.
void lay_lattice(SignalGridSpec& grid, const std::array<AxisSites, 3>& axes, Vec3 spacing,
                 std::uint32_t signal_count) {
  constexpr auto limit = static_cast<double>(std::numeric_limits<std::uint32_t>::max());
  const auto sites = axes[0].count * axes[1].count * axes[2].count;
  if (!std::isfinite(sites) || sites > limit) {
    throw ModelError("lattice spacing is too fine for the device");
  }
  grid.signal_count = signal_count;
  grid.shape = {.x = static_cast<std::uint32_t>(axes[0].count),
                .y = static_cast<std::uint32_t>(axes[1].count),
                .z = static_cast<std::uint32_t>(axes[2].count)};
  grid.origin = narrowed({axes[0].origin, axes[1].origin, axes[2].origin});
  grid.spacing = spacing;
  grid.diffusion.assign(signal_count, 0.0F);
  grid.advection.assign(signal_count, Vec3{});
  grid.obstacles.assign(static_cast<std::size_t>(sites), std::uint8_t{0});
}

void hold_fixed(GridBoundary& boundary, std::uint32_t signal_count) {
  boundary.kind = GridBoundaryKind::fixed;
  boundary.values.assign(signal_count, 0.0F);
}

// The center of a site along one axis, from the lattice as the grid holds it.
[[nodiscard]] double center(float origin, float spacing, std::uint32_t index) noexcept {
  return static_cast<double>(origin) + (static_cast<double>(spacing) * index);
}

// Marks every site whose center the predicate calls solid.
template <typename Solid>
void mark_obstacles(SignalGridSpec& grid, Solid&& solid) {
  const auto shape = grid.shape;
  std::size_t site = 0;
  for (std::uint32_t x = 0; x < shape.x; ++x) {
    const auto px = center(grid.origin.x, grid.spacing.x, x);
    for (std::uint32_t y = 0; y < shape.y; ++y) {
      const auto py = center(grid.origin.y, grid.spacing.y, y);
      for (std::uint32_t z = 0; z < shape.z; ++z, ++site) {
        const auto pz = center(grid.origin.z, grid.spacing.z, z);
        grid.obstacles[site] = solid(px, py, pz) ? std::uint8_t{1} : std::uint8_t{0};
      }
    }
  }
}

// Media enters through the whole `inlet` face and leaves through the face
// opposite: a speed port across the one and a pressure port across the other.
void flow_through(DeviceProjection& projection, GridFace inlet, std::uint32_t signal_count) {
  auto& grid = projection.grid;
  projection.flow = DeviceFlow::ports;
  for (const auto face : {inlet, opposite(inlet)}) {
    const auto extent = grid.face_extent(face);
    const FlowPort port{
        .face = face,
        .patch = {.begin = {0, 0}, .end = extent},
        .kind = face == inlet ? FlowPortKind::speed : FlowPortKind::pressure,
    };
    auto& boundary = grid.boundary(face);
    hold_fixed(boundary, signal_count);
    boundary.patches.push_back({.region = port.patch, .values = std::vector<float>(signal_count)});
    projection.ports.push_back(port);
  }
}

void validate(const TrapChannel& device) {
  if (!all_positive({device.trap.x, device.trap.y, device.trap.z, device.channel_width,
                     device.wall_thickness}) ||
      !std::isfinite(device.channel_length) || device.channel_length < 0.0F) {
    throw ModelError("a trap channel's dimensions must be positive and finite");
  }
}

[[nodiscard]] DeviceProjection project(const TrapChannel& device, bool with_grid, Vec3 spacing,
                                       std::uint32_t signal_count) {
  validate(device);
  const double back_x = device.trap.x;
  const double half_y = static_cast<double>(device.trap.y) * 0.5;
  const double half_z = static_cast<double>(device.trap.z) * 0.5;
  const double far_x = -static_cast<double>(device.channel_width);
  const double half_length = static_cast<double>(device.length()) * 0.5;
  const double thickness = device.wall_thickness;
  const auto outer_x = back_x + thickness;

  DeviceProjection projection;
  // The walls stand proud of the chamber in z, so the nearest face of a wall
  // a cell has entered is never one the chamber blocks.
  const auto wall_top = half_z + thickness;
  const std::array<Block, 3> walls{{
      {.low = {0.0, half_y, -wall_top}, .high = {outer_x, half_length, wall_top}},
      {.low = {0.0, -half_length, -wall_top}, .high = {outer_x, -half_y, wall_top}},
      {.low = {back_x, -half_y - thickness, -wall_top},
       .high = {outer_x, half_y + thickness, wall_top}},
  }};
  for (const auto& wall : walls) {
    projection.boxes.push_back(box_between(wall, ConstraintRegion::outside));
  }
  projection.boxes.push_back(
      box_between({.low = {far_x, -half_length, -half_z}, .high = {outer_x, half_length, half_z}},
                  ConstraintRegion::inside));
  if (!with_grid) {
    return projection;
  }

  require_spacing(spacing);
  lay_lattice(projection.grid,
              {padded(far_x, outer_x, spacing.x), padded(-half_length, half_length, spacing.y),
               padded(-half_z, half_z, spacing.z)},
              spacing, signal_count);
  mark_obstacles(projection.grid, [&](double px, double py, double pz) {
    if (px <= far_x || px >= outer_x || std::abs(pz) >= half_z) {
      return true;
    }
    return (px >= 0.0 && std::abs(py) >= half_y) || px >= back_x;
  });
  flow_through(projection, GridFace::y_lower, signal_count);
  return projection;
}

void validate(const BiopixelTrap& device) {
  if (!all_positive({device.trap_depth, device.trap_width, device.trap_height, device.channel_width,
                     device.channel_height, device.channel_length, device.wall_thickness})) {
    throw ModelError("a biopixel trap's dimensions must be positive and finite");
  }
}

[[nodiscard]] DeviceProjection project(const BiopixelTrap& device, bool with_grid, Vec3 spacing,
                                       std::uint32_t signal_count) {
  validate(device);
  const double depth = device.trap_depth;
  const double half_y = static_cast<double>(device.trap_width) * 0.5;
  const double trap_height = device.trap_height;
  const double channel_width = device.channel_width;
  const double channel_height = device.channel_height;
  const double half_length = static_cast<double>(device.channel_length) * 0.5;
  const double thickness = device.wall_thickness;
  const auto outer_x = depth + thickness;
  const auto top = channel_height + thickness;

  DeviceProjection projection;
  projection.planes.push_back(plane_at(0.0, 1.0F));
  projection.planes.push_back(plane_at(channel_height, -1.0F));
  const std::array<Block, 4> walls{{
      {.low = {0.0, -half_y - thickness, trap_height}, .high = {outer_x, half_y + thickness, top}},
      {.low = {0.0, half_y, -thickness}, .high = {outer_x, half_length, top}},
      {.low = {0.0, -half_length, -thickness}, .high = {outer_x, -half_y, top}},
      {.low = {depth, -half_y - thickness, -thickness}, .high = {outer_x, half_y + thickness, top}},
  }};
  for (const auto& wall : walls) {
    projection.boxes.push_back(box_between(wall, ConstraintRegion::outside));
  }
  BoxConstraintInit chamber;
  chamber.center = narrowed({(depth + thickness - channel_width) * 0.5, 0.0, channel_height * 0.5});
  chamber.half_extents =
      narrowed({(channel_width + depth + thickness) * 0.5, half_length, channel_height * 0.5});
  chamber.coefficient = 1.0F;
  chamber.allowed_region = ConstraintRegion::inside;
  projection.boxes.push_back(chamber);
  if (!with_grid) {
    return projection;
  }

  require_spacing(spacing);
  lay_lattice(
      projection.grid,
      {padded(-channel_width, outer_x, spacing.x), padded(-half_length, half_length, spacing.y),
       padded(0.0, channel_height, spacing.z)},
      spacing, signal_count);
  mark_obstacles(projection.grid, [&](double px, double py, double pz) {
    if (px <= -channel_width || px >= outer_x || pz <= 0.0 || pz >= channel_height) {
      return true;
    }
    if ((px >= 0.0 && std::abs(py) >= half_y) || px >= depth) {
      return true;
    }
    return px >= 0.0 && pz >= trap_height;
  });
  flow_through(projection, GridFace::y_lower, signal_count);
  return projection;
}

// The gap height over a layout's window, as cells between the edges of its
// boxes. Cell (i, j) spans xs[i] to xs[i + 1] and ys[j] to ys[j + 1]; its
// height is that of the tallest box covering it, and zero where no box does.
struct HeightMap {
  std::vector<double> xs;
  std::vector<double> ys;
  std::vector<std::vector<double>> heights;
  double tallest{0.0};
};

// A span along one side of a window.
struct Span {
  double low{0.0};
  double high{0.0};
};

// Along each side of a window, in the order of `sides`, where the geometry
// continues past it.
using Openings = std::array<std::vector<Span>, 4>;

[[nodiscard]] std::size_t side_index(GridFace side) noexcept {
  return static_cast<std::size_t>(std::ranges::find(sides, side) - sides.begin());
}

[[nodiscard]] bool within(const std::vector<Span>& spans, double position) noexcept {
  return std::ranges::any_of(
      spans, [&](const Span& span) { return span.low < position && position < span.high; });
}

[[nodiscard]] std::size_t edge_index(const std::vector<double>& edges, double edge) noexcept {
  return static_cast<std::size_t>(std::ranges::lower_bound(edges, edge) - edges.begin());
}

[[nodiscard]] HeightMap height_map(const Layout& device) {
  HeightMap held;
  held.xs = {0.0, device.size[0]};
  held.ys = {0.0, device.size[1]};
  for (const auto& box : device.boxes) {
    held.xs.insert(held.xs.end(), {box.low.x, box.high.x});
    held.ys.insert(held.ys.end(), {box.low.y, box.high.y});
    held.tallest = std::max<double>(held.tallest, box.high.z);
  }
  for (auto* edges : {&held.xs, &held.ys}) {
    std::ranges::sort(*edges);
    const auto repeated = std::ranges::unique(*edges);
    edges->erase(repeated.begin(), repeated.end());
  }
  held.heights.assign(held.xs.size() - 1, std::vector<double>(held.ys.size() - 1, 0.0));
  for (const auto& box : device.boxes) {
    for (auto i = edge_index(held.xs, box.low.x); i < edge_index(held.xs, box.high.x); ++i) {
      for (auto j = edge_index(held.ys, box.low.y); j < edge_index(held.ys, box.high.y); ++j) {
        held.heights[i][j] = std::max<double>(held.heights[i][j], box.high.z);
      }
    }
  }
  return held;
}

// The heights of the cells against one side of the window, along that side.
[[nodiscard]] std::vector<double> heights_beside(const HeightMap& held, GridFace side) {
  if (on_x_side(side)) {
    return lower_side(side) ? held.heights.front() : held.heights.back();
  }
  std::vector<double> beside;
  beside.reserve(held.heights.size());
  for (const auto& column : held.heights) {
    beside.push_back(lower_side(side) ? column.front() : column.back());
  }
  return beside;
}

// Whether fluid lies against the window's side somewhere within a port's span.
[[nodiscard]] bool opens_fluid(const HeightMap& held, const LayoutPort& port) {
  const auto& edges = on_x_side(port.side) ? held.ys : held.xs;
  const auto beside = heights_beside(held, port.side);
  for (std::size_t cell = 0; cell < beside.size(); ++cell) {
    if (beside[cell] > 0.0 && edges[cell] < port.high && port.low < edges[cell + 1]) {
      return true;
    }
  }
  return false;
}

void validate_ports(const Layout& device, const HeightMap& held) {
  for (std::size_t index = 0; index < device.ports.size(); ++index) {
    const auto& port = device.ports[index];
    if (!is_side(port.side)) {
      throw ModelError("a layout port's side must be a lower or upper x or y face");
    }
    const auto extent = on_x_side(port.side) ? device.size[1] : device.size[0];
    if (!all_finite({port.low, port.high})) {
      throw ModelError("a layout port's span must be finite");
    }
    if (port.high <= port.low || port.low < 0.0F || port.high > extent) {
      throw ModelError("a layout port's span must lie along its side of the window");
    }
    if (port.speed.has_value() && !std::isfinite(*port.speed)) {
      throw ModelError("a layout port's speed must be finite");
    }
    if (!std::isfinite(port.pressure)) {
      throw ModelError("a layout port's pressure must be finite");
    }
    if (std::ranges::any_of(port.media, [](const auto& entry) {
          return !std::isfinite(entry.second) || entry.second < 0.0F;
        })) {
      throw ModelError("a layout port's values must be finite and non-negative");
    }
    for (std::size_t earlier = 0; earlier < index; ++earlier) {
      const auto& other = device.ports[earlier];
      if (other.side == port.side && other.low < port.high && port.low < other.high) {
        throw ModelError("layout ports on one side must not overlap");
      }
    }
    if (!opens_fluid(held, port)) {
      throw ModelError("a layout port must open onto fluid");
    }
  }
  if (std::ranges::all_of(device.ports,
                          [](const LayoutPort& port) { return port.speed.has_value(); })) {
    throw ModelError("a layout device needs a port that holds a pressure");
  }
}

// Checks a layout's dimensions and gives the height map of its boxes.
[[nodiscard]] HeightMap validated(const Layout& device) {
  if (!all_positive({device.size[0], device.size[1]})) {
    throw ModelError("a layout device's size must be two positive finite extents");
  }
  if (!is_side(device.inlet)) {
    throw ModelError("a layout device's inlet must be a lower or upper x or y face");
  }
  if (!all_positive({device.wall_thickness})) {
    throw ModelError("a layout device's wall thickness must be positive and finite");
  }
  if (device.boxes.empty()) {
    throw ModelError("a layout device needs at least one fluid box");
  }
  for (const auto& [low, high] : device.boxes) {
    if (!all_finite({low.x, low.y, low.z, high.x, high.y, high.z})) {
      throw ModelError("a fluid box's corners must be finite");
    }
    if (low.z != 0.0F) {
      throw ModelError("a fluid box must rise from the floor at z = 0");
    }
    if (high.x <= low.x || high.y <= low.y || high.z <= low.z) {
      throw ModelError("a fluid box's high corner must lie beyond its low corner");
    }
    if (low.x < 0.0F || low.y < 0.0F || high.x > device.size[0] || high.y > device.size[1]) {
      throw ModelError("a fluid box must lie inside the window");
    }
  }
  auto held = height_map(device);
  if (!device.ports.empty()) {
    validate_ports(device, held);
    return held;
  }
  for (const auto side : {device.inlet, opposite(device.inlet)}) {
    if (std::ranges::max(heights_beside(held, side)) == 0.0) {
      throw ModelError("a layout device's inlet and outlet faces must both cut fluid");
    }
  }
  return held;
}

[[nodiscard]] Openings openings(const Layout& device) {
  constexpr auto infinity = std::numeric_limits<double>::infinity();
  Openings open;
  if (device.ports.empty()) {
    for (const auto side : {device.inlet, opposite(device.inlet)}) {
      open[side_index(side)].push_back({.low = -infinity, .high = infinity});
    }
    return open;
  }
  for (const auto& port : device.ports) {
    open[side_index(port.side)].push_back({.low = port.low, .high = port.high});
  }
  return open;
}

// The cells along one axis that a position lies in or between.
struct Cells {
  std::array<std::size_t, 2> at{};
  std::size_t count{0};
};

// A position on an edge two cells share lies between both. A position on or
// past the window's lower edge lies in the first cell when the window is open
// there (`below`), so that the geometry continues outward through an opening,
// and in no cell otherwise; likewise past its upper edge.
[[nodiscard]] Cells cells_at(const std::vector<double>& edges, double position, bool below,
                             bool above) noexcept {
  const auto last = edges.size() - 2;
  if (position <= edges.front()) {
    return below ? Cells{.at = {0, 0}, .count = 1} : Cells{};
  }
  if (position >= edges.back()) {
    return above ? Cells{.at = {last, last}, .count = 1} : Cells{};
  }
  const auto cell =
      static_cast<std::size_t>(std::ranges::upper_bound(edges, position) - edges.begin()) - 1;
  if (position == edges[cell]) {
    return {.at = {cell - 1, cell}, .count = 2};
  }
  return {.at = {cell, cell}, .count = 1};
}

// The height of the fluid above a point of the floor, zero inside a wall.
[[nodiscard]] double gap_height(const HeightMap& held, const Openings& open, double x,
                                double y) noexcept {
  const auto columns = cells_at(held.xs, x, within(open[side_index(GridFace::x_lower)], y),
                                within(open[side_index(GridFace::x_upper)], y));
  const auto rows = cells_at(held.ys, y, within(open[side_index(GridFace::y_lower)], x),
                             within(open[side_index(GridFace::y_upper)], x));
  if (columns.count == 0 || rows.count == 0) {
    return 0.0;
  }
  auto lowest = std::numeric_limits<double>::infinity();
  for (std::size_t i = 0; i < columns.count; ++i) {
    for (std::size_t j = 0; j < rows.count; ++j) {
      lowest = std::min(lowest, held.heights[columns.at[i]][rows.at[j]]);
    }
  }
  return lowest;
}

// The distance of a point from the nearest wall of a layout along the three
// axes, positive in fluid and not positive in solid. Every wall of a layout
// faces along an axis, at the floor, at a ceiling, or at an edge of the
// height map where fluid meets solid at the point's height. `x_edges` and
// `y_edges` are the edges of the height map with the ends of the openings in
// the window's sides, where a port narrower than the fluid behind it ends.
[[nodiscard]] double wall_distance(const HeightMap& held, const Openings& open,
                                   const std::vector<double>& x_edges,
                                   const std::vector<double>& y_edges, double x, double y, double z,
                                   double step) noexcept {
  const auto solid = [&](double px, double py) {
    return z <= 0.0 || z >= gap_height(held, open, px, py);
  };
  const auto gap = gap_height(held, open, x, y);
  const auto inside = z > 0.0 && z < gap;
  auto nearest = std::numeric_limits<double>::infinity();
  if (gap > 0.0) {
    nearest = std::min(std::abs(z), std::abs(gap - z));
  }
  // The nearest edge on each side along one axis across which fluid meets
  // solid. Edges are in rising order, so the first found on a side is the
  // nearest there.
  const auto along = [&](const std::vector<double>& edges, double at, bool along_x) {
    const auto changes = [&](double edge) {
      const auto before = along_x ? solid(edge - step, y) : solid(x, edge - step);
      const auto after = along_x ? solid(edge + step, y) : solid(x, edge + step);
      return before != after;
    };
    const auto above = std::ranges::lower_bound(edges, at);
    for (auto edge = above; edge != edges.end(); ++edge) {
      if (changes(*edge)) {
        nearest = std::min(nearest, *edge - at);
        break;
      }
    }
    for (auto edge = above; edge != edges.begin();) {
      --edge;
      if (changes(*edge)) {
        nearest = std::min(nearest, at - *edge);
        break;
      }
    }
  };
  along(x_edges, x, true);
  along(y_edges, y, false);
  return inside ? nearest : -nearest;
}

// A run of cells of one height along x, from cell `first` up to `past`.
struct Run {
  std::size_t first{0};
  std::size_t past{0};
  double height{0.0};

  [[nodiscard]] bool operator==(const Run&) const = default;
};

// Everything lower than the ceiling is solid above its own height: a wall
// where that height is zero, the roof of a shallow cavity otherwise. Runs of
// cells of one height along x that repeat along y merge into one block.
// Blocks stand proud of the ceiling and of the window's sides, and walls of
// the floor, so that a cell pressed into one leaves by the face it entered
// through.
[[nodiscard]] std::vector<Block> wall_blocks(const HeightMap& held, double thickness) {
  const auto edge = [&](const std::vector<double>& edges, std::size_t at) {
    if (at == 0) {
      return edges.front() - thickness;
    }
    return at == edges.size() - 1 ? edges[at] + thickness : edges[at];
  };

  std::vector<Block> blocks;
  const auto close = [&](const Run& run, std::size_t begun, std::size_t ended) {
    blocks.push_back({
        .low = {edge(held.xs, run.first), edge(held.ys, begun),
                run.height != 0.0 ? run.height : -thickness},
        .high = {edge(held.xs, run.past), edge(held.ys, ended), held.tallest + thickness},
    });
  };

  // The runs that continue from earlier rows, with the row each began in.
  std::vector<std::pair<Run, std::size_t>> open_runs;
  const auto rows = held.ys.size() - 1;
  const auto columns = held.xs.size() - 1;
  for (std::size_t j = 0; j < rows; ++j) {
    std::vector<Run> runs;
    std::size_t first = 0;
    for (std::size_t i = 1; i <= columns; ++i) {
      const auto height = held.heights[first][j];
      if (i == columns || held.heights[i][j] != height) {
        if (height < held.tallest) {
          runs.push_back({.first = first, .past = i, .height = height});
        }
        first = i;
      }
    }
    std::erase_if(open_runs, [&](const auto& held_run) {
      if (std::ranges::find(runs, held_run.first) != runs.end()) {
        return false;
      }
      close(held_run.first, held_run.second, j);
      return true;
    });
    for (const auto& run : runs) {
      if (std::ranges::find(open_runs, run, &std::pair<Run, std::size_t>::first) ==
          open_runs.end()) {
        open_runs.emplace_back(run, j);
      }
    }
  }
  for (const auto& [run, begun] : open_runs) {
    close(run, begun, rows);
  }
  return blocks;
}

// The lattice of a layout. In z, and along x and y for a layout with ports,
// site centers start half a step outside the window and continue to the first
// center past its far side, so each port opens through that outer layer of
// sites. Without ports, site centers along the flow axis run from the inlet
// face to the outlet face instead.
[[nodiscard]] std::array<AxisSites, 3> layout_lattice(const Layout& device, double tallest,
                                                      Vec3 spacing) {
  const auto through = [](double extent, double step) {
    return AxisSites{.origin = step * 0.5, .count = std::max(1.0, nearest(extent / step))};
  };
  const auto across = [](double extent, double step) {
    return AxisSites{.origin = -step * 0.5, .count = std::floor((extent / step) + 0.5) + 2.0};
  };
  const auto along_x = device.ports.empty() && on_x_side(device.inlet);
  const auto along_y = device.ports.empty() && !on_x_side(device.inlet);
  return {along_x ? through(device.size[0], spacing.x) : across(device.size[0], spacing.x),
          along_y ? through(device.size[1], spacing.y) : across(device.size[1], spacing.y),
          across(tallest, spacing.z)};
}

// A layout's ports as openings in the faces of its grid: the sites whose
// centers lie strictly within each port's span, through the whole depth.
[[nodiscard]] std::vector<FlowPort> flow_ports(const Layout& device, const SignalGridSpec& grid) {
  std::vector<FlowPort> ports;
  ports.reserve(device.ports.size());
  for (const auto& port : device.ports) {
    const auto on_x = on_x_side(port.side);
    const double origin = on_x ? grid.origin.y : grid.origin.x;
    const double step = on_x ? grid.spacing.y : grid.spacing.x;
    const double count = on_x ? grid.shape.y : grid.shape.x;
    const auto begin = std::max(0.0, std::floor((port.low - origin) / step) + 1.0);
    const auto end = std::min(count, std::ceil((port.high - origin) / step));
    if (end <= begin) {
      throw ModelError("a layout port spans no site of the grid; refine the grid");
    }
    ports.push_back({
        .face = port.side,
        .patch = {.begin = {static_cast<std::uint32_t>(begin), 0},
                  .end = {static_cast<std::uint32_t>(end), grid.shape.z}},
        .kind = port.speed.has_value() ? FlowPortKind::speed : FlowPortKind::pressure,
        .value = detail::port_value(port, 0.0),
    });
  }
  return ports;
}

[[nodiscard]] DeviceProjection project(const Layout& device, bool with_grid, Vec3 spacing,
                                       std::uint32_t signal_count) {
  const auto held = validated(device);
  const double width = device.size[0];
  const double length = device.size[1];

  DeviceProjection projection;
  projection.planes.push_back(plane_at(0.0, 1.0F));
  projection.planes.push_back(plane_at(held.tallest, -1.0F));
  for (const auto& block : wall_blocks(held, device.wall_thickness)) {
    projection.boxes.push_back(box_between(block, ConstraintRegion::outside));
  }
  projection.boxes.push_back(box_between(
      {.low = {0.0, 0.0, 0.0}, .high = {width, length, held.tallest}}, ConstraintRegion::inside));
  if (!with_grid) {
    return projection;
  }

  require_spacing(spacing);
  auto& grid = projection.grid;
  lay_lattice(grid, layout_lattice(device, held.tallest, spacing), spacing, signal_count);
  const auto open = openings(device);
  std::size_t site = 0;
  for (std::uint32_t x = 0; x < grid.shape.x; ++x) {
    const auto px = center(grid.origin.x, grid.spacing.x, x);
    for (std::uint32_t y = 0; y < grid.shape.y; ++y) {
      const auto gap = gap_height(held, open, px, center(grid.origin.y, grid.spacing.y, y));
      for (std::uint32_t z = 0; z < grid.shape.z; ++z, ++site) {
        const auto pz = center(grid.origin.z, grid.spacing.z, z);
        grid.obstacles[site] = (pz <= 0.0 || pz >= gap) ? std::uint8_t{1} : std::uint8_t{0};
      }
    }
  }
  // Resolved flow places each wall where the layout draws it, between sites.
  if (device.resolved_flow) {
    const auto step =
        1.0e-4 * static_cast<double>(std::min({grid.spacing.x, grid.spacing.y, grid.spacing.z}));
    const auto farthest = static_cast<double>(grid.spacing.x) * grid.shape.x +
                          static_cast<double>(grid.spacing.y) * grid.shape.y +
                          static_cast<double>(grid.spacing.z) * grid.shape.z;
    auto x_edges = held.xs;
    auto y_edges = held.ys;
    for (std::size_t side = 0; side < sides.size(); ++side) {
      auto& edges = on_x_side(sides[side]) ? y_edges : x_edges;
      for (const auto& span : open[side]) {
        for (const auto end : {span.low, span.high}) {
          if (std::isfinite(end)) {
            edges.push_back(end);
          }
        }
      }
    }
    for (auto* edges : {&x_edges, &y_edges}) {
      std::ranges::sort(*edges);
      const auto repeated = std::ranges::unique(*edges);
      edges->erase(repeated.begin(), repeated.end());
    }
    grid.wall_distance.resize(grid.obstacles.size());
    site = 0;
    for (std::uint32_t x = 0; x < grid.shape.x; ++x) {
      const auto px = center(grid.origin.x, grid.spacing.x, x);
      for (std::uint32_t y = 0; y < grid.shape.y; ++y) {
        const auto py = center(grid.origin.y, grid.spacing.y, y);
        for (std::uint32_t z = 0; z < grid.shape.z; ++z, ++site) {
          const auto distance = wall_distance(held, open, x_edges, y_edges, px, py,
                                              center(grid.origin.z, grid.spacing.z, z), step);
          grid.wall_distance[site] = static_cast<float>(std::clamp(distance, -farthest, farthest));
        }
      }
    }
  }

  if (device.ports.empty()) {
    flow_through(projection, device.inlet, signal_count);
    return projection;
  }

  projection.flow = DeviceFlow::ports;
  projection.ports = flow_ports(device, grid);
  for (std::size_t index = 0; index < device.ports.size(); ++index) {
    auto& boundary = grid.boundary(device.ports[index].side);
    hold_fixed(boundary, signal_count);
    boundary.patches.push_back(
        {.region = projection.ports[index].patch, .values = std::vector<float>(signal_count)});
  }
  return projection;
}

[[nodiscard]] DeviceProjection project(const Dish& device, bool with_grid, Vec3 spacing,
                                       std::uint32_t signal_count) {
  if (!all_positive({device.radius, device.height}) ||
      !all_finite({device.center.x, device.center.y, device.center.z})) {
    throw ModelError("a dish's radius and height must be positive and finite");
  }
  const double radius = device.radius;
  const double half_height = static_cast<double>(device.height) * 0.5;
  const Point at{device.center.x, device.center.y, device.center.z};

  DeviceProjection projection;
  projection.cylinders.push_back({.center = device.center,
                                  .radius = device.radius,
                                  .half_height = static_cast<float>(half_height),
                                  .coefficient = 1.0F,
                                  .allowed_region = ConstraintRegion::inside});
  if (!with_grid) {
    return projection;
  }

  require_spacing(spacing);
  lay_lattice(projection.grid,
              {padded(at.x - radius, at.x + radius, spacing.x),
               padded(at.y - radius, at.y + radius, spacing.y),
               padded(at.z - half_height, at.z + half_height, spacing.z)},
              spacing, signal_count);
  mark_obstacles(projection.grid, [&](double px, double py, double pz) {
    const auto dx = px - at.x;
    const auto dy = py - at.y;
    return (dx * dx) + (dy * dy) >= radius * radius || std::abs(pz - at.z) >= half_height;
  });
  return projection;
}

// Whether a point lies strictly inside a box.
[[nodiscard]] bool strictly_inside(const BoxConstraintInit& box, double px, double py,
                                   double pz) noexcept {
  return std::abs(px - box.center.x) < box.half_extents.x &&
         std::abs(py - box.center.y) < box.half_extents.y &&
         std::abs(pz - box.center.z) < box.half_extents.z;
}

// Whether a point lies inside a box or on its surface.
[[nodiscard]] bool inside_or_on(const BoxConstraintInit& box, double px, double py,
                                double pz) noexcept {
  return std::abs(px - box.center.x) <= box.half_extents.x &&
         std::abs(py - box.center.y) <= box.half_extents.y &&
         std::abs(pz - box.center.z) <= box.half_extents.z;
}

// The squared distance of a point from a cylinder's axis.
[[nodiscard]] double squared_reach(const CylinderConstraintInit& cylinder, double px,
                                   double py) noexcept {
  const auto dx = px - cylinder.center.x;
  const auto dy = py - cylinder.center.y;
  return (dx * dx) + (dy * dy);
}

[[nodiscard]] bool strictly_inside(const CylinderConstraintInit& cylinder, double px, double py,
                                   double pz) noexcept {
  const double radius = cylinder.radius;
  return squared_reach(cylinder, px, py) < radius * radius &&
         std::abs(pz - cylinder.center.z) < cylinder.half_height;
}

[[nodiscard]] bool inside_or_on(const CylinderConstraintInit& cylinder, double px, double py,
                                double pz) noexcept {
  const double radius = cylinder.radius;
  return squared_reach(cylinder, px, py) <= radius * radius &&
         std::abs(pz - cylinder.center.z) <= cylinder.half_height;
}

// A wall keeps signals out of the region it keeps cells out of. A point on a
// wall's surface belongs to the wall.
template <typename Wall>
[[nodiscard]] bool blocks(const Wall& wall, double px, double py, double pz) noexcept {
  return wall.allowed_region == ConstraintRegion::outside ? inside_or_on(wall, px, py, pz)
                                                          : !strictly_inside(wall, px, py, pz);
}

[[nodiscard]] DeviceProjection project(const Substrate&, bool with_grid, Vec3, std::uint32_t) {
  if (with_grid) {
    throw ModelError("a substrate has no signal lattice. Use a chamber with a lattice");
  }
  DeviceProjection projection;
  projection.planes.push_back(plane_at(0.0, 1.0F));
  return projection;
}

[[nodiscard]] DeviceProjection project(const Chamber& device, bool with_grid, Vec3 /*spacing*/,
                                       std::uint32_t signal_count) {
  DeviceProjection projection;
  projection.planes = device.planes;
  projection.spheres = device.spheres;
  projection.boxes = device.boxes;
  projection.cylinders = device.cylinders;
  if (!with_grid) {
    return projection;
  }
  if (!device.lattice.has_value()) {
    throw ModelError("a chamber that carries signals needs a lattice");
  }

  const auto& lattice = *device.lattice;
  require_spacing(lattice.spacing);
  const auto sites = [](float origin, std::uint32_t count) {
    return AxisSites{.origin = origin, .count = static_cast<double>(count)};
  };
  lay_lattice(projection.grid,
              {sites(lattice.origin.x, lattice.shape.x), sites(lattice.origin.y, lattice.shape.y),
               sites(lattice.origin.z, lattice.shape.z)},
              lattice.spacing, signal_count);
  if (device.walls_block_signals) {
    mark_obstacles(projection.grid, [&](double px, double py, double pz) {
      const auto blocked = [&](const auto& wall) { return blocks(wall, px, py, pz); };
      return std::ranges::any_of(device.boxes, blocked) ||
             std::ranges::any_of(device.cylinders, blocked);
    });
  }
  if (device.y_flow_faces) {
    flow_through(projection, GridFace::y_lower, signal_count);
  }
  return projection;
}

}  // namespace

std::vector<float> gap_mobility(const SignalGridSpec& spec) {
  const auto columns = static_cast<std::size_t>(spec.shape.x) * spec.shape.y;
  const auto depth = static_cast<std::size_t>(spec.shape.z);
  if (!spec.obstacles.empty() && spec.obstacles.size() != columns * depth) {
    throw ModelError("obstacles must hold one flag per grid site");
  }
  const auto fluid = [&](std::size_t site) {
    return spec.obstacles.empty() || spec.obstacles[site] == 0;
  };

  // The fluid sites of each column of sites along z.
  std::vector<std::uint32_t> gaps(columns, 0);
  std::uint32_t tallest = 0;
  for (std::size_t column = 0; column < columns; ++column) {
    for (std::size_t z = 0; z < depth; ++z) {
      gaps[column] += fluid((column * depth) + z) ? 1U : 0U;
    }
    tallest = std::max(tallest, gaps[column]);
  }
  if (tallest == 0) {
    throw ModelError("the grid contains no fluid sites");
  }

  std::vector<float> mobility(columns * depth, 0.0F);
  for (std::size_t column = 0; column < columns; ++column) {
    const auto relative = static_cast<double>(gaps[column]) / tallest;
    for (std::size_t z = 0; z < depth; ++z) {
      const auto site = (column * depth) + z;
      if (fluid(site)) {
        mobility[site] = static_cast<float>(relative * relative);
      }
    }
  }
  return mobility;
}

namespace detail {
namespace {

struct DefaultSpacing {
  [[nodiscard]] Vec3 operator()(const Substrate&) const {
    return {1.0F, 1.0F, 1.0F};
  }
  [[nodiscard]] Vec3 operator()(const TrapChannel& device) const {
    const auto across = device.channel_width / 10.0F;
    return {across, across, device.trap.z / 2.0F};
  }
  [[nodiscard]] Vec3 operator()(const BiopixelTrap& device) const {
    const auto across = device.channel_width / 25.0F;
    return {across, across, device.trap_height / 2.0F};
  }
  [[nodiscard]] Vec3 operator()(const Layout& device) const {
    if (device.boxes.empty()) {
      throw ModelError("a layout device needs at least one fluid box");
    }
    const auto lowest =
        std::ranges::min(device.boxes, {}, [](const FluidBox& box) { return box.high.z; }).high.z;
    const auto across = std::min(device.size[0], device.size[1]) / 32.0F;
    return {across, across, lowest / 2.0F};
  }
  [[nodiscard]] Vec3 operator()(const Dish& device) const {
    const auto across = device.radius / 15.0F;
    return {across, across, device.height / 2.0F};
  }
  [[nodiscard]] Vec3 operator()(const Chamber& device) const {
    return device.lattice.has_value() ? device.lattice->spacing : Vec3{1.0F, 1.0F, 1.0F};
  }
};

}  // namespace

Vec3 default_spacing(const Device& device) {
  return std::visit(DefaultSpacing{}, device);
}

DeviceProjection project_device(const Device& device, bool with_grid, Vec3 spacing,
                                std::uint32_t signal_count) {
  return std::visit(
      [&](const auto& stated) { return project(stated, with_grid, spacing, signal_count); },
      device);
}

}  // namespace detail
}  // namespace microsimulator
