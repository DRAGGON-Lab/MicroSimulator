#include "microsimulator/signals.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <limits>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>

#include "core/parallel.hpp"
#include "core/revision.hpp"
#include "core/shared_constants.hpp"
#include "core/signal_jacobi.hpp"

namespace microsimulator {

namespace detail {

// A grid's layout and the working arrays of the CPU transport. Each array
// holds one value per level and stays zero at obstacle sites, which the
// transport never writes.
struct SignalGridCache {
  // The specification revision the layout describes; zero before the first.
  std::uint64_t revision = 0;
  SignalGridLayout layout;
  std::vector<float> rates;
  std::vector<float> right_hand_side;
  std::vector<float> next;
  std::vector<float> residual;
};

}  // namespace detail

namespace {

// Grid values handed to one thread at a time.
constexpr std::size_t level_grain = 16384;
// Fluid sites handed to one thread at a time.
constexpr std::size_t fluid_grain = 2048;

[[nodiscard]] bool all_finite(std::span<const float> values) {
  return detail::parallel_reduce(
      values.size(), level_grain, true,
      [&](std::size_t begin, std::size_t end) {
        return std::all_of(values.begin() + static_cast<std::ptrdiff_t>(begin),
                           values.begin() + static_cast<std::ptrdiff_t>(end),
                           [](float value) { return std::isfinite(value); });
      },
      [](bool left, bool right) { return left && right; });
}

// Calls body(signal, site, x, y, z) for every fluid site of every signal.
template <typename Body>
void for_each_fluid(const SignalGridSpec& spec, std::span<const std::uint32_t> fluid,
                    const Body& body) {
  const auto plane = static_cast<std::size_t>(spec.shape.y) * spec.shape.z;
  detail::parallel_for(
      spec.signal_count * fluid.size(), fluid_grain, [&](std::size_t begin, std::size_t end) {
        for (std::size_t index = begin; index < end; ++index) {
          const std::size_t site = fluid[index % fluid.size()];
          body(index / fluid.size(), site, static_cast<std::uint32_t>(site / plane),
               static_cast<std::uint32_t>((site % plane) / spec.shape.z),
               static_cast<std::uint32_t>(site % spec.shape.z));
        }
      });
}

std::size_t checked_multiply(std::size_t left, std::size_t right, const char* name) {
  if (right != 0 && left > std::numeric_limits<std::size_t>::max() / right) {
    throw std::overflow_error(std::string("signal grid ") + name + " exceeds address space");
  }
  return left * right;
}

bool finite(Vec3 value) {
  return std::isfinite(value.x) && std::isfinite(value.y) && std::isfinite(value.z);
}

struct AxisWeights {
  std::array<std::uint32_t, 2> indices{};
  std::array<float, 2> weights{1.0F, 0.0F};
  std::size_t count{1};
};

AxisWeights interpolation_axis(float position, float origin, float spacing, std::uint32_t dimension,
                               const char* axis) {
  if (!std::isfinite(position)) {
    throw std::invalid_argument("signal sample position must be finite");
  }
  if (dimension == 1) {
    return {};
  }

  const auto coordinate =
      (static_cast<double>(position) - static_cast<double>(origin)) / static_cast<double>(spacing);
  const auto upper_bound = static_cast<double>(dimension - 1);
  if (coordinate < 0.0 || coordinate > upper_bound) {
    throw std::out_of_range(std::string("signal sample is outside the ") + axis + " grid bound");
  }
  const auto lower = static_cast<std::uint32_t>(std::floor(coordinate));
  if (lower == dimension - 1) {
    return {.indices = {lower, lower}, .weights = {1.0F, 0.0F}, .count = 1};
  }
  const auto fraction = static_cast<float>(coordinate - static_cast<double>(lower));
  return {
      .indices = {lower, lower + 1},
      .weights = {1.0F - fraction, fraction},
      .count = 2,
  };
}

std::size_t flat_site(const GridShape& shape, std::uint32_t x, std::uint32_t y, std::uint32_t z) {
  return (static_cast<std::size_t>(x) * shape.y * shape.z) +
         (static_cast<std::size_t>(y) * shape.z) + z;
}

std::size_t x_face_index(const GridShape& shape, std::uint32_t fx, std::uint32_t y,
                         std::uint32_t z) {
  return (static_cast<std::size_t>(fx) * shape.y * shape.z) +
         (static_cast<std::size_t>(y) * shape.z) + z;
}

std::size_t y_face_index(const GridShape& shape, std::uint32_t x, std::uint32_t fy,
                         std::uint32_t z) {
  return (static_cast<std::size_t>(x) * (shape.y + 1) * shape.z) +
         (static_cast<std::size_t>(fy) * shape.z) + z;
}

std::size_t z_face_index(const GridShape& shape, std::uint32_t x, std::uint32_t y,
                         std::uint32_t fz) {
  return (static_cast<std::size_t>(x) * shape.y * (shape.z + 1)) +
         (static_cast<std::size_t>(y) * (shape.z + 1)) + fz;
}

struct FaceVelocities {
  float lower[3];
  float upper[3];
};

// The velocities through a site's six faces: zero where the grid has no
// velocity field.
FaceVelocities face_velocities(const SignalGridSpec& spec, std::uint32_t x, std::uint32_t y,
                               std::uint32_t z) {
  FaceVelocities result{};
  if (spec.velocity_field.has_value()) {
    const auto& field = *spec.velocity_field;
    result.lower[0] = field.x_faces[x_face_index(spec.shape, x, y, z)];
    result.upper[0] = field.x_faces[x_face_index(spec.shape, x + 1, y, z)];
    result.lower[1] = field.y_faces[y_face_index(spec.shape, x, y, z)];
    result.upper[1] = field.y_faces[y_face_index(spec.shape, x, y + 1, z)];
    result.lower[2] = field.z_faces[z_face_index(spec.shape, x, y, z)];
    result.upper[2] = field.z_faces[z_face_index(spec.shape, x, y, z + 1)];
  }
  return result;
}

// The exterior stencil value beyond a boundary site whose two in-plane indices
// are `first` and `second`.
float boundary_value(const GridBoundary& boundary, std::size_t signal, float current,
                     std::uint32_t first, std::uint32_t second) {
  switch (boundary.kind) {
    case GridBoundaryKind::no_flux:
      return current;
    case GridBoundaryKind::fixed:
      return boundary.values_at(first, second)[signal];
  }
  throw std::logic_error("unknown signal grid boundary kind");
}

bool solid_at(const SignalGridSpec& spec, std::uint32_t x, std::uint32_t y, std::uint32_t z) {
  return spec.has_obstacles() && spec.obstacles[flat_site(spec.shape, x, y, z)] != 0;
}

// What the van Leer scheme adds to the upwind site's concentration at a face:
// half the limited slope, 0.5 * psi(r) * ahead with r = behind / ahead and
// psi(r) = (r + |r|) / (1 + |r|), where `behind` is the upwind site's level
// less that of the site beyond it, and `ahead` the downwind site's less the
// upwind site's. It is zero at an extremum, where the two disagree in sign.
float van_leer_increment(float behind, float ahead) {
  return behind * ahead > 0.0F ? behind * ahead / (behind + ahead) : 0.0F;
}

struct FaceClosure {
  bool lower[3];
  bool upper[3];
};

FaceClosure face_closure(const SignalGridSpec& spec, std::uint32_t x, std::uint32_t y,
                         std::uint32_t z) {
  const std::array<const GridBoundary*, 3> lower_boundaries{&spec.x_lower, &spec.y_lower,
                                                            &spec.z_lower};
  const std::array<const GridBoundary*, 3> upper_boundaries{&spec.x_upper, &spec.y_upper,
                                                            &spec.z_upper};
  const std::array<std::uint32_t, 3> dimensions{spec.shape.x, spec.shape.y, spec.shape.z};
  const std::array<std::uint32_t, 3> coordinates{x, y, z};
  FaceClosure closure{};
  for (std::size_t axis = 0; axis < dimensions.size(); ++axis) {
    auto lower_neighbor = coordinates;
    auto upper_neighbor = coordinates;
    if (coordinates[axis] == 0) {
      switch (lower_boundaries[axis]->kind) {
        case GridBoundaryKind::no_flux:
          closure.lower[axis] = true;
          break;
        case GridBoundaryKind::fixed:
          break;
      }
    } else {
      lower_neighbor[axis] = coordinates[axis] - 1;
      closure.lower[axis] = solid_at(spec, lower_neighbor[0], lower_neighbor[1], lower_neighbor[2]);
    }
    if (coordinates[axis] + 1 == dimensions[axis]) {
      switch (upper_boundaries[axis]->kind) {
        case GridBoundaryKind::no_flux:
          closure.upper[axis] = true;
          break;
        case GridBoundaryKind::fixed:
          break;
      }
    } else {
      upper_neighbor[axis] = coordinates[axis] + 1;
      closure.upper[axis] = solid_at(spec, upper_neighbor[0], upper_neighbor[1], upper_neighbor[2]);
    }
  }
  return closure;
}

// The share of the diffusivity that each of a site's six faces keeps. A face
// between two sites keeps the harmonic mean of theirs, which carries the flux
// of two half spacings in series, and one on the exterior keeps the site's.
struct FaceShare {
  std::array<float, 3> lower{1.0F, 1.0F, 1.0F};
  std::array<float, 3> upper{1.0F, 1.0F, 1.0F};
};

FaceShare face_share(const SignalGridSpec& spec, std::uint32_t x, std::uint32_t y,
                     std::uint32_t z) {
  FaceShare shares;
  if (spec.diffusion_share.empty()) {
    return shares;
  }
  const auto own = spec.diffusion_share[flat_site(spec.shape, x, y, z)];
  const auto with = [&](std::uint32_t nx, std::uint32_t ny, std::uint32_t nz) {
    const auto other = spec.diffusion_share[flat_site(spec.shape, nx, ny, nz)];
    const auto both = own + other;
    return both > 0.0F ? 2.0F * own * other / both : 0.0F;
  };
  shares.lower = {x == 0 ? own : with(x - 1, y, z), y == 0 ? own : with(x, y - 1, z),
                  z == 0 ? own : with(x, y, z - 1)};
  shares.upper = {x + 1 == spec.shape.x ? own : with(x + 1, y, z),
                  y + 1 == spec.shape.y ? own : with(x, y + 1, z),
                  z + 1 == spec.shape.z ? own : with(x, y, z + 1)};
  return shares;
}

float signal_operator_diagonal(const SignalGridSpec& spec, std::size_t signal, std::uint32_t x,
                               std::uint32_t y, std::uint32_t z) {
  if (solid_at(spec, x, y, z)) {
    return 0.0F;
  }
  const std::array<std::uint32_t, 3> dimensions{spec.shape.x, spec.shape.y, spec.shape.z};
  const std::array<float, 3> spacing{spec.spacing.x, spec.spacing.y, spec.spacing.z};
  const auto faces = face_velocities(spec, x, y, z);
  const auto closure = face_closure(spec, x, y, z);
  const auto share = face_share(spec, x, y, z);
  float diagonal = 0.0F;
  for (std::size_t axis = 0; axis < dimensions.size(); ++axis) {
    if (dimensions[axis] == 1) {
      continue;
    }
    const auto inverse_spacing = 1.0F / spacing[axis];
    const auto diffusion_scale = spec.diffusion[signal] * inverse_spacing * inverse_spacing;
    diagonal -= diffusion_scale * (share.lower[axis] + share.upper[axis]);
    if (closure.lower[axis]) {
      diagonal += diffusion_scale * share.lower[axis];
    }
    if (closure.upper[axis]) {
      diagonal += diffusion_scale * share.upper[axis];
    }
    if (!closure.upper[axis] && faces.upper[axis] > 0.0F) {
      diagonal -= faces.upper[axis] * inverse_spacing;
    }
    if (!closure.lower[axis] && faces.lower[axis] < 0.0F) {
      diagonal += faces.lower[axis] * inverse_spacing;
    }
  }
  if (spec.reaction.has_value()) {
    const auto site = flat_site(spec.shape, x, y, z);
    diagonal -= spec.reaction->loss_rates[(signal * spec.site_count()) + site];
  }
  return diagonal;
}

// The root mean square, over every level of the grid, of values that are zero
// at obstacle sites.
float rms(const SignalGrid& grid, std::span<const float> values) {
  if (values.empty()) {
    return 0.0F;
  }
  const std::span<const std::uint32_t> fluid = grid.layout().fluid_sites;
  const auto sites = grid.spec().site_count();
  const auto sum = detail::parallel_reduce(
      grid.spec().signal_count * fluid.size(), fluid_grain, 0.0,
      [&](std::size_t begin, std::size_t end) {
        double piece = 0.0;
        for (std::size_t index = begin; index < end; ++index) {
          const auto value = static_cast<double>(
              values[((index / fluid.size()) * sites) + fluid[index % fluid.size()]]);
          piece += value * value;
        }
        return piece;
      },
      [](double left, double right) { return left + right; });
  return static_cast<float>(std::sqrt(sum / static_cast<double>(values.size())));
}

}  // namespace

SignalGridStencil signal_grid_stencil(const SignalGridSpec& spec, Vec3 position) {
  spec.validate_lattice();
  const auto x = interpolation_axis(position.x, spec.origin.x, spec.spacing.x, spec.shape.x, "x");
  const auto y = interpolation_axis(position.y, spec.origin.y, spec.spacing.y, spec.shape.y, "y");
  const auto z = interpolation_axis(position.z, spec.origin.z, spec.spacing.z, spec.shape.z, "z");
  SignalGridStencil result;
  std::array<std::array<std::uint32_t, 3>, 8> coordinates{};
  for (std::size_t xi = 0; xi < x.count; ++xi) {
    for (std::size_t yi = 0; yi < y.count; ++yi) {
      for (std::size_t zi = 0; zi < z.count; ++zi) {
        coordinates[result.count] = {x.indices[xi], y.indices[yi], z.indices[zi]};
        result.sites[result.count] = static_cast<std::uint32_t>(
            flat_site(spec.shape, x.indices[xi], y.indices[yi], z.indices[zi]));
        result.weights[result.count] = x.weights[xi] * y.weights[yi] * z.weights[zi];
        ++result.count;
      }
    }
  }
  if (spec.has_obstacles()) {
    // Only the face-connected fluid component of the strongest interpolation
    // weight is read. Corner contact is not flow.
    std::size_t seed = result.count;
    for (std::size_t i = 0; i < result.count; ++i) {
      if (spec.solid_site(result.sites[i])) result.weights[i] = 0.0F;
      if (result.weights[i] > 0.0F &&
          (seed == result.count || result.weights[i] > result.weights[seed]))
        seed = i;
    }
    if (seed == result.count) {
      result.entirely_solid = true;
      return result;
    }
    std::array<bool, 8> connected{};
    connected[seed] = true;
    // The component grows by at least one site per pass until it is whole.
    for (bool grew = true; grew;) {
      grew = false;
      for (std::size_t i = 0; i < result.count; ++i) {
        if (result.weights[i] <= 0.0F || connected[i]) continue;
        for (std::size_t j = 0; j < result.count; ++j) {
          unsigned distance = 0;
          for (std::size_t axis = 0; axis < 3; ++axis) {
            distance += static_cast<unsigned>(std::abs(static_cast<int>(coordinates[i][axis]) -
                                                       static_cast<int>(coordinates[j][axis])));
          }
          if (connected[j] && distance == 1) {
            connected[i] = true;
            grew = true;
            break;
          }
        }
      }
    }
    float total = 0.0F;
    for (std::size_t i = 0; i < result.count; ++i) {
      if (!connected[i]) result.weights[i] = 0.0F;
      total += result.weights[i];
    }
    for (std::size_t i = 0; i < result.count; ++i) result.weights[i] /= total;
  }
  return result;
}

std::span<const float> GridBoundary::values_at(std::uint32_t first,
                                               std::uint32_t second) const noexcept {
  for (auto patch = patches.rbegin(); patch != patches.rend(); ++patch) {
    if (patch->region.contains(first, second)) {
      return patch->values;
    }
  }
  return values;
}

void GridBoundary::validate(std::size_t signal_count) const {
  const auto validate_values = [&](const std::vector<float>& candidate) {
    if (candidate.size() != signal_count) {
      throw std::invalid_argument("fixed signal grid boundary values must match signal count");
    }
    for (const auto value : candidate) {
      if (!std::isfinite(value) || value < 0.0F) {
        throw std::invalid_argument(
            "fixed signal grid boundary values must be finite and non-negative");
      }
    }
  };
  switch (kind) {
    case GridBoundaryKind::no_flux:
      if (!values.empty() || !patches.empty()) {
        throw std::invalid_argument("non-fixed signal grid boundaries cannot have values");
      }
      return;
    case GridBoundaryKind::fixed:
      validate_values(values);
      for (const auto& patch : patches) {
        if (patch.region.end[0] <= patch.region.begin[0] ||
            patch.region.end[1] <= patch.region.begin[1]) {
          throw std::invalid_argument("signal grid boundary patches must hold at least one site");
        }
        validate_values(patch.values);
      }
      return;
  }
  throw std::invalid_argument("unknown signal grid boundary kind");
}

void SignalSolveParameters::validate() const {
  if (max_iterations == 0) {
    throw std::invalid_argument("signal solver iteration limit must be positive");
  }
  if (!std::isfinite(absolute_tolerance) || absolute_tolerance < 0.0F ||
      !std::isfinite(relative_tolerance) || relative_tolerance < 0.0F ||
      (absolute_tolerance == 0.0F && relative_tolerance == 0.0F)) {
    throw std::invalid_argument("signal solver tolerances must be finite and non-negative");
  }
}

void SignalGridAffineReaction::validate(std::size_t level_count) const {
  if (source_rates.size() != level_count || loss_rates.size() != level_count) {
    throw std::invalid_argument(
        "signal grid affine reaction arrays must match the grid level count");
  }
  for (const auto value : source_rates) {
    if (!std::isfinite(value) || value < 0.0F) {
      throw std::invalid_argument(
          "signal grid affine source rates must be finite and non-negative");
    }
  }
  for (const auto value : loss_rates) {
    if (!std::isfinite(value) || value < 0.0F) {
      throw std::invalid_argument("signal grid affine loss rates must be finite and non-negative");
    }
  }
}

const GridBoundary& SignalGridSpec::boundary(GridFace face) const {
  switch (face) {
    case GridFace::x_lower:
      return x_lower;
    case GridFace::x_upper:
      return x_upper;
    case GridFace::y_lower:
      return y_lower;
    case GridFace::y_upper:
      return y_upper;
    case GridFace::z_lower:
      return z_lower;
    case GridFace::z_upper:
      return z_upper;
  }
  throw std::invalid_argument("unknown signal grid face");
}

GridBoundary& SignalGridSpec::boundary(GridFace face) {
  return const_cast<GridBoundary&>(std::as_const(*this).boundary(face));
}

std::array<std::uint32_t, 2> SignalGridSpec::face_extent(GridFace face) const noexcept {
  switch (face) {
    case GridFace::x_lower:
    case GridFace::x_upper:
      return {shape.y, shape.z};
    case GridFace::y_lower:
    case GridFace::y_upper:
      return {shape.x, shape.z};
    case GridFace::z_lower:
    case GridFace::z_upper:
      break;
  }
  return {shape.x, shape.y};
}

std::size_t SignalGridSpec::site_count() const {
  const auto xy = checked_multiply(shape.x, shape.y, "site count");
  return checked_multiply(xy, shape.z, "site count");
}

std::size_t SignalGridSpec::level_count() const {
  return checked_multiply(signal_count, site_count(), "level count");
}

float SignalGridSpec::voxel_volume() const noexcept {
  return spacing.x * spacing.y * spacing.z;
}

std::size_t SignalGridSpec::x_face_count() const {
  return checked_multiply(static_cast<std::size_t>(shape.x) + 1,
                          checked_multiply(shape.y, shape.z, "face plane"), "x face count");
}

std::size_t SignalGridSpec::y_face_count() const {
  return checked_multiply(static_cast<std::size_t>(shape.y) + 1,
                          checked_multiply(shape.x, shape.z, "face plane"), "y face count");
}

std::size_t SignalGridSpec::z_face_count() const {
  return checked_multiply(static_cast<std::size_t>(shape.z) + 1,
                          checked_multiply(shape.x, shape.y, "face plane"), "z face count");
}

bool SignalGridSpec::has_obstacles() const noexcept {
  return !obstacles.empty();
}

bool SignalGridSpec::solid_site(std::size_t site) const noexcept {
  return !obstacles.empty() && obstacles[site] != 0;
}

void SignalGridSpec::validate_lattice() const {
  if (signal_count == 0) {
    throw std::invalid_argument("signal grid must contain at least one signal");
  }
  if (shape.x == 0 || shape.y == 0 || shape.z == 0) {
    throw std::invalid_argument("signal grid dimensions must be positive");
  }
  if (!finite(origin)) {
    throw std::invalid_argument("signal grid origin must be finite");
  }
  if (!finite(spacing) || spacing.x <= 0.0F || spacing.y <= 0.0F || spacing.z <= 0.0F) {
    throw std::invalid_argument("signal grid spacing must be finite and positive");
  }
  if (!obstacles.empty() && obstacles.size() != site_count()) {
    throw std::invalid_argument("signal grid obstacle mask must cover every site");
  }
  if (!wall_distance.empty()) {
    if (wall_distance.size() != site_count()) {
      throw std::invalid_argument("signal grid wall distance must cover every site");
    }
    for (std::size_t site = 0; site < wall_distance.size(); ++site) {
      if (!std::isfinite(wall_distance[site])) {
        throw std::invalid_argument("signal grid wall distance must be finite");
      }
      if ((wall_distance[site] > 0.0F) == solid_site(site)) {
        throw std::invalid_argument(
            "signal grid wall distance must be positive at fluid sites and at no others");
      }
    }
  }
  if (!diffusion_share.empty()) {
    if (diffusion_share.size() != site_count()) {
      throw std::invalid_argument("signal grid diffusion share must cover every site");
    }
    if (!std::ranges::all_of(diffusion_share,
                             [](float share) { return share >= 0.0F && share <= 1.0F; })) {
      throw std::invalid_argument("signal grid diffusion share must lie between zero and one");
    }
  }
  if (velocity_field.has_value()) {
    const auto& field = *velocity_field;
    if (field.x_faces.size() != x_face_count() || field.y_faces.size() != y_face_count() ||
        field.z_faces.size() != z_face_count()) {
      throw std::invalid_argument("signal grid velocity field must cover every lattice face");
    }
  }
}

void SignalGridSpec::validate() const {
  validate_lattice();
  if (diffusion.size() != signal_count) {
    throw std::invalid_argument("signal grid diffusion must match signal count");
  }
  for (const auto value : diffusion) {
    if (!std::isfinite(value) || value < 0.0F) {
      throw std::invalid_argument("signal diffusion must be finite and non-negative");
    }
  }
  if (reaction.has_value()) {
    reaction->validate(level_count());
  }
  if (!obstacles.empty()) {
    for (const auto value : obstacles) {
      if (value > 1) {
        throw std::invalid_argument("signal grid obstacle mask values must be 0 or 1");
      }
    }
    if (reaction.has_value()) {
      const auto sites = site_count();
      for (std::size_t signal = 0; signal < signal_count; ++signal) {
        for (std::size_t site = 0; site < sites; ++site) {
          if (obstacles[site] != 0 && (reaction->source_rates[(signal * sites) + site] != 0.0F ||
                                       reaction->loss_rates[(signal * sites) + site] != 0.0F)) {
            throw std::invalid_argument(
                "signal grid affine reaction must be zero at obstacle sites");
          }
        }
      }
    }
  }
  if (velocity_field.has_value()) {
    const auto& field = *velocity_field;
    for (const auto* faces : {&field.x_faces, &field.y_faces, &field.z_faces}) {
      for (const auto value : *faces) {
        if (!std::isfinite(value)) {
          throw std::invalid_argument("signal grid velocity field values must be finite");
        }
      }
    }
    for (std::uint32_t x = 0; x < shape.x; ++x) {
      for (std::uint32_t y = 0; y < shape.y; ++y) {
        for (std::uint32_t z = 0; z < shape.z; ++z) {
          const auto closure = face_closure(*this, x, y, z);
          const auto faces = face_velocities(*this, x, y, z);
          const auto solid_here = solid_site(flat_site(shape, x, y, z));
          const std::array<std::uint32_t, 3> dimensions{shape.x, shape.y, shape.z};
          for (std::size_t axis = 0; axis < dimensions.size(); ++axis) {
            if (dimensions[axis] == 1) {
              continue;
            }
            if ((closure.lower[axis] || solid_here) && faces.lower[axis] != 0.0F) {
              throw std::invalid_argument(
                  "signal grid velocity field must be zero on closed faces");
            }
            if ((closure.upper[axis] || solid_here) && faces.upper[axis] != 0.0F) {
              throw std::invalid_argument(
                  "signal grid velocity field must be zero on closed faces");
            }
          }
        }
      }
    }
  }
  switch (advection_scheme) {
    case SignalAdvectionKind::upwind:
    case SignalAdvectionKind::van_leer:
      break;
    default:
      throw std::invalid_argument("unknown signal advection scheme");
  }
  solver.validate();
  for (const auto face : {GridFace::x_lower, GridFace::x_upper, GridFace::y_lower,
                          GridFace::y_upper, GridFace::z_lower, GridFace::z_upper}) {
    const auto& held = boundary(face);
    held.validate(signal_count);
    const auto extent = face_extent(face);
    for (const auto& patch : held.patches) {
      if (patch.region.end[0] > extent[0] || patch.region.end[1] > extent[1]) {
        throw std::invalid_argument("signal grid boundary patches must lie on their face");
      }
    }
  }
  const auto levels = level_count();
  if (levels > std::numeric_limits<std::uint32_t>::max()) {
    throw std::overflow_error("signal grid level count exceeds the uint32 index space");
  }
}

void validate_signal_levels(const SignalGridSpec& spec, std::span<const float> levels) {
  if (levels.size() != spec.level_count()) {
    throw std::invalid_argument("signal grid level count does not match its specification");
  }
  // What is wrong with a range of levels, if anything: 1 for a level that is
  // not finite or is negative, 2 for one that is not zero at an obstacle.
  const auto sites = spec.site_count();
  const auto obstacles = spec.has_obstacles();
  const auto fault = detail::parallel_reduce(
      levels.size(), level_grain, 0,
      [&](std::size_t begin, std::size_t end) {
        int found = 0;
        for (std::size_t index = begin; index < end; ++index) {
          const auto level = levels[index];
          if (!std::isfinite(level) || level < 0.0F) {
            return 1;
          }
          if (obstacles && level != 0.0F && spec.solid_site(index % sites)) {
            found = 2;
          }
        }
        return found;
      },
      [](int left, int right) { return left == 1 || right == 1 ? 1 : std::max(left, right); });
  if (fault == 1) {
    throw std::invalid_argument("signal grid levels must be finite and non-negative");
  }
  if (fault == 2) {
    throw std::invalid_argument("signal grid levels must be zero at obstacle sites");
  }
}

void SignalGridCheckpoint::validate() const {
  spec.validate();
  validate_signal_levels(spec, levels);
}

SignalGrid::SignalGrid(const SignalGridSpec& spec, std::vector<float> levels)
    : spec_(spec), levels_(std::move(levels)), revision_(detail::next_revision()) {
  spec_.validate();
  if (levels_.empty()) {
    levels_.resize(spec_.level_count(), 0.0F);
  }
  validate_signal_levels(spec_, levels_);
}

SignalGrid::SignalGrid(const SignalGridCheckpoint& checkpoint)
    : spec_(checkpoint.spec), levels_(checkpoint.levels), revision_(detail::next_revision()) {
  validate();
}

const SignalGridSpec& SignalGrid::spec() const noexcept {
  return spec_;
}

std::uint64_t SignalGrid::revision() const noexcept {
  return revision_;
}

float SignalGridLayout::implicit_operator_scale(float implicit_dt) const noexcept {
  return std::max(1.0F, 1.0F - (implicit_dt * least_diagonal));
}

const SignalGridLayout& SignalGrid::layout() const {
  return transport_cache().layout;
}

detail::SignalGridCache& SignalGrid::transport_cache() const {
  if (cache_.held == nullptr) {
    cache_.held = std::make_shared<detail::SignalGridCache>();
  }
  auto& cache = *cache_.held;
  if (cache.revision == revision_) {
    return cache;
  }
  auto& layout = cache.layout;
  const auto sites = spec_.site_count();
  layout.fluid_sites.clear();
  if (spec_.has_obstacles()) {
    for (std::size_t site = 0; site < sites; ++site) {
      if (spec_.obstacles[site] == 0) {
        layout.fluid_sites.push_back(static_cast<std::uint32_t>(site));
      }
    }
  } else {
    layout.fluid_sites.resize(sites);
    std::iota(layout.fluid_sites.begin(), layout.fluid_sites.end(), std::uint32_t{0});
  }
  const std::span<const std::uint32_t> fluid = layout.fluid_sites;
  layout.diagonal.assign(spec_.signal_count * fluid.size(), 0.0F);
  const auto plane = static_cast<std::size_t>(spec_.shape.y) * spec_.shape.z;
  const auto coordinates = [&](std::size_t site) {
    return std::array<std::uint32_t, 3>{static_cast<std::uint32_t>(site / plane),
                                        static_cast<std::uint32_t>((site % plane) / spec_.shape.z),
                                        static_cast<std::uint32_t>(site % spec_.shape.z)};
  };
  layout.least_diagonal = detail::parallel_reduce(
      layout.diagonal.size(), fluid_grain, 0.0F,
      [&](std::size_t begin, std::size_t end) {
        auto least = 0.0F;
        for (std::size_t index = begin; index < end; ++index) {
          const auto at = coordinates(fluid[index % fluid.size()]);
          layout.diagonal[index] =
              signal_operator_diagonal(spec_, index / fluid.size(), at[0], at[1], at[2]);
          least = std::min(least, layout.diagonal[index]);
        }
        return least;
      },
      [](float left, float right) { return std::min(left, right); });
  cache.revision = revision_;
  return cache;
}

std::span<const float> SignalGrid::levels() const& noexcept {
  return levels_;
}

std::vector<float> SignalGrid::sample(Vec3 position) const {
  const auto stencil = signal_grid_stencil(spec_, position);
  if (stencil.entirely_solid) {
    throw std::invalid_argument("signal sample position is inside a grid obstacle");
  }
  const auto sites = spec_.site_count();
  std::vector<float> result(spec_.signal_count, 0.0F);
  for (std::size_t entry = 0; entry < stencil.count; ++entry) {
    for (std::size_t signal = 0; signal < spec_.signal_count; ++signal) {
      result[signal] += stencil.weights[entry] * levels_[(signal * sites) + stencil.sites[entry]];
    }
  }
  return result;
}

SignalGridCheckpoint SignalGrid::checkpoint() const {
  validate();
  return {.spec = spec_, .levels = levels_};
}

void SignalGrid::set_levels(std::span<const float> levels) {
  replace_levels(std::vector<float>(levels.begin(), levels.end()));
}

std::string signal_solve_failure(std::string_view solve, const SignalGridSpec& spec,
                                 std::uint32_t iterations) {
  auto message =
      std::string(solve) + " did not converge after " + std::to_string(iterations) + " iterations";
  if (spec.advection_scheme == SignalAdvectionKind::van_leer) {
    message +=
        "; under the van Leer scheme, shorten the step until flow crosses only a few "
        "sites in one";
  }
  return message;
}

void settle_step_levels(std::vector<float>& levels) {
  const auto largest = detail::parallel_reduce(
      levels.size(), level_grain, 0.0F,
      [&](std::size_t begin, std::size_t end) {
        auto value = 0.0F;
        for (std::size_t index = begin; index < end; ++index) {
          value = std::max(value, levels[index]);
        }
        return value;
      },
      [](float left, float right) { return std::max(left, right); });
  const auto rounding = -16.0F * shared::float_epsilon * largest;
  detail::parallel_for(levels.size(), level_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t index = begin; index < end; ++index) {
      if (levels[index] < 0.0F && levels[index] >= rounding) {
        levels[index] = 0.0F;
      }
    }
  });
}

void SignalGrid::accept_step(std::vector<float> levels) {
  settle_step_levels(levels);
  replace_levels(std::move(levels));
}

void SignalGrid::replace_levels(std::vector<float> levels) {
  validate_signal_levels(spec_, levels);
  levels_ = std::move(levels);
}

void SignalGrid::set_velocity_field(std::optional<SignalGridVelocityField> field) {
  // The field is validated in place and put back if it is refused, so that
  // neither outcome copies the specification.
  std::swap(spec_.velocity_field, field);
  try {
    spec_.validate();
  } catch (...) {
    std::swap(spec_.velocity_field, field);
    throw;
  }
  revision_ = detail::next_revision();
}

void SignalGrid::set_boundary_values(GridFace face, std::span<const float> values) {
  auto& boundary = spec_.boundary(face);
  if (boundary.kind != GridBoundaryKind::fixed) {
    throw std::logic_error("only a fixed signal grid boundary has values to set");
  }
  GridBoundary candidate{.kind = GridBoundaryKind::fixed,
                         .values = std::vector<float>(values.begin(), values.end()),
                         .patches = boundary.patches};
  candidate.validate(spec_.signal_count);
  boundary = std::move(candidate);
  revision_ = detail::next_revision();
}

void SignalGrid::set_boundary_patch_values(GridFace face, std::size_t patch,
                                           std::span<const float> values) {
  auto& boundary = spec_.boundary(face);
  if (boundary.kind != GridBoundaryKind::fixed) {
    throw std::logic_error("only a fixed signal grid boundary has values to set");
  }
  if (patch >= boundary.patches.size()) {
    throw std::out_of_range("signal grid boundary has no such patch");
  }
  auto candidate = boundary;
  candidate.patches[patch].values.assign(values.begin(), values.end());
  candidate.validate(spec_.signal_count);
  boundary = std::move(candidate);
  revision_ = detail::next_revision();
}

void SignalGrid::set_reaction(std::optional<SignalGridAffineReaction> reaction) {
  std::swap(spec_.reaction, reaction);
  try {
    spec_.validate();
  } catch (...) {
    std::swap(spec_.reaction, reaction);
    throw;
  }
  revision_ = detail::next_revision();
}

void SignalGrid::set_diffusion_share(std::vector<float> share) {
  std::swap(spec_.diffusion_share, share);
  try {
    spec_.validate();
  } catch (...) {
    std::swap(spec_.diffusion_share, share);
    throw;
  }
  revision_ = detail::next_revision();
}

void SignalGrid::validate() const {
  spec_.validate();
  validate_signal_levels(spec_, levels_);
}

namespace {

// What the rates of a grid are of.
enum class RatesOf : std::uint8_t {
  // Levels, with what the reservoirs and the sources bring in.
  levels,
  // A change of the levels, which the reservoirs and the sources do not alter.
  change,
};

// The levels whose slopes the van Leer limiter reads: `levels` and, unless it
// is empty, a change of them. Without levels nothing is limited.
struct LimitedLevels {
  std::span<const float> levels;
  std::span<const float> change;

  // The difference of two levels, from differences, so that its rounding does
  // not grow with the levels.
  [[nodiscard]] float difference(std::size_t of, std::size_t from) const noexcept {
    const auto held = levels[of] - levels[from];
    return change.empty() ? held : held + (change[of] - change[from]);
  }
};

// Transport rates of a grid whose invariants the caller has already validated.
void transport_rates_into(const SignalGrid& grid, std::span<const float> levels, RatesOf of,
                          LimitedLevels limited, std::vector<float>& rates) {
  const auto& spec = grid.spec();
  if (levels.size() != spec.level_count()) {
    throw std::invalid_argument("signal transport level count does not match the grid");
  }
  const auto sites = spec.site_count();
  // Only fluid sites are written, so the rates at obstacle sites are zero as
  // long as the array began so.
  if (rates.size() != levels.size()) {
    rates.assign(levels.size(), 0.0F);
  }
  std::atomic<bool> finite_levels{true};

  const auto level = [&](std::size_t signal, std::uint32_t x, std::uint32_t y, std::uint32_t z) {
    return levels[(signal * sites) + flat_site(spec.shape, x, y, z)];
  };

  for_each_fluid(
      spec, grid.layout().fluid_sites,
      [&](std::size_t signal, std::size_t fluid_site, std::uint32_t x, std::uint32_t y,
          std::uint32_t z) {
        const auto diffusion = spec.diffusion[signal];
        const std::array<float, 3> spacing{spec.spacing.x, spec.spacing.y, spec.spacing.z};
        const auto current = levels[(signal * sites) + fluid_site];
        if (!std::isfinite(current)) {
          finite_levels.store(false, std::memory_order_relaxed);
        }
        const auto faces = face_velocities(spec, x, y, z);
        const auto closure = face_closure(spec, x, y, z);
        const auto share = face_share(spec, x, y, z);
        const auto outside = [&](const GridBoundary& boundary, std::uint32_t first,
                                 std::uint32_t second) {
          return of == RatesOf::change && boundary.kind == GridBoundaryKind::fixed
                     ? 0.0F
                     : boundary_value(boundary, signal, current, first, second);
        };
        std::array<float, 3> lower{};
        std::array<float, 3> upper{};
        lower[0] = x == 0 ? outside(spec.x_lower, y, z) : level(signal, x - 1, y, z);
        upper[0] = x + 1 == spec.shape.x ? outside(spec.x_upper, y, z) : level(signal, x + 1, y, z);
        lower[1] = y == 0 ? outside(spec.y_lower, x, z) : level(signal, x, y - 1, z);
        upper[1] = y + 1 == spec.shape.y ? outside(spec.y_upper, x, z) : level(signal, x, y + 1, z);
        lower[2] = z == 0 ? outside(spec.z_lower, x, y) : level(signal, x, y, z - 1);
        upper[2] = z + 1 == spec.shape.z ? outside(spec.z_upper, x, y) : level(signal, x, y, z + 1);

        float rate = 0.0F;
        const std::array<std::uint32_t, 3> dimensions{spec.shape.x, spec.shape.y, spec.shape.z};
        for (std::size_t axis = 0; axis < dimensions.size(); ++axis) {
          if (dimensions[axis] == 1) {
            continue;
          }
          if (closure.lower[axis]) {
            lower[axis] = current;
          }
          if (closure.upper[axis]) {
            upper[axis] = current;
          }
          const auto inverse_spacing = 1.0F / spacing[axis];
          rate += diffusion *
                  ((share.lower[axis] * (lower[axis] - current)) +
                   (share.upper[axis] * (upper[axis] - current))) *
                  inverse_spacing * inverse_spacing;
          auto lower_flux = faces.lower[axis] >= 0.0F ? faces.lower[axis] * lower[axis]
                                                      : faces.lower[axis] * current;
          auto upper_flux = faces.upper[axis] >= 0.0F ? faces.upper[axis] * current
                                                      : faces.upper[axis] * upper[axis];
          if (closure.lower[axis]) {
            lower_flux = 0.0F;
          }
          if (closure.upper[axis]) {
            upper_flux = 0.0F;
          }
          rate -= (upper_flux - lower_flux) * inverse_spacing;
          if (spec.advection_scheme != SignalAdvectionKind::van_leer || limited.levels.empty()) {
            continue;
          }
          // The limited correction to each face's flux. A face takes it only
          // when its upwind site, its downwind site and the site two upwind
          // are all fluid sites of the grid joined by open faces; otherwise
          // the face keeps the upwind flux. The same three sites decide a
          // face's correction from either side of it, so fluxes stay
          // conservative.
          const std::array<std::uint32_t, 3> coordinates{x, y, z};
          // The index of the level `offset` sites along the axis.
          const auto along = [&](int offset) {
            auto site = coordinates;
            site[axis] = static_cast<std::uint32_t>(static_cast<std::int64_t>(site[axis]) + offset);
            return (signal * sites) + flat_site(spec.shape, site[0], site[1], site[2]);
          };
          // Whether the site there is a fluid site of the grid.
          const auto fluid_along = [&](int offset) {
            const auto place = static_cast<std::int64_t>(coordinates[axis]) + offset;
            return place >= 0 && place < static_cast<std::int64_t>(dimensions[axis]) &&
                   (!spec.has_obstacles() || spec.obstacles[along(offset) - (signal * sites)] == 0);
          };
          // The increment at a face whose upwind site, downwind site, and
          // site two upwind lie at these offsets.
          const auto increment = [&](int upwind, int downwind, int beyond) {
            return van_leer_increment(limited.difference(along(upwind), along(beyond)),
                                      limited.difference(along(downwind), along(upwind)));
          };
          const auto lower_site = !closure.lower[axis] && coordinates[axis] > 0;
          const auto upper_site = !closure.upper[axis] && coordinates[axis] + 1 < dimensions[axis];
          float lower_correction = 0.0F;
          float upper_correction = 0.0F;
          if (lower_site) {
            if (faces.lower[axis] >= 0.0F) {
              if (fluid_along(-2)) {
                lower_correction = faces.lower[axis] * increment(-1, 0, -2);
              }
            } else if (upper_site) {
              lower_correction = faces.lower[axis] * increment(0, -1, 1);
            }
          }
          if (upper_site) {
            if (faces.upper[axis] >= 0.0F) {
              if (lower_site) {
                upper_correction = faces.upper[axis] * increment(0, 1, -1);
              }
            } else if (fluid_along(2)) {
              upper_correction = faces.upper[axis] * increment(1, 0, 2);
            }
          }
          rate -= (upper_correction - lower_correction) * inverse_spacing;
        }
        rates[(signal * sites) + fluid_site] = rate;
      });
  if (!finite_levels.load()) {
    throw std::invalid_argument("signal transport levels must be finite");
  }
}

// The rates of transport and of the grid's reaction together.
void grid_rates_into(const SignalGrid& grid, std::span<const float> levels, RatesOf of,
                     LimitedLevels limited, std::vector<float>& rates) {
  transport_rates_into(grid, levels, of, limited, rates);
  const auto& reaction = grid.spec().reaction;
  if (!reaction.has_value()) {
    return;
  }
  const auto sites = grid.spec().site_count();
  for_each_fluid(
      grid.spec(), grid.layout().fluid_sites,
      [&](std::size_t signal, std::size_t site, std::uint32_t, std::uint32_t, std::uint32_t) {
        const auto index = (signal * sites) + site;
        const auto source = of == RatesOf::levels ? reaction->source_rates[index] : 0.0F;
        rates[index] += source - (reaction->loss_rates[index] * levels[index]);
      });
}

}  // namespace

void signal_grid_rates(const SignalGrid& grid, std::span<const float> levels,
                       std::vector<float>& rates) {
  grid_rates_into(grid, levels, RatesOf::levels, {.levels = levels, .change = {}}, rates);
}

SignalSolveResult signal_grid_implicit_candidate(const SignalGrid& grid, float dt,
                                                 std::span<const float> source_rates) {
  if (!std::isfinite(dt) || dt < 0.0F) {
    throw std::invalid_argument("time step must be finite and non-negative");
  }
  const auto& spec = grid.spec();
  if (!source_rates.empty() && source_rates.size() != spec.level_count()) {
    throw std::invalid_argument("signal source rate count does not match the grid");
  }
  if (!all_finite(source_rates)) {
    throw std::invalid_argument("signal source rates must be finite");
  }
  const auto old = grid.levels();
  if (dt == 0.0F) {
    return {.levels = std::vector<float>(old.begin(), old.end()), .report = {}};
  }

  auto& cache = grid.transport_cache();
  const auto& layout = cache.layout;
  const std::span<const std::uint32_t> fluid = layout.fluid_sites;
  const auto sites = spec.site_count();
  auto& rates = cache.rates;
  auto& right_hand_side = cache.right_hand_side;
  auto& next = cache.next;
  auto& residual = cache.residual;
  for (auto* array : {&right_hand_side, &next, &residual}) {
    if (array->size() != old.size()) {
      array->assign(old.size(), 0.0F);
    }
  }
  // Calls body(level index, diagonal index) for every fluid level.
  const auto for_each_level = [&](const auto& body) {
    detail::parallel_for(
        spec.signal_count * fluid.size(), fluid_grain, [&](std::size_t begin, std::size_t end) {
          for (std::size_t index = begin; index < end; ++index) {
            body(((index / fluid.size()) * sites) + fluid[index % fluid.size()], index);
          }
        });
  };
  // The step solves for the change of the levels, so that rounding scales with
  // the change and not with the levels. The right-hand side is what upwind
  // transport, the reaction, and the cells do to the old levels over the step.
  grid_rates_into(grid, old, RatesOf::levels, {}, rates);
  for_each_level([&](std::size_t index, std::size_t) {
    const auto source = source_rates.empty() ? 0.0F : source_rates[index];
    right_hand_side[index] = dt * (rates[index] + source);
  });
  const std::span<const float> diagonal = layout.diagonal;
  const auto operator_scale = layout.implicit_operator_scale(dt);
  std::vector<float> current(old.size(), 0.0F);
  const auto relaxation =
      spec.advection_scheme == SignalAdvectionKind::van_leer ? shared::van_leer_relaxation : 1.0F;
  // Leaves the operator rates of the current iterate in `rates`, which the
  // next sweep reuses.
  const auto residual_rms = [&] {
    grid_rates_into(grid, current, RatesOf::change, {.levels = old, .change = current}, rates);
    for_each_level([&](std::size_t index, std::size_t) {
      residual[index] = right_hand_side[index] - current[index] + (dt * rates[index]);
    });
    return rms(grid, residual);
  };
  const detail::SignalJacobiOperations operations{
      .initial_residual_rms = residual_rms,
      .right_hand_side_rms = [&] { return rms(grid, right_hand_side); },
      .operator_scale = operator_scale,
      .begin_sweeps = [] {},
      .sweep_batch =
          [&](std::uint32_t, float) {
            for_each_level([&](std::size_t index, std::size_t entry) {
              const auto remainder = rates[index] - (diagonal[entry] * current[index]);
              const auto update =
                  (right_hand_side[index] + (dt * remainder)) / (1.0F - (dt * diagonal[entry]));
              next[index] = current[index] + (relaxation * (update - current[index]));
            });
            current.swap(next);
            return detail::SignalSweepBatch{.iterations = 1, .residual_rms = residual_rms()};
          },
  };
  const auto report = detail::solve_signal_jacobi(operations, spec.solver);
  for_each_level([&](std::size_t index, std::size_t) { current[index] += old[index]; });
  return {.levels = std::move(current), .report = report};
}

std::array<std::size_t, 6> signal_boundary_region_offsets(const SignalGridSpec& spec) {
  constexpr std::array<GridFace, 6> faces{GridFace::x_lower, GridFace::x_upper, GridFace::y_lower,
                                          GridFace::y_upper, GridFace::z_lower, GridFace::z_upper};
  std::array<std::size_t, 6> offsets{};
  std::size_t next = 0;
  for (std::size_t face = 0; face < faces.size(); ++face) {
    offsets[face] = next;
    next += 1 + spec.boundary(faces[face]).patches.size();
  }
  return offsets;
}

std::size_t signal_boundary_region_count(const SignalGridSpec& spec) {
  return signal_boundary_region_offsets(spec)[5] + 1 + spec.z_upper.patches.size();
}

std::vector<double> signal_boundary_amounts(const SignalGridSpec& spec,
                                            std::span<const float> after, float dt) {
  if (after.size() != spec.level_count()) {
    throw std::invalid_argument("signal boundary amounts need the grid's levels");
  }
  constexpr std::array<GridFace, 6> faces{GridFace::x_lower, GridFace::x_upper, GridFace::y_lower,
                                          GridFace::y_upper, GridFace::z_lower, GridFace::z_upper};
  const std::size_t signal_count = spec.signal_count;
  const auto offsets = signal_boundary_region_offsets(spec);
  std::vector<double> amounts(signal_boundary_region_count(spec) * signal_count, 0.0);
  const std::array<std::uint32_t, 3> dimensions{spec.shape.x, spec.shape.y, spec.shape.z};
  const std::array<double, 3> spacing{spec.spacing.x, spec.spacing.y, spec.spacing.z};
  const auto sites = spec.site_count();
  for (std::size_t face = 0; face < faces.size(); ++face) {
    const auto& boundary = spec.boundary(faces[face]);
    const auto axis = face / 2;
    const auto upper = face % 2 == 1;
    if (boundary.kind != GridBoundaryKind::fixed || dimensions[axis] == 1) {
      continue;
    }
    const auto first_axis = axis == 0 ? 1U : 0U;
    const auto second_axis = axis == 2 ? 1U : 2U;
    const auto area = spacing[first_axis] * spacing[second_axis];
    const auto extent = spec.face_extent(faces[face]);
    for (std::uint32_t first = 0; first < extent[0]; ++first) {
      for (std::uint32_t second = 0; second < extent[1]; ++second) {
        std::array<std::uint32_t, 3> at{};
        at[axis] = upper ? dimensions[axis] - 1 : 0;
        at[first_axis] = first;
        at[second_axis] = second;
        if (solid_at(spec, at[0], at[1], at[2])) {
          continue;
        }
        std::size_t region = offsets[face];
        for (std::size_t patch = boundary.patches.size(); patch-- > 0;) {
          const auto& held = boundary.patches[patch].region;
          if (first >= held.begin[0] && first < held.end[0] && second >= held.begin[1] &&
              second < held.end[1]) {
            region = offsets[face] + 1 + patch;
            break;
          }
        }
        const auto outside = boundary.values_at(first, second);
        const auto site = flat_site(spec.shape, at[0], at[1], at[2]);
        const double share = spec.diffusion_share.empty() ? 1.0 : spec.diffusion_share[site];
        for (std::size_t signal = 0; signal < signal_count; ++signal) {
          const auto velocities = face_velocities(spec, at[0], at[1], at[2]);
          // Positive along the axis: into the grid through a lower face and
          // out of it through an upper one.
          const double velocity = upper ? velocities.upper[axis] : velocities.lower[axis];
          const double reservoir = outside[signal];
          const auto index = (signal * sites) + site;
          const double level = after[index];
          const auto inward = upper ? -velocity : velocity;
          const auto carried = inward >= 0.0 ? inward * reservoir : inward * level;
          const auto diffused = share * static_cast<double>(spec.diffusion[signal]) *
                                (reservoir - level) / spacing[axis];
          amounts[(region * signal_count) + signal] +=
              static_cast<double>(dt) * area * (diffused + carried);
        }
      }
    }
  }
  return amounts;
}

SignalSolveReport advance_signal_grid_cpu(SignalGrid& grid, float dt,
                                          std::span<const float> source_rates) {
  auto result = signal_grid_implicit_candidate(grid, dt, source_rates);
  if (!result.report.converged) {
    throw std::runtime_error(
        signal_solve_failure("Implicit signal solve", grid.spec(), result.report.iterations));
  }
  grid.accept_step(std::move(result.levels));
  return result.report;
}

}  // namespace microsimulator
