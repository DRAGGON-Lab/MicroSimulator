#include "core/nutrient_step.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <map>
#include <numbers>
#include <stdexcept>

namespace microsimulator {

void NutrientGrowth::validate() const {
  if (!std::isfinite(half_saturation) || half_saturation <= 0 || !std::isfinite(yield_volume) ||
      yield_volume <= 0)
    throw std::invalid_argument("nutrient affinity and volume yield must be finite and positive");
}

namespace detail {
namespace {

SignalSolveReport advance_field(SignalGrid& field, ComputeBackend& backend, float dt,
                                std::string& method) {
  const auto& spec = field.spec();
  const std::array<std::size_t, 3> shape{spec.shape.x, spec.shape.y, spec.shape.z};
  const std::array<std::size_t, 3> stride{shape[1] * shape[2], shape[2], 1};
  const std::array<float, 3> spacing{spec.spacing.x, spec.spacing.y, spec.spacing.z};
  const std::array<GridFace, 3> lower{GridFace::x_lower, GridFace::y_lower, GridFace::z_lower};
  const std::array<GridFace, 3> upper{GridFace::x_upper, GridFace::y_upper, GridFace::z_upper};
  const auto n = spec.site_count();
  std::size_t width = 1, dimensions = 0, line_axis = 0;
  bool periodic = false;
  for (unsigned axis = 0; axis < 3; ++axis) {
    if (shape[axis] > 1) {
      ++dimensions;
      line_axis = axis;
      width = std::max(width, stride[axis]);
    }
    periodic |= spec.boundary(lower[axis]).kind == GridBoundaryKind::periodic ||
                spec.boundary(upper[axis]).kind == GridBoundaryKind::periodic;
  }
  const bool line = dimensions <= 1 && !spec.has_obstacles();
  // Banded fill costs O(n*w*w). Retain the native iterative transport solver
  // for large cross sections, periodic faces, flow and multi-channel grids.
  if (spec.signal_count != 1 || periodic || spec.velocity_field || norm(spec.advection[0]) != 0 ||
      (!line && (width > 64 || n > 4096 || n * width * width > 4000000))) {
    method = "jacobi";
    return backend.advance_signal_grid(field, dt);
  }
  method = line ? "tridiagonal" : "banded";
  std::array<float, 3> strength{};
  for (unsigned axis = 0; axis < 3; ++axis)
    strength[axis] = dt * spec.diffusion[0] / spacing[axis] / spacing[axis];
  std::vector<float> diagonal(n, 1.0F), rhs(field.levels().begin(), field.levels().end());
  std::vector<float> edges(line ? 0 : n * width);
  for (std::size_t i = 0; i < n; ++i) {
    if (spec.solid_site(i)) continue;
    if (spec.reaction) {
      diagonal[i] += dt * spec.reaction->loss_rates[i];
      rhs[i] += dt * spec.reaction->source_rates[i];
    }
    const std::array<std::uint32_t, 3> coord{static_cast<std::uint32_t>(i / stride[0]),
                                             static_cast<std::uint32_t>((i / stride[1]) % shape[1]),
                                             static_cast<std::uint32_t>(i % shape[2])};
    for (unsigned axis = 0; axis < 3; ++axis) {
      const auto boundary = [&](GridFace face) {
        const auto& bc = spec.boundary(face);
        if (bc.kind == GridBoundaryKind::fixed) {
          diagonal[i] += strength[axis];
          rhs[i] +=
              strength[axis] * bc.values_at(coord[axis == 0 ? 1 : 0], coord[axis == 2 ? 1 : 2])[0];
        }
      };
      if (coord[axis] == 0) boundary(lower[axis]);
      if (coord[axis] + 1 == shape[axis])
        boundary(upper[axis]);
      else if (!line && !spec.solid_site(i + stride[axis]))
        edges[i * width + stride[axis] - 1] = strength[axis];
    }
  }
  auto answer = backend.solve_nutrient_diffusion(diagonal, rhs, strength[line_axis], edges,
                                                 line ? 0U : static_cast<unsigned>(width));
  std::vector<double> residual(n);
  for (std::size_t i = 0; i < n; ++i)
    residual[i] = rhs[i] - static_cast<double>(diagonal[i]) * answer[i];
  for (std::size_t i = 0; i < n; ++i) {
    for (std::size_t j = 0; j < std::min(width, n - i - 1); ++j) {
      const auto other = i + j + 1;
      const double flux = (line ? strength[line_axis] : edges[i * width + j]) *
                          (static_cast<double>(answer[other]) - answer[i]);
      residual[i] += flux;
      residual[other] -= flux;
    }
  }
  double squares = 0, scale_squared = 0;
  for (std::size_t i = 0; i < n; ++i) {
    squares += residual[i] * residual[i];
    double scale = std::abs(rhs[i]) + std::abs(static_cast<double>(diagonal[i]) * answer[i]);
    for (std::size_t j = 0; j < std::min(width, n - i - 1); ++j) {
      const auto coupling = line ? strength[line_axis] : edges[i * width + j];
      scale += coupling * (std::abs(static_cast<double>(answer[i])) +
                           std::abs(static_cast<double>(answer[i + j + 1])));
    }
    for (std::size_t j = 0; j < std::min(width, i); ++j) {
      const auto coupling = line ? strength[line_axis] : edges[(i - j - 1) * width + j];
      scale += coupling * (std::abs(static_cast<double>(answer[i])) +
                           std::abs(static_cast<double>(answer[i - j - 1])));
    }
    scale_squared += scale * scale;
  }
  const double relative_floor =
      8.0 * static_cast<double>(width + 1) * std::numeric_limits<float>::epsilon();
  const double tolerance =
      spec.solver.absolute_tolerance * std::sqrt(static_cast<double>(n)) +
      std::max(relative_floor, static_cast<double>(spec.solver.relative_tolerance)) *
          std::sqrt(scale_squared);
  if (!std::isfinite(squares) || !std::isfinite(tolerance) || std::sqrt(squares) > tolerance)
    throw std::runtime_error("native direct nutrient solve exceeded its backward-error tolerance");
  field.replace_levels(std::move(answer));
  return {.converged = true,
          .iterations = 1,
          .residual_rms = static_cast<float>(std::sqrt(squares / static_cast<double>(n)))};
}

void build_footprints(NutrientReservation& plan, const SignalGridSpec& spec,
                      const WorldState& world, std::span<const float> previous) {
  const auto geo = world.geometry_state();
  const auto sites = spec.site_count();
  const auto index_limit = std::numeric_limits<std::uint32_t>::max();
  if (sites >= index_limit || geo.size() >= index_limit)
    throw std::overflow_error("nutrient footprint exceeds backend index space");
  plan.sites.offsets.assign(sites + 1, 0);
  const auto spacing = std::min({spec.spacing.x, spec.spacing.y, spec.spacing.z});
  for (std::size_t cell = 0; cell < geo.size(); ++cell) {
    const Vec3 center{geo.position_x[cell], geo.position_y[cell], geo.position_z[cell]};
    const Vec3 axis{geo.direction_x[cell], geo.direction_y[cell], geo.direction_z[cell]};
    const auto normal =
        normalized(cross(axis, std::abs(axis.z) < 0.8F ? Vec3{0, 0, 1} : Vec3{0, 1, 0}));
    const auto tangent = cross(axis, normal);
    const float radius = geo.radii[cell], length = previous[cell];
    std::map<std::uint32_t, double> weights;
    // Midpoint slices of the physical spherocylinder; four points on each disk
    // integrate its transverse second moments. Normalize over accessible fluid.
    const double needed = std::ceil((static_cast<double>(length) + 2.0 * radius) / (0.5 * spacing));
    if (needed >= index_limit)
      throw std::overflow_error("rod footprint is too long for the lattice");
    const auto slices = std::max(2U, static_cast<std::uint32_t>(needed));
    for (std::uint32_t i = 0; i < slices; ++i) {
      const auto x = ((static_cast<float>(i) + 0.5F) / static_cast<float>(slices) - 0.5F) *
                     (length + 2 * radius);
      const auto cap = std::max(0.0F, std::abs(x) - length / 2);
      const auto area = std::max(0.0F, radius * radius - cap * cap);
      const auto d = std::sqrt(area * 0.5F);
      for (const auto radial : {normal * d, normal * (-d), tangent * d, tangent * (-d)}) {
        const auto stencil =
            signal_grid_stencil(spec, center + axis * x + radial, GridSampleBound::clamped);
        for (std::uint32_t j = 0; j < stencil.count; ++j)
          if (stencil.weights[j] > 0) weights[stencil.sites[j]] += area * stencil.weights[j];
      }
    }
    double total = 0;
    for (const auto& entry : weights) total += entry.second;
    if (!(total > 0)) throw std::invalid_argument("cell footprint has no accessible fluid");
    if (weights.size() > index_limit - plan.cells.columns.size())
      throw std::overflow_error("too many footprint entries");
    for (const auto& [site, weight] : weights) {
      plan.cells.columns.push_back(site);
      plan.cells.weights.push_back(static_cast<float>(weight / total));
      ++plan.sites.offsets[site + 1];
    }
    plan.cells.offsets.push_back(static_cast<std::uint32_t>(plan.cells.columns.size()));
  }
  for (std::size_t site = 0; site < sites; ++site)
    plan.sites.offsets[site + 1] += plan.sites.offsets[site];
  auto next = plan.sites.offsets;
  plan.sites.weights.resize(plan.cells.weights.size());
  plan.sites.columns.resize(plan.cells.columns.size());
  for (std::size_t cell = 0; cell < geo.size(); ++cell)
    for (auto j = plan.cells.offsets[cell]; j < plan.cells.offsets[cell + 1]; ++j) {
      const auto out = next[plan.cells.columns[j]]++;
      plan.sites.weights[out] = plan.cells.weights[j];
      plan.sites.columns[out] = static_cast<std::uint32_t>(cell);
    }
}

}  // namespace

NutrientReservation reserve_nutrient(const WorldState& world, SignalGrid& field,
                                     ComputeBackend& backend, const NutrientGrowth& model,
                                     std::span<const float> previous, std::span<float> targets,
                                     float dt) {
  NutrientReservation plan;
  const auto& spec = field.spec();
  const auto count = spec.site_count();
  plan.offset = model.signal * count;
  build_footprints(plan, spec, world, previous);
  const auto radii = world.geometry_state().radii;
  const double voxel = static_cast<double>(spec.spacing.x) * spec.spacing.y * spec.spacing.z;
  for (std::size_t i = 0; i < previous.size(); ++i) {
    if (world.cell_attributes().growth_rates[i] < 0 || !std::isfinite(targets[i]))
      throw std::invalid_argument("nutrient growth requires finite nonnegative growth");
    const double gain = targets[i] - previous[i];
    plan.capacity.push_back(static_cast<float>(std::numbers::pi * radii[i] * radii[i] * gain /
                                               (model.yield_volume * voxel)));
  }
  auto site_capacity = backend.footprint_sum(plan.sites, plan.capacity);
  const auto old = field.levels();
  const auto background = spec.reaction;
  SignalGridAffineReaction reaction;
  if (background)
    reaction = *background;
  else {
    reaction.source_rates.assign(old.size(), 0);
    reaction.loss_rates.assign(old.size(), 0);
  }
  std::vector<float> denominator(count);
  for (std::size_t i = 0; i < count; ++i) {
    const auto j = plan.offset + i;
    denominator[i] = model.half_saturation + old[j];
    reaction.loss_rates[j] += site_capacity[i] / denominator[i] / dt;
  }
  field.set_reaction(std::move(reaction));
  plan.report = advance_field(field, backend, dt, plan.transport_solver);
  field.set_reaction(background);
  plan.activity.resize(count);
  plan.reserved.resize(count);
  for (std::size_t i = 0; i < count; ++i) {
    const auto fraction = field.levels()[plan.offset + i] / denominator[i];
    plan.activity[i] = std::min(1.0F, fraction);
    plan.reserved[i] = site_capacity[i] * fraction;
  }
  const auto activity = backend.footprint_sum(plan.cells, plan.activity);
  for (std::size_t i = 0; i < previous.size(); ++i) {
    const auto gain = (targets[i] - previous[i]) * std::min(1.0F, activity[i]);
    plan.allowed_gain.push_back(gain);
    const double available = static_cast<double>(previous[i]) + gain;
    targets[i] = static_cast<float>(available);
    if (targets[i] > available) targets[i] = std::nextafter(targets[i], previous[i]);
  }
  return plan;
}

NutrientReport settle_nutrient(const NutrientReservation& plan, SignalGrid& field,
                               ComputeBackend& backend, std::span<const float> previous,
                               std::span<float> lengths, float dt) {
  auto used = plan.capacity;
  for (std::size_t i = 0; i < used.size(); ++i) {
    const double available = static_cast<double>(previous[i]) + plan.allowed_gain[i];
    if (lengths[i] > available) {
      // Summing multiple contact substeps can round the endpoint upward.
      lengths[i] = static_cast<float>(available);
      if (lengths[i] > available) lengths[i] = std::nextafter(lengths[i], previous[i]);
    }
    if (lengths[i] < previous[i] || !std::isfinite(lengths[i]))
      throw std::runtime_error("invalid nutrient-limited elongation");
    used[i] *= plan.allowed_gain[i] > 0 ? (lengths[i] - previous[i]) / plan.allowed_gain[i] : 0;
  }
  const auto used_at_site = backend.footprint_sum(plan.sites, used);
  std::vector<float> levels(field.levels().begin(), field.levels().end());
  NutrientReport report;
  report.transport_solver = plan.transport_solver;
  report.transport_nutrient_levels.assign(
      levels.begin() + static_cast<std::ptrdiff_t>(plan.offset),
      levels.begin() + static_cast<std::ptrdiff_t>(plan.offset + used_at_site.size()));
  const auto spacing = field.spec().spacing;
  const double voxel = static_cast<double>(spacing.x) * spacing.y * spacing.z;
  std::vector<float> refund_levels(levels.size());
  for (std::size_t i = 0; i < used_at_site.size(); ++i) {
    const auto consumed = plan.activity[i] * used_at_site[i];
    const auto refund = std::max(0.0F, plan.reserved[i] - consumed);
    refund_levels[plan.offset + i] = refund;
    report.reserved_amount += plan.reserved[i] * voxel;
    report.consumed_amount += consumed * voxel;
    report.refunded_amount += refund * voxel;
  }
  if (report.refunded_amount > 0) {
    // For the linear backward-Euler transport operator M, the accepted field is
    // c_reserved + M^{-1} (reserved-used). Treat the refund as a right-hand
    // side, with homogeneous reservoirs and the original background losses.
    auto correction_spec = field.spec();
    for (auto* boundary :
         {&correction_spec.x_lower, &correction_spec.x_upper, &correction_spec.y_lower,
          &correction_spec.y_upper, &correction_spec.z_lower, &correction_spec.z_upper}) {
      std::ranges::fill(boundary->values, 0.0F);
      for (auto& patch : boundary->patches) std::ranges::fill(patch.values, 0.0F);
    }
    if (correction_spec.reaction) std::ranges::fill(correction_spec.reaction->source_rates, 0.0F);
    SignalGrid correction(std::move(correction_spec), std::move(refund_levels));
    report.correction_solve = advance_field(correction, backend, dt, report.transport_solver);
    for (std::size_t i = 0; i < used_at_site.size(); ++i)
      levels[plan.offset + i] += correction.levels()[plan.offset + i];
  }
  field.replace_levels(std::move(levels));
  return report;
}

}  // namespace detail
}  // namespace microsimulator
