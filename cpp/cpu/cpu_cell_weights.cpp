#include "cpu/cpu_cell_weights.hpp"

#include <algorithm>
#include <array>
#include <cmath>

#include "core/parallel.hpp"

namespace microsimulator::detail {
namespace {

using device::CellBox;
using device::CellWeightGrid;

// Cells handed to one thread at a time. A cell's weights cost a box of sites.
constexpr std::size_t cell_grain = 32;

// Integral of the unit tent, 1 - |u| on [-1, 1], from -1 up to `edge`.
float tent_cdf(float edge) {
  if (edge <= -1.0F) {
    return 0.0F;
  }
  if (edge < 0.0F) {
    return 0.5F * (edge + 1.0F) * (edge + 1.0F);
  }
  if (edge < 1.0F) {
    return 1.0F - 0.5F * (1.0F - edge) * (1.0F - edge);
  }
  return 1.0F;
}

// The integral over site `index` of a tent of `radius` about `center`, along
// an axis whose sites are centered at origin + index * spacing.
float axis_weight(std::uint32_t index, float origin, float spacing, float center, float radius) {
  const auto position = static_cast<float>(index);
  const float lower = (origin + (position - 0.5F) * spacing - center) / radius;
  const float upper = (origin + (position + 0.5F) * spacing - center) / radius;
  return tent_cdf(upper) - tent_cdf(lower);
}

// The radius of a cell's tent along each axis.
std::array<float, 3> tent_radii(const CellWeightGrid& grid, const device::float4& center) {
  return {std::max(center.w, grid.least_radius.x), std::max(center.w, grid.least_radius.y),
          std::max(center.w, grid.least_radius.z)};
}

// The box of sites that the tent of a cell centered at `center` reaches; a
// cell outside the sites' extent has an empty box.
CellBox cell_box(const CellWeightGrid& grid, const device::float4& center) {
  const std::array centers{center.x, center.y, center.z};
  const std::array origins{grid.origin.x, grid.origin.y, grid.origin.z};
  const std::array spacings{grid.spacing.x, grid.spacing.y, grid.spacing.z};
  const std::array counts{grid.shape.x, grid.shape.y, grid.shape.z};
  const std::array largest{grid.box.x, grid.box.y, grid.box.z};
  const auto radii = tent_radii(grid, center);
  std::array<std::uint32_t, 3> lower{};
  std::array<std::uint32_t, 3> extent{};
  bool inside = true;
  for (std::size_t axis = 0; axis < 3; ++axis) {
    const float first = origins[axis] - spacings[axis] * 0.5F;
    const float end = origins[axis] + (static_cast<float>(counts[axis]) - 0.5F) * spacings[axis];
    inside = inside && centers[axis] >= first && centers[axis] < end;
  }
  if (inside) {
    for (std::size_t axis = 0; axis < 3; ++axis) {
      const auto count = static_cast<int>(counts[axis]);
      const int low =
          std::max(0, static_cast<int>(std::floor(
                          (centers[axis] - radii[axis] - origins[axis]) / spacings[axis] + 0.5F)));
      const int high = std::clamp(
          static_cast<int>(
              std::ceil((centers[axis] + radii[axis] - origins[axis]) / spacings[axis] + 0.5F)),
          low, std::max(low, count));
      lower[axis] = static_cast<std::uint32_t>(low);
      extent[axis] = std::min(static_cast<std::uint32_t>(high - low), largest[axis]);
    }
  }
  CellBox box{};
  box.lower = {lower[0], lower[1], lower[2], inside ? 1U : 0U};
  box.extent = {extent[0], extent[1], extent[2], extent[0] * extent[1] * extent[2]};
  return box;
}

// Fills `block` with the weights of a cell over its box, summing to `share`.
// Where the grid has obstacles, only the face-connected fluid region holding
// the strongest weight carries weight: corner contact is not fluid, and
// a cell does not reach through a wall. All weights are zero where the box
// holds no fluid.
void cell_weights(const CellWeightGrid& grid, const device::float4& center, float share,
                  const CellBox& box, std::span<const std::uint8_t> solid, std::span<float> block) {
  const auto ex = box.extent.x;
  const auto ey = box.extent.y;
  const auto ez = box.extent.z;
  const auto radii = tent_radii(grid, center);
  float strongest = 0.0F;
  std::uint32_t seed = 0;
  for (std::uint32_t ix = 0; ix < ex; ++ix) {
    const float wx =
        axis_weight(box.lower.x + ix, grid.origin.x, grid.spacing.x, center.x, radii[0]);
    for (std::uint32_t iy = 0; iy < ey; ++iy) {
      const float wxy =
          wx * axis_weight(box.lower.y + iy, grid.origin.y, grid.spacing.y, center.y, radii[1]);
      for (std::uint32_t iz = 0; iz < ez; ++iz) {
        const auto local = (ix * ey + iy) * ez + iz;
        float weight =
            wxy * axis_weight(box.lower.z + iz, grid.origin.z, grid.spacing.z, center.z, radii[2]);
        if (grid.has_obstacles != 0 && solid[box_site(grid, box, local)] != 0) {
          weight = 0.0F;
        }
        block[local] = weight;
        if (weight > strongest) {
          strongest = weight;
          seed = local;
        }
      }
    }
  }
  if (!(strongest > 0.0F)) {
    return;
  }
  const auto size = box.extent.w;
  if (grid.has_obstacles != 0) {
    // A fill from the seed through face neighbors that carry weight; the
    // sites it does not reach lose their weight.
    std::vector<std::uint8_t> reached(size, 0);
    std::vector<std::uint32_t> frontier{seed};
    reached[seed] = 1;
    const auto plane = ey * ez;
    while (!frontier.empty()) {
      const auto local = frontier.back();
      frontier.pop_back();
      const auto ix = local / plane;
      const auto iy = (local / ez) % ey;
      const auto iz = local % ez;
      const auto visit = [&](bool exists, std::uint32_t neighbor) {
        if (exists && reached[neighbor] == 0 && block[neighbor] > 0.0F) {
          reached[neighbor] = 1;
          frontier.push_back(neighbor);
        }
      };
      visit(ix > 0, local - plane);
      visit(ix + 1 < ex, local + plane);
      visit(iy > 0, local - ez);
      visit(iy + 1 < ey, local + ez);
      visit(iz > 0, local - 1);
      visit(iz + 1 < ez, local + 1);
    }
    for (std::uint32_t local = 0; local < size; ++local) {
      if (reached[local] == 0) {
        block[local] = 0.0F;
      }
    }
  }
  float total = 0.0F;
  for (std::uint32_t local = 0; local < size; ++local) {
    total += block[local];
  }
  for (std::uint32_t local = 0; local < size; ++local) {
    block[local] *= share / total;
  }
}

}  // namespace

CellWeights::CellWeights(const CellWeightPlan& plan, std::span<const std::uint8_t> solid)
    : grid_(plan.grid), boxes_(plan.grid.cell_count), weights_(plan.weight_count()) {
  // Each cell's box and weights are its own, so cells are weighed in parallel.
  parallel_for(boxes_.size(), cell_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t cell = begin; cell < end; ++cell) {
      const auto& center = plan.centers[cell];
      const auto box = cell_box(grid_, center);
      boxes_[cell] = box;
      if (box.lower.w == 0) {
        continue;
      }
      const std::span block(weights_.data() + cell * grid_.box.w, box.extent.w);
      cell_weights(grid_, center, plan.shares[cell], box, solid, block);
    }
  });
}

}  // namespace microsimulator::detail
