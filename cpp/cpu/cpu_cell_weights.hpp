#pragma once

#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

#include "core/cell_weights.hpp"
#include "core/device_types.hpp"

namespace microsimulator::detail {

// The flat index of the box site at `local`, which counts x-major and
// z-minor through the box as the grid counts its sites.
[[nodiscard]] inline std::uint32_t box_site(const device::CellWeightGrid& grid,
                                            const device::CellBox& box, std::uint32_t local) {
  const auto iz = local % box.extent.z;
  const auto iy = (local / box.extent.z) % box.extent.y;
  const auto ix = local / (box.extent.y * box.extent.z);
  return ((box.lower.x + ix) * grid.shape.y + box.lower.y + iy) * grid.shape.z + box.lower.z + iz;
}

// The share of each site in what each cell reads and writes. A cell's weights
// sum to its share of touch with the fluid, or are absent for a cell outside the
// grid.
class CellWeights {
 public:
  // Weighs every cell of a plan, where `solid` holds one flag per site of a
  // grid with obstacles. Where the grid has obstacles, only the face-connected
  // fluid region holding a cell's strongest weight carries weight: corner
  // contact is not fluid, and a cell does not reach through a wall.
  CellWeights(const CellWeightPlan& plan, std::span<const std::uint8_t> solid);

  // Calls body(site, weight) for every site that `cell` reaches, in
  // ascending order.
  template <typename Body>
  void for_each_site(std::size_t cell, const Body& body) const {
    const auto& box = boxes_[cell];
    const float* block = weights_.data() + cell * grid_.box.w;
    for (std::uint32_t local = 0; local < box.extent.w; ++local) {
      if (block[local] > 0.0F) {
        body(box_site(grid_, box, local), block[local]);
      }
    }
  }

  // What `cell` reads of a field over the sites: its sum under the weights.
  [[nodiscard]] float read(std::size_t cell, std::span<const float> field) const {
    float sum = 0.0F;
    for_each_site(cell, [&](std::uint32_t site, float weight) { sum += weight * field[site]; });
    return sum;
  }

  // What `cell` reads of every signal, whose levels follow each other.
  void read_signals(std::size_t cell, std::span<const float> levels,
                    std::span<float> signals) const {
    const std::size_t sites = grid_.shape.w;
    for (std::size_t signal = 0; signal < signals.size(); ++signal) {
      signals[signal] = read(cell, levels.subspan(signal * sites, sites));
    }
  }

 private:
  device::CellWeightGrid grid_;
  std::vector<device::CellBox> boxes_;
  std::vector<float> weights_;
};

}  // namespace microsimulator::detail
