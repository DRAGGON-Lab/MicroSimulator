#include "cpu/cpu_deposition.hpp"

#include <cstddef>
#include <cstdint>
#include <span>
#include <utility>
#include <vector>

#include "core/deposition_plan.hpp"
#include "core/parallel.hpp"
#include "cpu/cpu_cell_weights.hpp"

namespace microsimulator {
namespace {

// Cells and sites handed to one thread at a time. A cell reads a box of sites,
// so cells go in smaller pieces.
constexpr std::size_t cell_grain = 32;
constexpr std::size_t site_grain = 4096;

}  // namespace

BiomassDeposit deposit_biomass_cpu(const SignalGridSpec& spec, const DepositCells& cells,
                                   const BiomassDepositParameters& parameters) {
  const auto plan = detail::plan_deposit(spec, cells, parameters);
  const auto cell_count = static_cast<std::size_t>(plan.cell_count());
  const auto site_count = static_cast<std::size_t>(plan.site_count());
  const detail::CellWeights weights(plan.cells, plan.solid);

  // Each cell reads the sampled fields under the weights it deposits with.
  const auto sample_count = static_cast<std::size_t>(plan.sample_count);
  std::vector<float> sampled(sample_count * cell_count, 0.0F);
  detail::parallel_for(cell_count, cell_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t cell = begin; cell < end; ++cell) {
      for (std::size_t sample = 0; sample < sample_count; ++sample) {
        sampled[sample * cell_count + cell] =
            weights.read(cell, std::span(plan.samples).subspan(sample * site_count, site_count));
      }
    }
  });

  // Cells add into the sites they reach one at a time in ascending order, so
  // each site sums its cells in that order whatever the thread count.
  std::vector<float> mass(site_count, 0.0F);
  std::vector<float> amounts(static_cast<std::size_t>(plan.channel_count) * site_count, 0.0F);
  for (std::size_t cell = 0; cell < cell_count; ++cell) {
    weights.for_each_site(cell, [&](std::uint32_t site, float weight) {
      const float deposited = plan.biomass[cell] * weight;
      mass[site] += deposited;
      for (std::uint32_t channel = 0; channel < plan.channel_count; ++channel) {
        amounts[channel * site_count + site] +=
            plan.channels[channel * cell_count + cell] * deposited;
      }
    });
  }
  const float volume = plan.cells.grid.spacing.w;
  detail::parallel_for(site_count, site_grain, [&](std::size_t begin, std::size_t end) {
    for (std::size_t site = begin; site < end; ++site) {
      mass[site] /= volume;
      for (std::uint32_t channel = 0; channel < plan.channel_count; ++channel) {
        amounts[channel * site_count + site] /= volume;
      }
    }
  });
  BiomassDeposit result;
  result.channel_count = plan.channel_count;
  result.density = std::move(mass);
  result.channels = std::move(amounts);
  result.sampled = std::move(sampled);
  return result;
}

}  // namespace microsimulator
