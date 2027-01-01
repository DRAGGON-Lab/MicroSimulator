#include <algorithm>
#include <cmath>
#include <cstddef>
#include <map>
#include <optional>
#include <ranges>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "core/parallel.hpp"
#include "core/rate_interpreter.hpp"
#include "cpu/cpu_deposition.hpp"
#include "microsimulator/rate_plan.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator {
namespace {

// Cells handed to one thread at a time.
constexpr std::size_t cell_grain = 256;

}  // namespace

void validate_rate_step(const WorldState& state, const SignalGrid* grid,
                        std::span<const FluidContact> contacts, const RatePlan& plan,
                        std::span<const float> previous_lengths, std::span<const float> increments,
                        float dt) {
  if (!std::isfinite(dt) || dt < 0.0F) {
    throw std::invalid_argument("rate step must be finite and non-negative");
  }
  state.validate();
  plan.validate();
  if (plan.species_count() != state.species_count()) {
    throw std::invalid_argument("rate plan and world state species counts disagree");
  }
  if (plan.property_count() > state.property_count()) {
    throw std::invalid_argument("rate plan reads properties the world state does not hold");
  }
  if (plan.signal_count() != 0 &&
      (grid == nullptr || plan.signal_count() != grid->spec().signal_count)) {
    throw std::invalid_argument("rate plan and signal grid counts disagree");
  }
  if (previous_lengths.size() != state.size()) {
    throw std::invalid_argument("previous cell lengths and world state cell counts disagree");
  }
  if (increments.size() != state.size()) {
    throw std::invalid_argument("one material increment is required per cell");
  }
  if (!std::ranges::all_of(previous_lengths,
                           [](float value) { return std::isfinite(value) && value >= 0.0F; })) {
    throw std::invalid_argument("previous cell lengths must be finite and non-negative");
  }
  if (plan.signal_count() != 0 && contacts.size() != state.size()) {
    throw std::invalid_argument("one touch with the fluid is required per cell");
  }
}

std::optional<SignalSolveReport> advance_rates_cpu(WorldState& state, SignalGrid* grid,
                                                   std::span<const FluidContact> contacts,
                                                   const RatePlan& plan,
                                                   std::span<const float> previous_lengths,
                                                   std::span<const float> increments, float dt,
                                                   detail::MatrixState* matrix) {
  validate_rate_step(state, grid, contacts, plan, previous_lengths, increments, dt);

  const auto geometry = state.geometry_state();
  const auto attributes = state.cell_attributes();
  auto species_state = state.species_state();
  const auto properties = std::as_const(state).property_state();
  // The cells meet the grid only through the plan's signals.
  const SignalGridSpec* grid_spec = plan.signal_count() != 0 ? &grid->spec() : nullptr;
  const auto site_count = grid_spec != nullptr ? grid_spec->site_count() : 0;

  const auto species_count = state.species_count();
  const auto signal_count = plan.signal_count();
  const auto instructions = plan.instructions();
  std::vector<SignalGridStencil> stencils(state.size());
  std::vector<float> next_species(species_state.levels.begin(), species_state.levels.end());
  // What each cell exchanges with the grid, as a concentration rate of every
  // signal.
  std::vector<float> exchange(state.size() * signal_count);
  detail::parallel_for(state.size(), cell_grain, [&](std::size_t begin, std::size_t end) {
    std::vector<float> sampled(signal_count);
    std::vector<float> workspace(instructions.size());
    for (std::size_t cell = begin; cell < end; ++cell) {
      if (grid_spec != nullptr) {
        stencils[cell] = detail::sample_cell_signals(*grid, contacts[cell], sampled);
      }

      const auto balance =
          material_balance(previous_lengths[cell], increments[cell], geometry.radii[cell]);
      const auto cell_species =
          std::span(next_species).subspan(cell * species_count, species_count);
      for (auto& level : cell_species) {
        level *= balance.dilution;
      }

      const detail::RateInputs inputs{
          .species = cell_species,
          .signals = sampled,
          .properties = properties.values.subspan(cell * properties.property_count,
                                                  properties.property_count),
          .geometry = geometry,
          .attributes = attributes,
          .cell = cell,
          .volume = balance.volume,
          .volume_change_rate = dt == 0.0F ? 0.0F : balance.added / dt,
      };
      for (std::size_t index = 0; index < instructions.size(); ++index) {
        workspace[index] =
            detail::evaluate_rate_instruction(instructions[index], workspace, inputs);
        if (!std::isfinite(workspace[index])) {
          throw std::domain_error("rate instruction " + std::to_string(index) +
                                  " produced a non-finite value");
        }
      }
      for (std::size_t species = 0; species < species_count; ++species) {
        cell_species[species] += dt * workspace[plan.species_outputs()[species]];
        if (!std::isfinite(cell_species[species])) {
          throw std::domain_error("species update produced a non-finite level");
        }
      }
      for (std::size_t signal = 0; signal < signal_count; ++signal) {
        exchange[(cell * signal_count) + signal] = workspace[plan.signal_outputs()[signal]];
      }
    }
  });

  if (grid == nullptr) {
    std::ranges::copy(next_species, species_state.levels.begin());
    return std::nullopt;
  }
  if (matrix) {
    const auto footprints = matrix_stencils(grid->spec(), contacts, geometry.radii);
    std::map<CellId, detail::FragmentSurface> surfaces;
    for (const auto& [index, pool] : matrix->pools) {
      if (pool.fragments.empty() || !pool.rule.aggregation->adsorption) continue;
      std::vector<FluidContact> centers;
      std::vector<float> radii;
      for (const auto& [id, p] : pool.fragments) {
        centers.push_back({p.center, 1.f});
        radii.push_back(static_cast<float>(p.radius(pool.rule.density)));
      }
      auto patches = matrix_stencils(grid->spec(), centers, radii);
      std::size_t i = 0;
      for (const auto& [id, p] : pool.fragments)
        surfaces.emplace(id, detail::FragmentSurface{p.amount, std::move(patches[i++])});
    }
    matrix->exchange(state, *grid, contacts, footprints, surfaces, exchange, dt);
  }
  // Cells share grid sites, so the sources are summed one cell at a time.
  std::vector<float> signal_sources(grid_spec != nullptr ? grid_spec->level_count() : 0, 0.0F);
  for (std::size_t cell = 0; signal_count != 0 && cell < state.size(); ++cell) {
    const auto& stencil = stencils[cell];
    for (std::size_t signal = 0; signal < signal_count; ++signal) {
      const auto concentration_rate = contacts[cell].share *
                                      exchange[(cell * signal_count) + signal] /
                                      grid_spec->voxel_volume();
      for (std::size_t entry = 0; entry < stencil.count; ++entry) {
        signal_sources[(signal * site_count) + stencil.sites[entry]] +=
            stencil.weights[entry] * concentration_rate;
      }
    }
  }
  // The grid refuses levels it cannot hold, so it takes its own before the
  // species take theirs: a refused step changes neither.
  const auto signal_report = advance_signal_grid_cpu(*grid, dt, signal_sources);
  std::ranges::copy(next_species, species_state.levels.begin());
  return signal_report;
}

}  // namespace microsimulator
