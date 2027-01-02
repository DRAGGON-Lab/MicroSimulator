#pragma once

#include <exception>
#include <optional>
#include <tuple>
#include <type_traits>
#include <utility>

#include "core/revision.hpp"
#include "core/simulation.hpp"

namespace microsimulator::detail {

// Each owner lists the fields it may change before the next accepted step.
// Restore by move on exception, without allocating or running a second solve.
template <typename... T>
class StepRollback {
 public:
  explicit StepRollback(bool needed, T&... fields) : fields_(fields...) {
    static_assert((std::is_nothrow_move_assignable_v<T> && ...));
    if (needed) before_.emplace(fields...);
  }

  StepRollback(const StepRollback&) = delete;
  StepRollback& operator=(const StepRollback&) = delete;
  ~StepRollback() {
    if (before_ && std::uncaught_exceptions() > exceptions_) fields_ = std::move(*before_);
  }

 private:
  int exceptions_{std::uncaught_exceptions()};
  std::tuple<T&...> fields_;
  std::optional<std::tuple<T...>> before_;
};

// Bare simulations and models share one rollback boundary. Models open it
// before applying rules and keep it through post-step assignments and flow.
class SimulationStep {
 public:
  explicit SimulationStep(Simulation& simulation, bool change_grid = false)
      : sim_(simulation),
        world_(simulation.state_),
        time_(simulation.time_),
        report_(simulation.last_signal_solve_report_),
        next_id_(world_.next_id_) {
    if (auto& grid = sim_.signal_grid_) {
      levels_ = grid->levels_;
      if (change_grid) {
        spec_ = grid->spec_;
        revision_ = grid->revision_;
      }
    }
  }

  SimulationStep(const SimulationStep&) = delete;
  SimulationStep& operator=(const SimulationStep&) = delete;
  ~SimulationStep() {
    if (std::uncaught_exceptions() <= exceptions_) return;
    sim_.time_ = time_;
    sim_.last_signal_solve_report_ = std::move(report_);
    // The guards of the fields put the cells back without the setters.
    world_.geometry_revision_ = next_revision();
    if (auto& grid = sim_.signal_grid_) {
      grid->levels_ = std::move(levels_);
      if (spec_) {
        grid->spec_ = std::move(*spec_);
        grid->revision_ = revision_;
        grid->cache_.held.reset();
      }
    }
    // Undo the maps entry by entry rather than from copies, which would cost
    // every step that divides a cell the whole population and its history.
    while (world_.next_id_ > next_id_) {
      const auto id = --world_.next_id_;
      world_.lineage_.erase(id);
      world_.id_to_slot_.erase(id);
    }
    if (members_) {
      for (std::size_t slot = 0; slot < world_.ids_.size(); ++slot) {
        world_.id_to_slot_[world_.ids_[slot]] = static_cast<Slot>(slot);
      }
    }
  }

  [[nodiscard]] auto protect_material() {
    return StepRollback(true, world_.length_, world_.compression_, world_.species_, world_.links_,
                        world_.joints_);
  }

  [[nodiscard]] auto protect_pose(bool needed) {
    return StepRollback(needed, world_.position_x_, world_.position_y_, world_.position_z_,
                        world_.direction_x_, world_.direction_y_, world_.direction_z_);
  }

  [[nodiscard]] auto protect_growth(bool needed) {
    return StepRollback(needed, world_.growth_rate_);
  }

  [[nodiscard]] auto protect_types(bool needed) {
    return StepRollback(needed, world_.cell_type_);
  }

  [[nodiscard]] auto protect_properties(bool needed) {
    return StepRollback(needed, world_.properties_);
  }

  [[nodiscard]] auto protect_membership(bool needed) {
    members_ = needed;
    return StepRollback(needed, world_.ids_, world_.radius_, world_.fixed_, world_.properties_);
  }

  ContactDynamicsResult advance(float dt, const ContactDynamicsParameters* dynamics = nullptr,
                                MatrixState* matrix = nullptr, WorldState* bodies = nullptr) {
    return sim_.advance(dt, dynamics, matrix, bodies);
  }

 private:
  int exceptions_{std::uncaught_exceptions()};
  Simulation& sim_;
  WorldState& world_;
  double time_;
  std::optional<SignalSolveReport> report_;
  CellId next_id_;
  bool members_{false};
  std::vector<float> levels_;
  std::optional<SignalGridSpec> spec_;
  std::uint64_t revision_{};
};

}  // namespace microsimulator::detail
