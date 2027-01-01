#pragma once

#include <map>

#include "core/cell_bonds.hpp"

namespace microsimulator::detail {

// Face keys use six consecutive entries per fluid voxel in GridFace order.
struct MatrixFace {
  std::size_t key;
  double area;
};

struct MatrixWeight {
  std::uint32_t site;
  double weight;
};
using MatrixStencil = std::vector<MatrixWeight>;

struct MatrixFragment {
  Vec3 center;
  double amount;
  [[nodiscard]] double radius(double density) const;
};

struct MatrixAxis {
  Vec3 first, second;
};

struct MatrixPool {
  std::string name;
  Coating rule;
  std::map<CellId, double> bound;
  std::vector<double> wall;
  std::vector<MatrixFragment> fragments;
  [[nodiscard]] double amount(CellId id) const;
  [[nodiscard]] double activity(const WorldState& world, Slot slot) const;
  [[nodiscard]] double thickness(const WorldState& world, Slot slot) const;
  [[nodiscard]] float extension(const WorldState& world, Slot slot) const {
    return rule.coating_reach ? static_cast<float>(thickness(world, slot)) : 0.f;
  }
};

class MatrixState {
 public:
  void configure(const ModelDefinition& definition, Backend backend, BondRules& rules);
  void locate_faces(const SignalGridSpec& grid, std::span<const FlowPort> ports);
  void divide(CellId parent, CellId first, CellId second, double share);
  void remove(CellId id);
  [[nodiscard]] std::vector<MatrixAxis> start_axes(const WorldState& world) const;
  void transfer(const WorldState& world, const SignalGridSpec& grid, const ConstraintSet& walls,
                std::span<const MatrixAxis> start, double dt, std::uint64_t seed,
                std::uint64_t step);
  void exchange(const WorldState& world, SignalGrid& grid, std::span<const FluidContact> contacts,
                std::span<const MatrixStencil> stencils, std::span<float> rates, float dt);
  [[nodiscard]] double wall_activity(std::size_t signal, const WorldState& world,
                                     const ExternalContact& contact,
                                     const SignalGridSpec& grid) const;
  [[nodiscard]] JsonValue snapshot(const WorldState& world) const;
  void restore(const JsonValue* held, const WorldState& world);
  [[nodiscard]] JsonValue report(const WorldState& world, const SignalGrid& grid,
                                 const Signal& signal) const;

  std::map<std::size_t, MatrixPool> pools;
  std::vector<MatrixFace> faces;
  std::optional<std::size_t> viscous;
  // Fractional rise above solvent viscosity for both flow and cell drag.
  [[nodiscard]] float viscosity_increase(float concentration);

 private:
  float viscosity_coefficient_{};
  std::uint32_t viscosity_output_{};
  std::vector<RateInstruction> viscosity_program_;
  std::vector<float> viscosity_workspace_;
};

}  // namespace microsimulator::detail
