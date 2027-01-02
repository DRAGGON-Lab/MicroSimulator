#pragma once

#include <map>

#include "microsimulator/model.hpp"

namespace microsimulator::detail {

class MatrixState;

struct BondRule {
  CellAdhesion rule;
  std::size_t species{};
  std::vector<bool> expressed;
  std::optional<std::size_t> matrix{};
  bool inclusive{};

  [[nodiscard]] std::uint64_t stream() const {
    // Existing protein streams keep their species index.
    return matrix ? (std::uint64_t{1} << 63) | *matrix : species;
  }
};
using BondRules = std::map<std::string, BondRule>;

[[nodiscard]] BondRules adhesion_proteins(const ModelDefinition& definition,
                                          const SymbolTable& symbols, Backend backend);

// Lengths before daughter jitter. The new caps remove part of the centerline.
struct BondDivision {
  CellId first, second;
  float parent_length, first_length, second_length;
};
using BondDivisions = std::map<CellId, BondDivision>;
void divide_bonds(std::vector<CellBond>& groups, const BondDivisions& divisions);

// The CPU narrow phase supplies the nearest centerline points when the
// contact witnesses themselves lie outside the binding range.
[[nodiscard]] std::pair<Vec3, Vec3> closest_centers(CellGeometryView cells, Slot a, Slot b);

// A trial uses pre-motion levels and the accepted geometry. Nothing in
// this workspace survives a rejected step.
class BondStep {
 public:
  BondStep(const BondRules& rules, const WorldState& world, const ConstraintSet& walls,
           std::vector<CellBond>& groups, ContactDynamicsParameters& dynamics,
           const MatrixState& matrix);
  float reach{};
  void finish(const WorldState& world, const ContactGraph& contacts,
              std::span<const float> tensions, float dt, std::uint64_t seed, std::uint64_t step);

 private:
  const BondRules& rules_;
  const ConstraintSet& walls_;
  std::vector<CellBond>& groups_;
  std::map<std::string, std::vector<double>> activity_;
  std::map<std::string, std::vector<float>> extensions_;
};

[[nodiscard]] JsonValue bonds_json(std::span<const CellBond> groups);
[[nodiscard]] std::vector<CellBond> restore_bonds(const JsonValue* value, const WorldState& world,
                                                  const BondRules& rules,
                                                  const MatrixState& matrix);

}  // namespace microsimulator::detail
