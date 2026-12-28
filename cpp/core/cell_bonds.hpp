#pragma once

#include <map>

#include "microsimulator/model.hpp"

namespace microsimulator::detail {

struct Protein {
  CellAdhesion rule;
  std::size_t species;
  std::vector<bool> expressed;
};
using Proteins = std::map<std::string, Protein>;

[[nodiscard]] Proteins adhesion_proteins(const ModelDefinition& definition,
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
  BondStep(const Proteins& proteins, const WorldState& world, const ConstraintSet& walls,
           std::vector<CellBond>& groups, ContactDynamicsParameters& dynamics);
  float reach{};
  void finish(const WorldState& world, const ContactGraph& contacts,
              std::span<const float> tensions, float dt, std::uint64_t seed, std::uint64_t step);

 private:
  const Proteins& proteins_;
  const ConstraintSet& walls_;
  std::vector<CellBond>& groups_;
  std::map<std::string, std::vector<double>> activity_;
};

[[nodiscard]] JsonValue bonds_json(std::span<const CellBond> groups);
[[nodiscard]] std::vector<CellBond> restore_bonds(const JsonValue* value, const WorldState& world,
                                                  const Proteins& proteins);

}  // namespace microsimulator::detail
