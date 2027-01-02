#pragma once

#include <array>
#include <string>
#include <string_view>
#include <vector>

#include "microsimulator/model.hpp"

namespace microsimulator::detail {

// Properties that the engine keeps for a cell: the length at which it divides,
// and the place at which a held lineage is attached.
inline constexpr std::string_view division_length_name = "division length";
inline constexpr std::array<std::string_view, 3> anchor_names{"anchor x", "anchor y", "anchor z"};

// The names of the signals, species, and properties that a model declares,
// without the properties that the engine keeps for itself.
struct ModelNames {
  std::vector<std::string> signals;
  std::vector<std::string> species;
  std::vector<std::string> properties;
};

// Why a model is not known to be well posed, each with a path from the spec of
// its document, or nothing for one that is: a model whose equations have one
// solution from every start, which depends continuously on it.
//
// The Lean library proves this of every model without a reason
// (`everyValidModelIsWellPosed`), by the same conditions as here, which it
// holds in lean/MicroSimulator/Document/Check. Experimental CPU runs may
// opt out of the protein or EPS coverage checks individually and carry no such guarantee.
// A change to the one needs the same change to the other. A test compares
// what the two say of many models, word by word.
//
// The numbers are exact fractions of the decimals that the model's document
// holds. The conditions are sufficient, so a few models with a reason are
// harmless. The definition has to be one that the engine can build.
[[nodiscard]] std::vector<DocumentIssue> ill_posed(const ModelDefinition& definition,
                                                   const ModelNames& names,
                                                   bool experimental_cell_adhesion = false,
                                                   bool experimental_eps = false);

}  // namespace microsimulator::detail
