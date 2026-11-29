#pragma once

#include <cstddef>
#include <filesystem>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "microsimulator/channels.hpp"
#include "microsimulator/expression.hpp"
#include "microsimulator/species.hpp"
#include "microsimulator/strain.hpp"

// SBML import: a bounded subset of SBML Core compiled to the rates of change
// of a strain's species.
//
// The importer reads SBML Level 3 Version 2 Core models with exactly one
// compartment, of constant size one. For a reaction r with kinetic law v_r,
// the rate of change of species i is the sum over reactions of nu[i, r] v_r,
// where nu is negative for a reactant and positive for a product. A species
// that is constant or a boundary condition has rate zero.
//
// It takes species held as concentrations with a stated initial level,
// constant parameters with stated values, constant numeric stoichiometry, and
// kinetic laws of sums, differences, products, quotients, powers, natural
// logarithms, and exponentials over species, parameters, and finite numbers.
//
// It refuses everything else it would have to guess at: text that is not
// well-formed XML, another level or version, a package the document requires,
// rules, events, constraints, initial assignments, function definitions,
// conversion factors, dynamic stoichiometry, a reaction with no kinetic law,
// other MathML, and an identifier that names nothing. It does not check a
// document against the rest of the SBML specification, such as its units.
namespace microsimulator {

inline constexpr std::size_t max_sbml_bytes = std::size_t{64} << 20U;

// Raised when an SBML document is malformed or outside the supported subset.
class SBMLImportError : public std::invalid_argument {
 public:
  using std::invalid_argument::invalid_argument;
};

// What an SBML model compiles to, whichever backend runs it.
struct SBMLRateModel {
  std::string model_id;
  std::string model_name;
  // The model's species, in SBML order.
  std::vector<std::string> species_ids;
  // Each species' SBML name, or its identifier where it has none.
  std::vector<std::string> species_names;
  std::vector<double> initial_levels;
  // The rate of change of each species, over the levels of them all.
  SpeciesRatePlan rate_plan;

  // The species' labels: each name, or the identifier where the name is
  // blank.
  [[nodiscard]] ChannelMetadata channel_metadata() const;
  // The species as symbols. Each takes its label for a name, or its SBML
  // identifier where two species share a label.
  [[nodiscard]] std::vector<Species> species() const;
  // The rate of change of each species, as an expression over `species()`.
  [[nodiscard]] std::vector<std::pair<Species, Expr>> rates() const;
  // Has a strain express every species at its rate, from its initial level.
  Strain& apply(Strain& strain) const;
};

// Reads SBML text and compiles the supported subset.
[[nodiscard]] SBMLRateModel parse_sbml(std::string_view source);
// Reads an SBML file of at most `max_sbml_bytes` and compiles it.
[[nodiscard]] SBMLRateModel load_sbml(const std::filesystem::path& path);

}  // namespace microsimulator
