#pragma once

#include "microsimulator/expression.hpp"

namespace microsimulator {
struct ModelDefinition;

namespace detail {

// Replacing a medium or rate may supply a coating, but a bare name never erases one.
inline void merge_coating(Signal& held, const Signal& signal) {
  if (!signal.coating) return;
  if (held.coating && held.coating != signal.coating)
    throw ModelError("conflicting coating definitions for '" + signal.name + "'");
  if (!held.coating) held.coating = signal.coating;
}

// Check explicit references before strain rules are reduced to names in a document.
void check_coatings(const ModelDefinition& definition);

}  // namespace detail
}  // namespace microsimulator
