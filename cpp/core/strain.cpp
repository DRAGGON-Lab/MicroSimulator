#include "microsimulator/strain.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <type_traits>
#include <utility>

#include "core/coating.hpp"

namespace microsimulator {
namespace {

void require_finite(float value, const char* what) {
  if (!std::isfinite(value)) {
    throw ModelError(std::string(what) + " must be finite");
  }
}

template <typename Symbol, typename Value>
void put(std::vector<std::pair<Symbol, Value>>& entries, const Symbol& symbol, Value value) {
  for (auto& [existing, held] : entries) {
    if (existing.name == symbol.name) {
      if constexpr (std::is_same_v<Symbol, Signal>)
        detail::merge_coating(existing, symbol);
      else
        existing = symbol;
      held = std::move(value);
      return;
    }
  }
  entries.emplace_back(symbol, std::move(value));
}

}  // namespace

Distribution Distribution::at_least(float bound) const {
  auto result = *this;
  result.minimum = bound;
  return result;
}

Distribution Distribution::at_most(float bound) const {
  auto result = *this;
  result.maximum = bound;
  return result;
}

void Distribution::validate() const {
  require_finite(first, "a distribution's parameters");
  require_finite(second, "a distribution's parameters");
  if (kind == Kind::uniform && second < first) {
    throw ModelError("a uniform distribution's upper bound must not be below its lower bound");
  }
  if (kind == Kind::normal && second < 0.0F) {
    throw ModelError("a normal distribution's deviation must not be negative");
  }
  if (std::isnan(minimum) || std::isnan(maximum) || maximum < minimum) {
    throw ModelError("a distribution's bounds must be ordered");
  }
}

float Distribution::least() const noexcept {
  const auto unbounded =
      kind == Kind::normal && second > 0.0F ? -std::numeric_limits<float>::infinity() : first;
  return std::clamp(unbounded, minimum, maximum);
}

float Distribution::greatest() const noexcept {
  const auto unbounded = kind == Kind::normal && second > 0.0F
                             ? std::numeric_limits<float>::infinity()
                             : (kind == Kind::uniform ? second : first);
  return std::clamp(unbounded, minimum, maximum);
}

void validate_division_fraction(const Distribution& fraction) {
  fraction.validate();
  if (!(fraction.least() > 0.0F && fraction.greatest() < 1.0F)) {
    throw ModelError("every draw of a division fraction must lie strictly between zero and one");
  }
}

Distribution uniform(float lower, float upper) {
  Distribution result(Distribution::Kind::uniform, lower, upper);
  result.validate();
  return result;
}

Distribution normal(float mean, float deviation) {
  Distribution result(Distribution::Kind::normal, mean, deviation);
  result.validate();
  return result;
}

Distribution noisy(float lower, float upper) {
  return uniform(lower, upper);
}

Expr monod(const Signal& signal, MonodParameters parameters) {
  if (!std::isfinite(parameters.rate) || !std::isfinite(parameters.half) ||
      parameters.half <= 0.0F) {
    throw ModelError("a Monod response needs a finite rate and a positive half-saturation");
  }
  const Expr available = max(signal, 0.0F);
  return parameters.rate * available / (parameters.half + available);
}

Expr growth_yield(float yield) {
  if (!std::isfinite(yield) || yield <= 0.0F) {
    throw ModelError("a growth yield must be positive and finite");
  }
  return cell::volume_change_rate / yield;
}

Trigger on_contact_with(std::initializer_list<Strain> neighbors, float rate, float reach) {
  std::vector<std::string> names;
  names.reserve(neighbors.size());
  for (const auto& neighbor : neighbors) {
    names.push_back(neighbor.name());
  }
  return on_contact_with(std::move(names), rate, reach);
}

Trigger on_contact_with(std::vector<std::string> neighbors, float rate, float reach) {
  if (!std::isfinite(rate) || rate < 0.0F) {
    throw ModelError("a contact rate must be finite and non-negative");
  }
  if (!std::isfinite(reach) || reach <= 0.0F) {
    throw ModelError("the reach of a contact must be finite and positive");
  }
  if (neighbors.empty()) {
    throw ModelError("a contact trigger needs at least one neighboring strain");
  }
  return {.neighbors = std::move(neighbors), .rate = rate, .reach = reach, .condition = {}};
}

Trigger when(Expr condition) {
  return {.neighbors = {}, .condition = std::move(condition)};
}

Strain::Strain(std::string name) {
  if (name.empty()) {
    throw ModelError("a strain needs a name");
  }
  rules_.name = std::move(name);
}

Strain Strain::from_rules(StrainRules rules) {
  Strain strain(rules.name);
  strain.rules_ = std::move(rules);
  return strain;
}

Strain& Strain::grows(Expr rate) {
  rules_.growth = std::move(rate);
  return *this;
}

Strain& Strain::expresses(const Species& species, Expr rate) {
  put(rules_.expression, species, std::move(rate));
  return *this;
}

Strain& Strain::secretes(const Signal& signal, Expr rate) {
  put(rules_.exchange, signal, std::move(rate));
  return *this;
}

Strain& Strain::consumes(const Signal& signal, Expr rate) {
  put(rules_.exchange, signal, -rate);
  return *this;
}

Strain& Strain::degrades(const Signal& signal, Expr rate) {
  put(rules_.degradation, signal, std::move(rate));
  return *this;
}

Strain& Strain::reports(const Species& species, Expr value) {
  put(rules_.assignment, species, std::move(value));
  return *this;
}

Strain& Strain::divides_at(Distribution length, Jitter jitter) {
  length.validate();
  rules_.division_length = length;
  rules_.adds_length = false;
  rules_.division_condition.reset();
  rules_.jitter = jitter;
  return *this;
}

Strain& Strain::divides_after_adding(Distribution length, Jitter jitter) {
  length.validate();
  rules_.division_length = length;
  rules_.adds_length = true;
  rules_.division_condition.reset();
  rules_.jitter = jitter;
  return *this;
}

Strain& Strain::divides_when(Expr condition, Jitter jitter) {
  rules_.division_condition = std::move(condition);
  rules_.division_length.reset();
  rules_.adds_length = false;
  rules_.jitter = jitter;
  return *this;
}

Strain& Strain::splitting_at(Distribution fraction) {
  validate_division_fraction(fraction);
  rules_.division_fraction = fraction;
  return *this;
}

Strain& Strain::reorienting(DivisionAxis axis) {
  rules_.division_axis = axis;
  return *this;
}

Strain& Strain::inheriting(std::initializer_list<Species> species, Distribution factor) {
  factor.validate();
  for (const auto& entry : species) {
    put(rules_.inheritance, entry, factor);
  }
  return *this;
}

Strain& Strain::partitioning(std::initializer_list<Property> counts) {
  if (counts.size() == 0) {
    throw ModelError("a partition needs at least one property");
  }
  rules_.partitions.emplace_back(counts);
  return *this;
}

Strain& Strain::sharing(const std::vector<Property>& counts) {
  for (const auto& property : counts) {
    if (std::ranges::find(rules_.shares, property.name, &Property::name) == rules_.shares.end()) {
      rules_.shares.push_back(property);
    }
  }
  return *this;
}

Strain& Strain::reacts(std::vector<std::pair<Property, float>> changes, Expr propensity) {
  rules_.reactions.push_back({.changes = std::move(changes), .propensity = std::move(propensity)});
  return *this;
}

Strain& Strain::anchoring() {
  rules_.anchors = true;
  return *this;
}

Strain& Strain::swims(Expr speed) {
  rules_.swimming = std::move(speed);
  return *this;
}

Strain& Strain::tumbles(Expr rate) {
  rules_.tumbling = std::move(rate);
  rules_.tumbles_in_plane = false;
  return *this;
}

Strain& Strain::tumbles_in_plane(Expr rate) {
  rules_.tumbling = std::move(rate);
  rules_.tumbles_in_plane = true;
  return *this;
}

Strain& Strain::sticks_to(const Strain& other, float force) {
  if (!std::isfinite(force) || force <= 0.0F) {
    throw ModelError("the force that holds two cells together must be positive and finite");
  }
  for (auto& [name, held] : rules_.cohesion) {
    if (name == other.name()) {
      held = force;
      return *this;
    }
  }
  rules_.cohesion.emplace_back(other.name(), force);
  return *this;
}

Strain& Strain::chains(float strength) {
  if (!std::isfinite(strength) || strength <= 0.0F) {
    throw ModelError("the strength of a chain's joints must be positive and finite");
  }
  rules_.joint_strength = strength;
  return *this;
}

Strain& Strain::slows_diffusion(float inside) {
  if (!(inside > 0.0F && inside <= 1.0F)) {
    throw ModelError("the diffusivity inside a cell must be a share, above zero and at most one");
  }
  rules_.diffusion_inside = inside;
  return *this;
}

Strain& Strain::sheds(const Strain& matrix, Expr rate) {
  if (matrix.name() == name()) {
    throw ModelError("a strain cannot shed cells of its own kind");
  }
  const auto stated =
      std::ranges::find(rules_.shedding, matrix.name(), &std::pair<std::string, Expr>::first);
  if (stated != rules_.shedding.end()) {
    stated->second = std::move(rate);
  } else {
    rules_.shedding.emplace_back(matrix.name(), std::move(rate));
  }
  return *this;
}

Strain& Strain::dies_when(Expr condition) {
  rules_.death = std::move(condition);
  return *this;
}

Strain& Strain::becomes(const Strain& other, Trigger trigger) {
  rules_.transitions.emplace_back(other.name(), std::move(trigger));
  return *this;
}

Strain& Strain::with_radius(float radius) {
  if (!std::isfinite(radius) || radius <= 0.0F) {
    throw ModelError("a strain's radius must be positive and finite");
  }
  rules_.radius = radius;
  return *this;
}

Strain& Strain::starting_with(const Species& species, Distribution level) {
  level.validate();
  put(rules_.initial_species, species, level);
  return *this;
}

Strain& Strain::starting_with(const Property& property, Distribution value) {
  value.validate();
  put(rules_.initial_properties, property, value);
  return *this;
}

}  // namespace microsimulator
