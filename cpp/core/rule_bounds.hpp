#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

#include "core/rational.hpp"
#include "microsimulator/expression.hpp"

// What the rules of a model can reach: whether each varies continuously, the
// range it stays in, and what it grows with. The Lean library defines the same
// analysis in lean/MicroSimulator/Document/Check/Bound.lean and proves there
// what it says of a rule. The two have to agree.
namespace microsimulator::detail {

// A power, where nothing stands for an infinite one.
using Exponent = std::optional<Rational>;

// A product of powers of quantities, by their numbers. A quantity that is not
// held has the power zero.
using Monomial = std::map<std::size_t, Exponent>;
using Monomials = std::vector<Monomial>;

[[nodiscard]] Monomial operator+(const Monomial& first, const Monomial& second);

// What is known of a value: a range, and the monomials whose sum, times some
// number, each of its parts stays below.
struct Bound {
  std::optional<Rational> least;
  std::optional<Rational> greatest;
  // What bounds the positive part and the negative part.
  Monomials rise;
  Monomials fall;
  // What the value is above, each times some positive number.
  Monomials floor;

  [[nodiscard]] bool is_nonnegative() const {
    return least.has_value() && least->sign() >= 0;
  }
  [[nodiscard]] bool is_positive() const {
    return least.has_value() && least->sign() > 0;
  }
  // The bound of a value that a load may lessen: of all that lies between zero
  // and the value.
  [[nodiscard]] Bound lessened() const;
  // The bound of a value that is known not to be negative.
  [[nodiscard]] Bound at_least_zero() const;
  // Its monomials without those that its range makes needless.
  [[nodiscard]] Bound tidy() const;

  [[nodiscard]] static Bound constant(const Rational& value);
};

[[nodiscard]] Bound product(const Bound& first, const Bound& second);

// The names that the rules of a model read, and the numbers of its quantities:
// the signals, the species, the length of a cell, the biomass of the colony,
// how far the colony reaches, and the counts.
struct Quantities {
  std::vector<std::string> signals;
  std::vector<std::string> species;
  std::vector<std::string> properties;

  [[nodiscard]] std::size_t signal(std::size_t index) const noexcept {
    return index;
  }
  [[nodiscard]] std::size_t one_species(std::size_t index) const noexcept {
    return signals.size() + index;
  }
  [[nodiscard]] std::size_t length() const noexcept {
    return signals.size() + species.size();
  }
  [[nodiscard]] std::size_t biomass() const noexcept {
    return length() + 1;
  }
  [[nodiscard]] std::size_t colony() const noexcept {
    return length() + 2;
  }
  [[nodiscard]] std::size_t count(std::size_t index) const noexcept {
    return length() + 3 + index;
  }
  [[nodiscard]] bool is_count(std::size_t quantity) const noexcept {
    return quantity >= count(0);
  }
  [[nodiscard]] std::size_t size() const noexcept {
    return count(properties.size());
  }

  // The number of a property, or nothing for one that the engine keeps.
  [[nodiscard]] std::optional<std::size_t> property(const std::string& name) const;
};

// The number of a name in a list that holds it.
[[nodiscard]] std::size_t index_of(const std::vector<std::string>& names, const std::string& name);

// What a rule can read, by symbol. Nothing for what it may not read.
struct Known {
  std::function<Bound(std::size_t)> signal;
  std::function<Bound(std::size_t)> species;
  std::function<Bound(std::size_t)> property;
  // A property that the engine keeps for a cell, by its name.
  std::function<std::optional<Bound>(const std::string&)> kept;
  std::function<std::optional<Bound>(RateOp)> cell;
};

// A weighted sum that is at least `value`. Its terms are rules that follow the
// levels of a cell without a jump, by the numbers that their reader gives them.
struct Claim {
  std::map<std::size_t, Rational> weights;
  Rational value;

  [[nodiscard]] bool operator==(const Claim&) const = default;
};
[[nodiscard]] bool are_apart(const std::vector<Claim>& claims);

// Reads the rules of one model. Every member throws CheckLimitError once the
// work of all of them together passes a limit.
class RuleReader {
 public:
  explicit RuleReader(const Quantities& quantities) : quantities_(&quantities) {
  }

  // What a rule can reach, or nothing where it may jump or its analysis gives up.
  [[nodiscard]] std::optional<Bound> bound(const Expr& rule, const Known& known);
  // Whether a condition is built from comparisons that have boundaries.
  [[nodiscard]] bool is_sound_condition(const Expr& condition, const Known& known);
  // What a condition says of the levels of a cell where it holds.
  [[nodiscard]] std::vector<Claim> claims(const Expr& condition);
  // Whether a rule reads a signal, or the rate of growth, which may follow one.
  [[nodiscard]] bool follows_signals(const Expr& rule);
  // The rule with others in the place of species.
  [[nodiscard]] Expr substitute(const Expr& rule, const std::vector<std::optional<Expr>>& values);
  // The species that a rule reads.
  [[nodiscard]] std::set<std::size_t> species_read(const Expr& rule);

  void spend(std::size_t work = 1);

 private:
  struct Traits {
    // Only events change the value.
    bool steady{true};
    bool follows_signals{false};
    std::set<std::size_t> properties;
    std::set<std::size_t> species;
  };
  struct Linear {
    std::map<std::size_t, Rational> weights;
    Rational constant;
  };
  using Bounds = std::unordered_map<const void*, std::optional<Bound>>;

  [[nodiscard]] const Traits& traits(const Expr& rule);
  [[nodiscard]] std::optional<Bound> bound(const Expr& rule, const Known& known, Bounds& found);
  [[nodiscard]] std::optional<Bound> operation_bound(const Expr& rule, const Known& known,
                                                     Bounds& found);
  // Whether two rules are written alike, and whether one is the other with its
  // sign changed.
  [[nodiscard]] bool is_same(const Expr& first, const Expr& second);
  [[nodiscard]] bool is_opposite(const Expr& first, const Expr& second);
  // Whether an operation on two values with these bounds gives nothing negative,
  // whatever its own bound says.
  [[nodiscard]] bool is_never_negative(const Expr& rule, const Bound& first, const Bound& second);
  [[nodiscard]] bool is_sound_condition(const Expr& condition, const Known& known, Bounds& found);
  // What a rule is from how it is written, among levels of which only a property
  // and a coordinate of the center may be negative.
  [[nodiscard]] bool is_nonnegative(const Expr& rule);
  [[nodiscard]] bool is_positive(const Expr& rule);
  // Whether a rule follows the levels of a cell without a jump.
  [[nodiscard]] bool is_gradual(const Expr& rule);
  // The number of a term, the same for all that are written alike.
  [[nodiscard]] std::size_t term(const Expr& rule);
  [[nodiscard]] std::optional<Linear> linear(const Expr& rule);
  [[nodiscard]] std::vector<Claim> claims_of_at_least(const Expr& greater, const Expr& lesser);

  const Quantities* quantities_;
  std::unordered_map<const void*, Traits> traits_;
  // Keeps every rule read alive, so that no other takes its identity.
  std::vector<Expr> held_;
  // The terms of claims.
  std::vector<Expr> terms_;
  std::size_t work_{0};
};

}  // namespace microsimulator::detail
