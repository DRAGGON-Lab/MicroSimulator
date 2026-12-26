#include "core/rule_bounds.hpp"

#include <algorithm>
#include <iterator>
#include <utility>

namespace microsimulator::detail {

namespace {

constexpr std::size_t max_monomials = 4096;
constexpr std::size_t max_work = 5'000'000;

[[nodiscard]] bool contains(const Monomials& list, const Monomial& monomial) {
  return std::ranges::find(list, monomial) != list.end();
}

// The order of a list decides which monomial of a floor divides another, so
// these keep it as the lists of the Lean library do.
[[nodiscard]] Monomials without_repeats(Monomials list) {
  if (list.size() > max_monomials) {
    throw CheckLimitError("a rule has too many terms to check");
  }
  Monomials kept;
  for (std::size_t index = 0; index < list.size(); ++index) {
    if (std::find(list.begin() + static_cast<std::ptrdiff_t>(index) + 1, list.end(), list[index]) ==
        list.end()) {
      kept.push_back(list[index]);
    }
  }
  return kept;
}

[[nodiscard]] Monomials united(const Monomials& first, const Monomials& second) {
  Monomials added;
  for (std::size_t index = first.size(); index-- > 0;) {
    if (!contains(second, first[index]) && !contains(added, first[index])) {
      added.push_back(first[index]);
    }
  }
  std::ranges::reverse(added);
  added.insert(added.end(), second.begin(), second.end());
  return added;
}

[[nodiscard]] Monomials shared(const Monomials& first, const Monomials& second) {
  Monomials both;
  std::ranges::copy_if(first, std::back_inserter(both),
                       [&](const Monomial& monomial) { return contains(second, monomial); });
  return both;
}

[[nodiscard]] Monomials products(const Monomials& first, const Monomials& second) {
  if (first.size() * second.size() > max_monomials) {
    throw CheckLimitError("a rule has too many terms to check");
  }
  Monomials all;
  for (const auto& one : first) {
    for (const auto& other : second) {
      all.push_back(one + other);
    }
  }
  return without_repeats(std::move(all));
}

template <typename Change>
[[nodiscard]] Monomials changed(const Monomials& list, Change&& change) {
  Monomials result;
  for (const auto& monomial : list) {
    result.push_back(change(monomial));
  }
  return without_repeats(std::move(result));
}

[[nodiscard]] bool at_most(const Monomial& first, const Monomial& second) {
  return std::ranges::all_of(first, [&](const auto& entry) {
    const auto other = second.find(entry.first);
    return other != second.end() && (!other->second.has_value() ||
                                     (entry.second.has_value() && *entry.second <= *other->second));
  });
}

// What is left of a monomial over a floor. A monomial of the floor that
// divides it is taken from it, unless it has an infinite power of what the
// floor has. One that is a higher power of the same single quantity leaves
// nothing to grow.
[[nodiscard]] Monomial over(const Monomial& monomial, const Monomials& floor) {
  if (std::ranges::any_of(floor, [&](const Monomial& below) {
        return below.size() <= 1 && at_most(monomial, below);
      })) {
    return {};
  }
  const auto divides = [&](const Monomial& below) {
    return !below.empty() && at_most(below, monomial) &&
           std::ranges::all_of(
               below, [&](const auto& entry) { return monomial.at(entry.first).has_value(); });
  };
  const auto below = std::ranges::find_if(floor, divides);
  if (below == floor.end()) {
    return monomial;
  }
  auto left = monomial;
  for (const auto& [quantity, exponent] : *below) {
    auto& held = left.at(quantity);
    held = *held - *exponent;
    if (held->sign() == 0) {
      left.erase(quantity);
    }
  }
  return left;
}

using Value = std::optional<Rational>;

// The sum of two numbers, if both are known.
[[nodiscard]] Value sum(const Value& first, const Value& second) {
  return first.has_value() && second.has_value() ? Value(*first + *second) : std::nullopt;
}

[[nodiscard]] Value lesser(const Value& first, const Value& second) {
  return first.has_value() && second.has_value() ? Value(std::min(*first, *second)) : std::nullopt;
}

[[nodiscard]] Value greater(const Value& first, const Value& second) {
  return first.has_value() && second.has_value() ? Value(std::max(*first, *second)) : std::nullopt;
}

[[nodiscard]] Value opposite(const Value& value) {
  return value.has_value() ? Value(-*value) : std::nullopt;
}

// The most that a part of a value can be, where nothing stands for infinity.
[[nodiscard]] Value part(const Value& end) {
  return end.has_value() ? Value(std::max(*end, Rational(0))) : std::nullopt;
}

// A product of two parts, where zero times infinity is zero.
[[nodiscard]] Value parts_product(const Value& first, const Value& second) {
  if ((first.has_value() && first->sign() == 0) || (second.has_value() && second->sign() == 0)) {
    return Rational(0);
  }
  return first.has_value() && second.has_value() ? Value(*first * *second) : std::nullopt;
}

[[nodiscard]] Bound negated(const Bound& x) {
  return {.least = opposite(x.greatest),
          .greatest = opposite(x.least),
          .rise = x.fall,
          .fall = x.rise,
          .floor = {}};
}

[[nodiscard]] Bound total(const Bound& x, const Bound& y) {
  Bound result{.least = sum(x.least, y.least),
               .greatest = sum(x.greatest, y.greatest),
               .rise = united(x.rise, y.rise),
               .fall = united(x.fall, y.fall),
               .floor = {}};
  // A negative term may use up the floor of the other.
  if ((x.is_nonnegative() && y.is_nonnegative()) || result.is_positive()) {
    result.floor = united(x.floor, y.floor);
  }
  return result;
}

[[nodiscard]] std::optional<Bound> quotient(const Bound& x, const Bound& y) {
  if (!y.is_positive()) {
    return std::nullopt;
  }
  auto result = product(x, {.least = y.greatest.has_value() ? y.greatest->inverse() : Rational(0),
                            .greatest = y.least->inverse(),
                            .rise = {{}},
                            .fall = {},
                            .floor = {}});
  const auto reduced = [&](const Monomial& monomial) { return over(monomial, y.floor); };
  result.rise = changed(x.rise, reduced);
  result.fall = changed(x.fall, reduced);
  return result;
}

[[nodiscard]] Bound least_of(const Bound& x, const Bound& y) {
  return {.least = lesser(x.least, y.least),
          .greatest = x.greatest.has_value() && y.greatest.has_value()
                          ? lesser(x.greatest, y.greatest)
                          : (x.greatest.has_value() ? x.greatest : y.greatest),
          .rise = x.greatest.has_value() ? x.rise : y.rise,
          .fall = united(x.fall, y.fall),
          .floor = shared(x.floor, y.floor)};
}

[[nodiscard]] Bound greatest_of(const Bound& x, const Bound& y) {
  auto result = negated(least_of(negated(x), negated(y)));
  result.floor = united(x.floor, y.floor);
  return result;
}

[[nodiscard]] Bound either_of(const Bound& x, const Bound& y) {
  return {.least = lesser(x.least, y.least),
          .greatest = greater(x.greatest, y.greatest),
          .rise = united(x.rise, y.rise),
          .fall = united(x.fall, y.fall),
          .floor = shared(x.floor, y.floor)};
}

// Three to the least whole number that is not below `value` or zero.
[[nodiscard]] Value three_to(const Rational& value) {
  return power(3, std::max(value.ceil(), Rational(0)));
}

// Uses e^a <= 3^ceil(a), since e^a itself is no fraction.
[[nodiscard]] Bound exponential(const Bound& x) {
  Bound result{.least = Rational(0),
               .greatest = x.greatest.has_value() ? three_to(*x.greatest) : std::nullopt,
               .rise = {{}},
               .fall = {},
               .floor = {}};
  if (x.is_nonnegative()) {
    result.least = Rational(1);
  } else if (x.least.has_value()) {
    result.least = three_to(-*x.least).value_or(Rational(0)).inverse();
  }
  for (auto monomial : x.rise) {
    for (auto& [quantity, exponent] : monomial) {
      exponent.reset();
    }
    result.rise.push_back(std::move(monomial));
  }
  result.rise = without_repeats(std::move(result.rise));
  return result;
}

// Uses 1 - 1/a <= log a <= a - 1.
[[nodiscard]] std::optional<Bound> logarithm(const Bound& x) {
  if (!x.is_positive()) {
    return std::nullopt;
  }
  return Bound{.least = Rational(1) - x.least->inverse(),
               .greatest = sum(x.greatest, Rational(-1)),
               .rise = x.rise,
               .fall = {{}},
               .floor = {}};
}

// A whole power may be taken of anything, another of what is not negative, and
// one below one only of what is above a positive number. Where a number of the
// range is too long to hold, the range is wider.
[[nodiscard]] std::optional<Bound> powered(const Bound& x, const Rational& exponent) {
  const auto raised = [&](const Monomials& list) {
    return changed(list, [&](Monomial monomial) {
      for (auto& [quantity, held] : monomial) {
        if (held.has_value()) {
          held = *held * exponent;
        }
      }
      return monomial;
    });
  };
  const Rational one(1);
  if (exponent.sign() == 0) {
    return Bound::constant(one);
  }
  if (exponent.sign() < 0) {
    if (!x.is_positive()) {
      return std::nullopt;
    }
    const auto count = (-exponent).ceil();
    Bound result{
        .least = Rational(0), .greatest = std::nullopt, .rise = {{}}, .fall = {}, .floor = {}};
    if (x.greatest.has_value()) {
      result.least = std::min(one, power(x.greatest->inverse(), count).value_or(Rational(0)));
    }
    result.greatest = greater(one, power(x.least->inverse(), count));
    return result;
  }
  if (x.is_nonnegative()) {
    if (exponent < one && !x.is_positive()) {
      return std::nullopt;
    }
    const auto low = exponent.floor();
    const auto high = exponent.ceil();
    Bound result{.least = lesser(power(*x.least, low), power(*x.least, high)),
                 .greatest = std::nullopt,
                 .rise = raised(x.rise),
                 .fall = {},
                 .floor = raised(x.floor)};
    if (!result.least.has_value()) {
      result.least = Rational(0);
    }
    if (x.greatest.has_value()) {
      result.greatest = greater(power(*x.greatest, low), power(*x.greatest, high));
    }
    return result;
  }
  if (!exponent.is_whole()) {
    return std::nullopt;
  }
  if (exponent.numerator().is_odd()) {
    return Bound{.least = std::nullopt,
                 .greatest = std::nullopt,
                 .rise = raised(x.rise),
                 .fall = raised(x.fall),
                 .floor = {}};
  }
  return Bound{.least = Rational(0),
               .greatest = std::nullopt,
               .rise = raised(united(x.rise, x.fall)),
               .fall = {},
               .floor = {}};
}

// The number that an expression states, if it is one.
[[nodiscard]] Value number_of(const Expr& rule) {
  if (rule.operation() == RateOp::constant) {
    return Rational::decimal(rule.value());
  }
  if (rule.operation() == RateOp::negate) {
    return opposite(number_of(rule.operands().front()));
  }
  return std::nullopt;
}

}  // namespace

Monomial operator+(const Monomial& first, const Monomial& second) {
  auto result = first;
  for (const auto& [quantity, exponent] : second) {
    const auto [held, added] = result.try_emplace(quantity, exponent);
    if (!added) {
      held->second = sum(held->second, exponent);
    }
  }
  return result;
}

Bound Bound::constant(const Rational& value) {
  return {.least = value, .greatest = value, .rise = {{}}, .fall = {{}}, .floor = {}};
}

Bound Bound::lessened() const {
  return {.least = lesser(least, Rational(0)),
          .greatest = greater(greatest, Rational(0)),
          .rise = rise,
          .fall = fall,
          .floor = {}};
}

Bound Bound::at_least_zero() const {
  auto result = *this;
  if (!result.is_nonnegative()) {
    result.least = Rational(0);
  }
  result.fall.clear();
  return result;
}

Bound Bound::tidy() const {
  auto result = *this;
  if (greatest.has_value()) {
    result.rise = greatest->sign() <= 0 ? Monomials{} : Monomials{{}};
  }
  if (least.has_value()) {
    result.fall = least->sign() >= 0 ? Monomials{} : Monomials{{}};
  }
  if (is_positive()) {
    result.floor.insert(result.floor.begin(), Monomial{});
  } else if (!is_nonnegative()) {
    result.floor.clear();
  }
  return result;
}

Bound product(const Bound& x, const Bound& y) {
  const auto x_up = part(x.greatest);
  const auto y_up = part(y.greatest);
  const auto x_down = part(opposite(x.least));
  const auto y_down = part(opposite(y.least));
  return {
      .least = x.is_nonnegative() && y.is_nonnegative()
                   ? Value(*x.least * *y.least)
                   : opposite(greater(parts_product(x_up, y_down), parts_product(x_down, y_up))),
      .greatest = greater(parts_product(x_up, y_up), parts_product(x_down, y_down)),
      .rise = united(products(x.rise, y.rise), products(x.fall, y.fall)),
      .fall = united(products(x.rise, y.fall), products(x.fall, y.rise)),
      .floor = products(x.floor, y.floor)};
}

std::size_t index_of(const std::vector<std::string>& names, const std::string& name) {
  return static_cast<std::size_t>(std::ranges::find(names, name) - names.begin());
}

std::optional<std::size_t> Quantities::property(const std::string& name) const {
  const auto index = index_of(properties, name);
  return index < properties.size() ? std::optional(index) : std::nullopt;
}

bool are_apart(const std::vector<Claim>& claims) {
  return std::ranges::any_of(claims, [&](const Claim& first) {
    return std::ranges::any_of(claims, [&](const Claim& second) {
      return (first.value + second.value).sign() > 0 &&
             first.weights.size() == second.weights.size() &&
             std::ranges::equal(first.weights, second.weights,
                                [](const auto& one, const auto& other) {
                                  return one.first == other.first && one.second == -other.second;
                                });
    });
  });
}

void RuleReader::spend(std::size_t work) {
  work_ += work;
  if (work_ > max_work) {
    throw CheckLimitError("the model has too much in it to check");
  }
}

const RuleReader::Traits& RuleReader::traits(const Expr& rule) {
  if (const auto held = traits_.find(rule.identity()); held != traits_.end()) {
    return held->second;
  }
  spend();
  Traits result;
  switch (rule.operation()) {
    case RateOp::constant:
    case RateOp::cell_type:
      break;
    case RateOp::property:
      // A length or a place that the engine keeps is no count.
      if (const auto index = quantities_->property(rule.symbol()); index.has_value()) {
        result.properties.insert(*index);
      } else {
        result.steady = false;
      }
      break;
    case RateOp::species:
      result.steady = false;
      result.species.insert(index_of(quantities_->species, rule.symbol()));
      break;
    case RateOp::signal:
    case RateOp::growth_rate:
      result.steady = false;
      result.follows_signals = true;
      break;
    default:
      result.steady = !rule.operands().empty();
      for (const auto& operand : rule.operands()) {
        const auto& inner = traits(operand);
        result.steady = result.steady && inner.steady;
        result.follows_signals = result.follows_signals || inner.follows_signals;
        result.properties.insert(inner.properties.begin(), inner.properties.end());
        result.species.insert(inner.species.begin(), inner.species.end());
      }
  }
  held_.push_back(rule);
  return traits_.emplace(rule.identity(), std::move(result)).first->second;
}

bool RuleReader::follows_signals(const Expr& rule) {
  return traits(rule).follows_signals;
}

std::set<std::size_t> RuleReader::species_read(const Expr& rule) {
  return traits(rule).species;
}

Expr RuleReader::substitute(const Expr& rule, const std::vector<std::optional<Expr>>& values) {
  spend();
  if (rule.operation() == RateOp::species) {
    return values[index_of(quantities_->species, rule.symbol())].value_or(rule);
  }
  const auto operands = rule.operands();
  switch (operands.size()) {
    case 1:
      return Expr::unary(rule.operation(), substitute(operands[0], values));
    case 2:
      return Expr::binary(rule.operation(), substitute(operands[0], values),
                          substitute(operands[1], values));
    case 3:
      return Expr::select(substitute(operands[0], values), substitute(operands[1], values),
                          substitute(operands[2], values));
    default:
      return rule;
  }
}

bool RuleReader::is_same(const Expr& first, const Expr& second) {
  spend();
  if (first.identity() == second.identity()) {
    return true;
  }
  return first.operation() == second.operation() && first.value() == second.value() &&
         first.symbol() == second.symbol() &&
         std::ranges::equal(
             first.operands(), second.operands(),
             [&](const Expr& one, const Expr& other) { return is_same(one, other); });
}

bool RuleReader::is_opposite(const Expr& first, const Expr& second) {
  const auto negates = [&](const Expr& one, const Expr& other) {
    return one.operation() == RateOp::negate && is_same(one.operands()[0], other);
  };
  return negates(first, second) || negates(second, first) ||
         (first.operation() == RateOp::subtract && second.operation() == RateOp::subtract &&
          is_same(first.operands()[0], second.operands()[1]) &&
          is_same(first.operands()[1], second.operands()[0]));
}

bool RuleReader::is_never_negative(const Expr& rule, const Bound& first, const Bound& second) {
  switch (rule.operation()) {
    case RateOp::maximum:
      return is_opposite(rule.operands()[0], rule.operands()[1]);
    case RateOp::power:
      return first.is_nonnegative();
    case RateOp::divide:
      return first.is_nonnegative() && second.is_nonnegative();
    default:
      return false;
  }
}

std::optional<Bound> RuleReader::bound(const Expr& rule, const Known& known) {
  Bounds found;
  return bound(rule, known, found);
}

std::optional<Bound> RuleReader::bound(const Expr& rule, const Known& known, Bounds& found) {
  if (const auto held = found.find(rule.identity()); held != found.end()) {
    return held->second;
  }
  held_.push_back(rule);
  auto result = operation_bound(rule, known, found);
  if (result.has_value()) {
    const auto operands = rule.operands();
    if (operands.size() == 2 && is_never_negative(rule, *bound(operands[0], known, found),
                                                  *bound(operands[1], known, found))) {
      result = result->at_least_zero();
    }
    result = result->tidy();
    spend(1 + result->rise.size() + result->fall.size());
  }
  return found.emplace(rule.identity(), std::move(result)).first->second;
}

std::optional<Bound> RuleReader::operation_bound(const Expr& rule, const Known& known,
                                                 Bounds& found) {
  const auto operands = rule.operands();
  if (operands.empty()) {
    switch (rule.operation()) {
      case RateOp::constant:
        return Bound::constant(Rational::decimal(rule.value()));
      case RateOp::signal:
        return known.signal(index_of(quantities_->signals, rule.symbol()));
      case RateOp::species:
        return known.species(index_of(quantities_->species, rule.symbol()));
      case RateOp::property: {
        const auto index = quantities_->property(rule.symbol());
        return index.has_value() ? known.property(*index) : known.kept(rule.symbol());
      }
      default:
        return known.cell(rule.operation());
    }
  }
  if (rule.operation() == RateOp::select) {
    if (!traits(operands[0]).steady || !bound(operands[0], known, found).has_value()) {
      return std::nullopt;
    }
    const auto first = bound(operands[1], known, found);
    const auto second = bound(operands[2], known, found);
    return first.has_value() && second.has_value() ? std::optional(either_of(*first, *second))
                                                   : std::nullopt;
  }
  // Whatever only events change has a bound for as long as the properties that
  // it reads have one.
  const auto or_steady = [&](std::optional<Bound> result,
                             const Expr& hidden) -> std::optional<Bound> {
    const auto& inside = traits(hidden);
    if (result.has_value() || !inside.steady) {
      return result;
    }
    Monomial monomial;
    for (const auto property : inside.properties) {
      monomial.emplace(quantities_->count(property), std::nullopt);
    }
    return Bound{.least = std::nullopt,
                 .greatest = std::nullopt,
                 .rise = {monomial},
                 .fall = {monomial},
                 .floor = {}};
  };
  const auto x = bound(operands[0], known, found);
  if (!x.has_value()) {
    return std::nullopt;
  }
  if (operands.size() == 1) {
    switch (rule.operation()) {
      case RateOp::negate:
        return negated(*x);
      case RateOp::exponential:
        return exponential(*x);
      default:
        return or_steady(logarithm(*x), operands[0]);
    }
  }
  const auto y = bound(operands[1], known, found);
  if (!y.has_value()) {
    return std::nullopt;
  }
  switch (rule.operation()) {
    case RateOp::add:
      return total(*x, *y);
    case RateOp::subtract:
      return total(*x, negated(*y));
    case RateOp::multiply:
      return product(*x, *y);
    case RateOp::divide:
      return or_steady(quotient(*x, *y), rule);
    case RateOp::power: {
      const auto exponent = number_of(operands[1]);
      return or_steady(exponent.has_value() ? powered(*x, *exponent) : std::nullopt, rule);
    }
    case RateOp::minimum:
      return least_of(*x, *y);
    case RateOp::maximum:
      return greatest_of(*x, *y);
    default:
      // A comparison jumps unless only events change what it compares.
      return traits(rule).steady ? std::optional(Bound{.least = Rational(0),
                                                       .greatest = Rational(1),
                                                       .rise = {{}},
                                                       .fall = {},
                                                       .floor = {}})
                                 : std::nullopt;
  }
}

bool RuleReader::is_sound_condition(const Expr& condition, const Known& known) {
  Bounds found;
  return is_sound_condition(condition, known, found);
}

bool RuleReader::is_sound_condition(const Expr& condition, const Known& known, Bounds& found) {
  spend();
  const auto operands = condition.operands();
  switch (condition.operation()) {
    case RateOp::constant:
      return condition.value() == 0.0F || condition.value() == 1.0F;
    case RateOp::equal:
      return traits(operands[0]).steady && traits(operands[1]).steady;
    case RateOp::less:
    case RateOp::less_equal:
    case RateOp::greater:
    case RateOp::greater_equal:
      return bound(operands[0], known, found).has_value() &&
             bound(operands[1], known, found).has_value();
    case RateOp::minimum:
    case RateOp::maximum:
    case RateOp::multiply:
    case RateOp::select:
      return std::ranges::all_of(
          operands, [&](const Expr& operand) { return is_sound_condition(operand, known, found); });
    default:
      return false;
  }
}

bool RuleReader::is_nonnegative(const Expr& rule) {
  spend();
  const auto operands = rule.operands();
  switch (rule.operation()) {
    case RateOp::constant:
      return Rational::decimal(rule.value()).sign() >= 0;
    case RateOp::signal:
    case RateOp::species:
    case RateOp::exponential:
    case RateOp::cell_volume:
    case RateOp::cell_length:
    case RateOp::cell_radius:
    case RateOp::cell_surface_area:
      return true;
    case RateOp::power: {
      const auto is_even = [&] {
        const auto half = Rational::decimal(operands[1].value()) * Rational(1, 2);
        return half.is_whole();
      };
      return is_nonnegative(operands[0]) ||
             (operands[1].operation() == RateOp::constant && is_even());
    }
    case RateOp::add:
    case RateOp::multiply:
    case RateOp::divide:
    case RateOp::minimum:
      return is_nonnegative(operands[0]) && is_nonnegative(operands[1]);
    case RateOp::maximum:
      return is_nonnegative(operands[0]) || is_nonnegative(operands[1]);
    default:
      return false;
  }
}

bool RuleReader::is_positive(const Expr& rule) {
  spend();
  const auto operands = rule.operands();
  switch (rule.operation()) {
    case RateOp::constant:
      return Rational::decimal(rule.value()).sign() > 0;
    case RateOp::exponential:
      return true;
    case RateOp::power:
      return is_positive(operands[0]);
    case RateOp::add:
      return (is_positive(operands[0]) && is_nonnegative(operands[1])) ||
             (is_nonnegative(operands[0]) && is_positive(operands[1]));
    case RateOp::multiply:
    case RateOp::divide:
    case RateOp::minimum:
      return is_positive(operands[0]) && is_positive(operands[1]);
    case RateOp::maximum:
      return is_positive(operands[0]) || is_positive(operands[1]);
    default:
      return false;
  }
}

bool RuleReader::is_gradual(const Expr& rule) {
  spend();
  const auto operands = rule.operands();
  switch (rule.operation()) {
    case RateOp::constant:
    case RateOp::signal:
    case RateOp::species:
    case RateOp::position_x:
    case RateOp::position_y:
    case RateOp::position_z:
    case RateOp::cell_volume:
    case RateOp::cell_length:
    case RateOp::cell_radius:
    case RateOp::cell_surface_area:
      return true;
    case RateOp::property:
      return quantities_->property(rule.symbol()).has_value();
    case RateOp::negate:
    case RateOp::exponential:
      return is_gradual(operands[0]);
    case RateOp::logarithm:
      return is_gradual(operands[0]) && is_positive(operands[0]);
    case RateOp::add:
    case RateOp::subtract:
    case RateOp::multiply:
    case RateOp::minimum:
    case RateOp::maximum:
      return is_gradual(operands[0]) && is_gradual(operands[1]);
    case RateOp::divide:
      return is_gradual(operands[0]) && is_gradual(operands[1]) && is_positive(operands[1]);
    case RateOp::power:
      return is_gradual(operands[0]) && is_gradual(operands[1]) &&
             (is_positive(operands[0]) ||
              (operands[1].operation() == RateOp::constant && is_nonnegative(operands[1])));
    default:
      return false;
  }
}

std::size_t RuleReader::term(const Expr& rule) {
  const auto held =
      std::ranges::find_if(terms_, [&](const Expr& other) { return is_same(rule, other); });
  const auto index = static_cast<std::size_t>(held - terms_.begin());
  if (held == terms_.end()) {
    terms_.push_back(rule);
  }
  return index;
}

std::optional<RuleReader::Linear> RuleReader::linear(const Expr& rule) {
  spend();
  const auto combined = [](const Linear& first, const Rational& scale,
                           const Linear& second) -> Linear {
    auto result = first;
    for (const auto& [index, weight] : second.weights) {
      auto& held = result.weights[index];
      held = held + scale * weight;
      if (held.sign() == 0) {
        result.weights.erase(index);
      }
    }
    result.constant = result.constant + scale * second.constant;
    return result;
  };
  const auto scaled = [&](const Expr& inner, const Rational& scale) -> std::optional<Linear> {
    const auto held = linear(inner);
    return held.has_value() ? std::optional(combined({}, scale, *held)) : std::nullopt;
  };
  const auto operands = rule.operands();
  switch (rule.operation()) {
    case RateOp::constant:
      return Linear{.weights = {}, .constant = Rational::decimal(rule.value())};
    case RateOp::negate:
      return scaled(operands[0], -1);
    case RateOp::add:
    case RateOp::subtract: {
      const auto first = linear(operands[0]);
      const auto second = linear(operands[1]);
      if (!first.has_value() || !second.has_value()) {
        return std::nullopt;
      }
      return combined(*first, rule.operation() == RateOp::add ? 1 : -1, *second);
    }
    case RateOp::multiply:
      for (std::size_t side = 0; side < 2; ++side) {
        if (operands[side].operation() == RateOp::constant) {
          return scaled(operands[1 - side], Rational::decimal(operands[side].value()));
        }
      }
      break;
    case RateOp::divide:
      if (operands[1].operation() == RateOp::constant) {
        return scaled(operands[0], Rational::decimal(operands[1].value()).inverse());
      }
      break;
    default:
      break;
  }
  return is_gradual(rule) ? std::optional(Linear{.weights = {{term(rule), 1}}, .constant = {}})
                          : std::nullopt;
}

std::vector<Claim> RuleReader::claims_of_at_least(const Expr& greater, const Expr& lesser) {
  auto difference = linear(Expr::binary(RateOp::subtract, greater, lesser));
  if (!difference.has_value()) {
    return {};
  }
  return {{.weights = std::move(difference->weights), .value = -difference->constant}};
}

std::vector<Claim> RuleReader::claims(const Expr& condition) {
  const auto operands = condition.operands();
  switch (condition.operation()) {
    case RateOp::greater:
    case RateOp::greater_equal:
      return claims_of_at_least(operands[0], operands[1]);
    case RateOp::less:
    case RateOp::less_equal:
      return claims_of_at_least(operands[1], operands[0]);
    case RateOp::minimum:
    case RateOp::multiply: {
      auto all = claims(operands[0]);
      auto more = claims(operands[1]);
      spend(all.size() + more.size());
      std::ranges::move(more, std::back_inserter(all));
      return all;
    }
    default:
      return {};
  }
}

}  // namespace microsimulator::detail
