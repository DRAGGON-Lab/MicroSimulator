#include "core/well_posed.hpp"

#include <algorithm>
#include <cmath>
#include <functional>
#include <map>
#include <numeric>
#include <optional>
#include <set>
#include <utility>

#include "core/device_check.hpp"
#include "core/model_documents.hpp"
#include "core/rational.hpp"
#include "core/rule_bounds.hpp"

namespace microsimulator::detail {

namespace {

using Value = std::optional<Rational>;
using Values = std::vector<Value>;
using Rule = std::optional<Expr>;

const char* const jumps =
    "may jump, or divide by zero, or take a logarithm or a root of what can be zero";

[[nodiscard]] Value least_of(const Value& first, const Value& second) {
  return first.has_value() && second.has_value() ? Value(std::min(*first, *second)) : std::nullopt;
}

[[nodiscard]] Value greatest_of(const Value& first, const Value& second) {
  return first.has_value() && second.has_value() ? Value(std::max(*first, *second)) : std::nullopt;
}

[[nodiscard]] Value finite(float value) {
  return std::isfinite(value) ? Value(Rational::decimal(value)) : std::nullopt;
}

// A number that no draw is below and one that no draw is above, where there
// are such numbers.
struct Draws {
  Value least;
  Value greatest;
};

[[nodiscard]] Draws draws_of(const Distribution& distribution) {
  Draws draws;
  const auto first = Rational::decimal(distribution.first);
  const auto second = Rational::decimal(distribution.second);
  switch (distribution.kind) {
    case Distribution::Kind::constant:
      draws = {.least = first, .greatest = first};
      break;
    case Distribution::Kind::uniform:
      draws = {.least = std::min(first, second), .greatest = std::max(first, second)};
      break;
    case Distribution::Kind::normal:
      if (second.sign() == 0) {
        draws = {.least = first, .greatest = first};
      }
      break;
  }
  if (const auto minimum = finite(distribution.minimum); minimum.has_value()) {
    draws.least = draws.least.has_value() ? greatest_of(draws.least, minimum) : minimum;
    draws.greatest = greatest_of(draws.greatest, minimum);
  }
  if (const auto maximum = finite(distribution.maximum); maximum.has_value()) {
    draws.greatest = draws.greatest.has_value() ? least_of(draws.greatest, maximum) : maximum;
    draws.least = least_of(draws.least, maximum);
  }
  return draws;
}

struct Counting {
  std::map<std::size_t, Rational> changes;
  Expr propensity;
};

// The rules of a strain, by the numbers of the names they are about, with the
// rule of each assigned species in the place of the species, and with the
// condition on which the environment removes cells.
struct StrainCheck {
  const StrainRules* stated{nullptr};
  Rule growth;
  std::vector<Rule> expression;
  std::vector<Rule> exchange;
  std::vector<Rule> degradation;
  std::vector<Rule> assignment;
  std::vector<Counting> reactions;
  Rule division_condition;
  Rule death;
  Rule swimming;
  Rule tumbling;
  // The rate at which its cells shed particles of each strain.
  std::vector<Rule> shedding;
  // The strain that each change leads to, and its condition where it has one.
  std::vector<std::pair<std::size_t, Rule>> transitions;
  std::vector<std::optional<Draws>> inheritance;
  std::vector<std::optional<Draws>> initial_species;
  std::vector<std::optional<Draws>> initial_properties;
  std::vector<std::vector<std::size_t>> partitions;
  std::vector<std::size_t> shares;
};

// What is known of all cells of a strain, whichever strain their line began in.
struct Range {
  Rational least_radius;
  Rational greatest_radius;
  Values least_property;
  // No cell has more of a property when it first is of the strain.
  Values most;
  // No cell has more of a property.
  Values greatest_property;
  // The lengths at which the cells divide have bounds.
  bool holds_length{true};
};

class Check {
 public:
  Check(const ModelDefinition& definition, const ModelNames& names);

  [[nodiscard]] std::vector<DocumentIssue> issues();

 private:
  // A strain with its names numbered, before assigned species are written out.
  [[nodiscard]] StrainCheck numbered(const StrainRules& rules);
  // Writes the assigned species of a strain out in all its rules. Returns
  // whether that can be done.
  [[nodiscard]] bool settle(StrainCheck& strain);
  void join_lines();

  void check_assignments();
  void check_strain(std::size_t index);
  void check_growth_of_all();
  void check_strains_together();
  void check_device();
  void check_flow();

  void need(bool holds, std::string path, std::string reason) {
    if (!holds) {
      issues_.push_back({.path = std::move(path), .message = std::move(reason)});
    }
  }
  [[nodiscard]] const std::string& name(std::size_t strain) const {
    return definition_->strains[strain].name();
  }
  [[nodiscard]] static std::string path(std::size_t strain, const std::string& member) {
    return ".strains[" + std::to_string(strain) + "]." + member;
  }

  [[nodiscard]] Values dealt(const StrainCheck& strain, const Values& most) const;
  [[nodiscard]] Range founded(std::size_t strain) const;
  void find_ranges();

  // What the rules of a strain can read, where the quantity `absent` is zero.
  // A rate may also read how fast the cell gains biomass.
  [[nodiscard]] Known known(std::size_t strain, std::optional<std::size_t> absent,
                            std::optional<Bound> growth, bool is_rate) const;
  // Whether each cell that grows divides at a drawn length, whose draws have
  // bounds, so that no cell is ever longer than some number. A rule of growth
  // may then read a length and a surface that have a bound.
  [[nodiscard]] bool divides_in_time() const;
  [[nodiscard]] std::optional<Bound> growth_bound(std::size_t strain,
                                                  std::optional<std::size_t> absent);
  [[nodiscard]] Known rules(std::size_t strain) {
    return known(strain, std::nullopt, growth_bound(strain, std::nullopt), false);
  }
  [[nodiscard]] Known rates(std::size_t strain, std::optional<std::size_t> absent = std::nullopt) {
    return known(strain, absent, growth_bound(strain, absent), true);
  }
  [[nodiscard]] bool is_bounded(const Rule& rule, const Known& known) {
    return !rule.has_value() || reader_.bound(*rule, known).has_value();
  }
  [[nodiscard]] bool is_nonnegative(const Rule& rule, const Known& known) {
    if (!rule.has_value()) {
      return true;
    }
    const auto bound = reader_.bound(*rule, known);
    return bound.has_value() && bound->is_nonnegative();
  }

  // A cell of the strain, or of another that its line may have been of or may
  // come to be of.
  template <typename Holds>
  [[nodiscard]] bool some_of_line(std::size_t strain, Holds&& holds) const {
    for (std::size_t other = 0; other < strains_.size(); ++other) {
      if (lines_[other] == lines_[strain] && holds(strains_[other])) {
        return true;
      }
    }
    return false;
  }
  [[nodiscard]] bool sheds(std::size_t strain) const;
  [[nodiscard]] bool multiplies(std::size_t strain, std::size_t species) const;
  [[nodiscard]] bool raises(std::size_t strain, std::size_t property) const;
  [[nodiscard]] bool adds_to_pool(const Counting& reaction, std::size_t property) const;
  [[nodiscard]] bool is_matrix(std::size_t strain) const;

  [[nodiscard]] std::vector<Monomials> productions();
  [[nodiscard]] bool unwinds(std::size_t home, std::size_t strain, std::size_t steps,
                             const std::vector<Claim>& met);

  [[nodiscard]] bool is_supplied() const;
  [[nodiscard]] bool pressures_supply(const std::vector<const ExactPort*>& onto,
                                      const std::vector<const ExactPort*>& others,
                                      const Rational& feed) const;
  [[nodiscard]] Rational least_resistance() const;
  [[nodiscard]] bool feedback_is_covered();

  const ModelDefinition* definition_;
  Quantities quantities_;
  RuleReader reader_;
  std::vector<std::string> strain_names_;
  std::vector<StrainCheck> strains_;
  bool divides_in_time_{false};
  std::vector<Range> ranges_;
  // Strains whose cells may become one another's have the same number.
  std::vector<std::size_t> lines_;
  // Properties that reactions or divisions exchange have the same number.
  std::vector<std::size_t> pools_;
  std::vector<bool> counted_;
  std::optional<FluidRegion> region_;
  std::vector<DocumentIssue> issues_;
};

// Gives everything that is joined to `first` or to `second` one number.
void join(std::vector<std::size_t>& groups, std::size_t first, std::size_t second) {
  std::ranges::replace(groups, groups[first], std::size_t{groups[second]});
}

Check::Check(const ModelDefinition& definition, const ModelNames& names)
    : definition_(&definition),
      quantities_{
          .signals = names.signals, .species = names.species, .properties = names.properties},
      reader_(quantities_),
      region_(FluidRegion::of(definition.environment.device())) {
  for (const auto& strain : definition.strains) {
    strain_names_.push_back(strain.name());
  }
  for (const auto& strain : definition.strains) {
    strains_.push_back(numbered(strain.rules()));
  }
}

StrainCheck Check::numbered(const StrainRules& rules) {
  StrainCheck strain;
  strain.stated = &rules;
  const auto by_name = [](const std::vector<std::string>& names, const auto& entries,
                          auto convert) {
    std::vector<std::optional<decltype(convert(entries.front().second))>> values(names.size());
    for (const auto& [symbol, value] : entries) {
      if constexpr (requires { symbol.name; }) {
        values[index_of(names, symbol.name)] = convert(value);
      } else {
        values[index_of(names, symbol)] = convert(value);
      }
    }
    return values;
  };
  const auto same = [](const Expr& rule) { return rule; };
  strain.growth = rules.growth;
  strain.expression = by_name(quantities_.species, rules.expression, same);
  strain.assignment = by_name(quantities_.species, rules.assignment, same);
  strain.exchange = by_name(quantities_.signals, rules.exchange, same);
  strain.degradation = by_name(quantities_.signals, rules.degradation, same);
  strain.shedding = by_name(strain_names_, rules.shedding, same);
  strain.division_condition = rules.division_condition;
  strain.death = rules.death;
  if (const auto& removal = definition_->environment.removal(); removal.has_value()) {
    strain.death =
        rules.death.has_value() ? Expr::binary(RateOp::maximum, *removal, *rules.death) : *removal;
  }
  strain.swimming = rules.swimming;
  strain.tumbling = rules.tumbling;
  for (const auto& reaction : rules.reactions) {
    Counting counting{.changes = {}, .propensity = reaction.propensity};
    for (const auto& [property, amount] : reaction.changes) {
      auto& change = counting.changes[index_of(quantities_.properties, property.name)];
      change = change + Rational::decimal(amount);
    }
    std::erase_if(counting.changes, [](const auto& change) { return change.second.sign() == 0; });
    strain.reactions.push_back(std::move(counting));
  }
  for (const auto& [target, trigger] : rules.transitions) {
    strain.transitions.emplace_back(index_of(strain_names_, target), trigger.condition);
  }
  strain.inheritance = by_name(quantities_.species, rules.inheritance, draws_of);
  strain.initial_species = by_name(quantities_.species, rules.initial_species, draws_of);
  strain.initial_properties = by_name(quantities_.properties, rules.initial_properties, draws_of);
  const auto numbers = [&](const std::vector<Property>& properties) {
    std::vector<std::size_t> held;
    for (const auto& property : properties) {
      held.push_back(index_of(quantities_.properties, property.name));
    }
    return held;
  };
  for (const auto& group : rules.partitions) {
    strain.partitions.push_back(numbers(group));
  }
  strain.shares = numbers(rules.shares);
  return strain;
}

bool Check::settle(StrainCheck& strain) {
  // An assignment is written out once those that it reads are.
  std::vector<Rule> written(strain.assignment.size());
  std::size_t left = 0;
  for (std::size_t species = 0; species < strain.assignment.size(); ++species) {
    if (strain.assignment[species].has_value()) {
      ++left;
      if (strain.expression[species].has_value()) {
        return false;
      }
    }
  }
  while (left > 0) {
    const auto before = left;
    for (std::size_t species = 0; species < written.size(); ++species) {
      if (!strain.assignment[species].has_value() || written[species].has_value()) {
        continue;
      }
      if (std::ranges::all_of(
              reader_.species_read(*strain.assignment[species]), [&](std::size_t read) {
                return !strain.assignment[read].has_value() || written[read].has_value();
              })) {
        written[species] = reader_.substitute(*strain.assignment[species], written);
        --left;
      }
    }
    if (left == before) {
      return false;
    }
  }

  const auto resolve = [&](Rule& rule) {
    if (rule.has_value()) {
      rule = reader_.substitute(*rule, written);
    }
  };
  for (auto* rule : {&strain.growth, &strain.division_condition, &strain.death, &strain.swimming,
                     &strain.tumbling}) {
    resolve(*rule);
  }
  for (auto* list : {&strain.expression, &strain.exchange, &strain.degradation, &strain.shedding}) {
    std::ranges::for_each(*list, resolve);
  }
  for (auto& reaction : strain.reactions) {
    reaction.propensity = reader_.substitute(reaction.propensity, written);
  }
  for (auto& [target, condition] : strain.transitions) {
    resolve(condition);
  }
  for (std::size_t species = 0; species < written.size(); ++species) {
    if (written[species].has_value()) {
      strain.inheritance[species].reset();
      strain.initial_species[species].reset();
    }
  }
  strain.assignment = std::move(written);
  return true;
}

void Check::join_lines() {
  lines_.resize(strains_.size());
  std::iota(lines_.begin(), lines_.end(), std::size_t{0});
  pools_.resize(quantities_.properties.size());
  std::iota(pools_.begin(), pools_.end(), std::size_t{0});
  counted_.assign(quantities_.properties.size(), false);
  for (std::size_t index = 0; index < strains_.size(); ++index) {
    for (const auto& [target, condition] : strains_[index].transitions) {
      join(lines_, index, target);
    }
    for (const auto& group : strains_[index].partitions) {
      for (const auto property : group) {
        join(pools_, property, group.front());
      }
    }
    for (const auto& reaction : strains_[index].reactions) {
      for (const auto& [property, amount] : reaction.changes) {
        join(pools_, property, reaction.changes.begin()->first);
        counted_[property] = true;
      }
    }
  }
}

// What no descendant has more of, in a line of the strain whose first cell has
// at most `most` of each kind. A daughter may get all copies of a group in one
// kind, and molecules are rounded to a whole number.
Values Check::dealt(const StrainCheck& strain, const Values& most) const {
  auto result = most;
  for (const auto property : strain.shares) {
    if (result[property].has_value()) {
      result[property] = std::max(most[property]->ceil(), Rational(0));
    }
  }
  std::set<std::size_t> done;
  for (const auto& group : strain.partitions) {
    Value all = Rational(0);
    for (const auto property : group) {
      all = all.has_value() && most[property].has_value()
                ? Value(*all + std::max(most[property]->ceil(), Rational(0)))
                : std::nullopt;
    }
    for (const auto property : group) {
      if (done.insert(property).second) {
        result[property] = all;
      }
    }
  }
  return result;
}

Range Check::founded(std::size_t strain) const {
  const auto& rules = *strains_[strain].stated;
  const auto& founders = definition_->founders[strain];
  const auto radius = Rational::decimal(rules.radius);
  Range range{.least_radius = radius,
              .greatest_radius = radius,
              .least_property = {},
              .most = {},
              .greatest_property = {},
              .holds_length = true};
  for (const auto& founder : founders) {
    if (founder.radius > 0.0F) {
      const auto own = Rational::decimal(founder.radius);
      range.least_radius = std::min(range.least_radius, own);
      range.greatest_radius = std::max(range.greatest_radius, own);
    }
  }
  for (std::size_t property = 0; property < quantities_.properties.size(); ++property) {
    const auto drawn = strains_[strain].initial_properties[property].value_or(
        Draws{.least = Rational(0), .greatest = Rational(0)});
    // A particle that another strain sheds states nothing of its own.
    auto least = least_of(Rational(0), drawn.least);
    auto greatest = greatest_of(Rational(0), drawn.greatest);
    for (const auto& founder : founders) {
      const auto own = std::ranges::find(
          founder.properties, quantities_.properties[property],
          [](const auto& entry) -> const std::string& { return entry.first.name; });
      const auto value = own == founder.properties.end()
                             ? drawn
                             : Draws{.least = Rational::decimal(own->second),
                                     .greatest = Rational::decimal(own->second)};
      least = least_of(least, value.least);
      greatest = greatest_of(greatest, value.greatest);
    }
    range.least_property.push_back(std::move(least));
    range.most.push_back(counted_[property] ? std::nullopt : std::move(greatest));
  }
  range.greatest_property = dealt(strains_[strain], range.most);
  if (rules.division_length.has_value()) {
    const auto length = draws_of(*rules.division_length);
    range.holds_length = length.least.has_value() && length.greatest.has_value();
  }
  return range;
}

void Check::find_ranges() {
  std::vector<Range> own;
  for (std::size_t index = 0; index < strains_.size(); ++index) {
    own.push_back(founded(index));
  }
  ranges_ = own;
  for (std::size_t round = 0; round < strains_.size(); ++round) {
    auto next = own;
    for (std::size_t from = 0; from < strains_.size(); ++from) {
      std::set<std::size_t> targets;
      for (const auto& [target, condition] : strains_[from].transitions) {
        targets.insert(target);
      }
      const auto& other = ranges_[from];
      for (const auto target : targets) {
        reader_.spend(1 + quantities_.properties.size());
        auto& range = next[target];
        range.least_radius = std::min(range.least_radius, other.least_radius);
        range.greatest_radius = std::max(range.greatest_radius, other.greatest_radius);
        range.holds_length = range.holds_length && other.holds_length;
        for (std::size_t property = 0; property < range.most.size(); ++property) {
          range.least_property[property] =
              least_of(range.least_property[property], other.least_property[property]);
          range.most[property] =
              greatest_of(range.most[property], other.greatest_property[property]);
        }
      }
    }
    for (std::size_t index = 0; index < strains_.size(); ++index) {
      next[index].greatest_property = dealt(strains_[index], next[index].most);
    }
    ranges_ = std::move(next);
  }
}

Known Check::known(std::size_t strain, std::optional<std::size_t> absent,
                   std::optional<Bound> growth, bool is_rate) const {
  const auto& range = ranges_[strain];
  const auto* quantities = &quantities_;
  const bool pressed = definition_->mechanics.has_value();
  const auto level = [absent](std::size_t quantity) {
    if (absent == quantity) {
      return Bound::constant(0);
    }
    const Monomial own{{quantity, Rational(1)}};
    return Bound{
        .least = Rational(0), .greatest = std::nullopt, .rise = {own}, .fall = {}, .floor = {own}};
  };
  // The volume and the surface of a rod of radius r are more than 6 r^3 and
  // 12 r^2, and at most linear in its length.
  const auto extent = [quantities](bool lessened, const Rational& least) {
    const Monomial length{{quantities->length(), Rational(1)}};
    return Bound{.least = least,
                 .greatest = std::nullopt,
                 .rise = {{}, length},
                 .fall = {},
                 .floor = lessened ? Monomials{} : Monomials{length}};
  };
  const Monomial colony{{quantities_.colony(), Rational(1)}};
  const Bound reach{.least = std::nullopt,
                    .greatest = std::nullopt,
                    .rise = {colony},
                    .fall = {colony},
                    .floor = {}};
  const auto least_volume = Rational(6) * *power(range.least_radius, 3);
  return {
      .signal = [level, quantities](std::size_t index) { return level(quantities->signal(index)); },
      .species = [level,
                  quantities](std::size_t index) { return level(quantities->one_species(index)); },
      .property =
          [&range, quantities](std::size_t index) {
            const Monomial own{{quantities->count(index), Rational(1)}};
            const auto& least = range.least_property[index];
            return Bound{
                .least = least,
                .greatest = range.greatest_property[index],
                .rise = {own},
                .fall = {own},
                .floor = least.has_value() && least->sign() >= 0 ? Monomials{own} : Monomials{}};
          },
      .kept = [reach, &range](const std::string& name) -> std::optional<Bound> {
        if (name == division_length_name && !range.holds_length) {
          return std::nullopt;
        }
        return reach;
      },
      .cell = [=, &range, growth = std::move(growth),
               strains = strain_names_.size()](RateOp terminal) -> std::optional<Bound> {
        switch (terminal) {
          case RateOp::position_x:
          case RateOp::position_y:
          case RateOp::position_z:
            return reach;
          case RateOp::cell_length: {
            const Monomial own{{quantities->length(), Rational(1)}};
            const Bound length{.least = Rational(0),
                               .greatest = std::nullopt,
                               .rise = {own},
                               .fall = {},
                               .floor = {own}};
            return pressed ? length.lessened() : length;
          }
          case RateOp::cell_radius:
            return Bound{.least = range.least_radius,
                         .greatest = range.greatest_radius,
                         .rise = {{}},
                         .fall = {},
                         .floor = {}};
          case RateOp::cell_volume:
            return extent(false, least_volume);
          case RateOp::cell_surface_area:
            return extent(pressed, Rational(12) * range.least_radius * range.least_radius);
          case RateOp::cell_type:
            return Bound{.least = Rational(0),
                         .greatest = Rational(Natural(strains), 1),
                         .rise = {{}},
                         .fall = {},
                         .floor = {}};
          case RateOp::growth_rate:
            return growth;
          default: {
            if (!is_rate || !growth.has_value()) {
              return std::nullopt;
            }
            const auto gain = product(*growth, extent(false, least_volume).tidy()).tidy();
            return pressed ? gain.lessened() : gain;
          }
        }
      },
  };
}

std::optional<Bound> Check::growth_bound(std::size_t strain, std::optional<std::size_t> absent) {
  const auto& growth = strains_[strain].growth;
  if (!growth.has_value()) {
    return Bound::constant(0);
  }
  auto read = known(strain, absent, std::nullopt, false);
  if (divides_in_time_) {
    const auto& radius = ranges_[strain].least_radius;
    read.cell = [whole = std::move(read.cell),
                 area = Rational(12) * radius * radius](RateOp terminal) -> std::optional<Bound> {
      const auto held = [](const Rational& least) {
        return Bound{
            .least = least, .greatest = std::nullopt, .rise = {{}}, .fall = {}, .floor = {}};
      };
      switch (terminal) {
        case RateOp::cell_length:
          return held(Rational(0));
        case RateOp::cell_surface_area:
          return held(area);
        default:
          return whole(terminal);
      }
    };
  }
  return reader_.bound(*growth, read);
}

bool Check::divides_in_time() const {
  return std::ranges::all_of(strains_, [](const StrainCheck& strain) {
    if (const auto& length = strain.stated->division_length; length.has_value()) {
      const auto draws = draws_of(*length);
      return draws.least.has_value() && draws.greatest.has_value();
    }
    return !strain.growth.has_value() && strain.transitions.empty() &&
           !strain.division_condition.has_value();
  });
}

bool Check::sheds(std::size_t strain) const {
  return some_of_line(strain, [](const StrainCheck& one) {
    return std::ranges::any_of(one.shedding, [](const Rule& rate) { return rate.has_value(); });
  });
}

bool Check::multiplies(std::size_t strain, std::size_t species) const {
  return some_of_line(strain, [&](const StrainCheck& one) {
    const auto& factor = one.inheritance[species];
    return factor.has_value() &&
           !(factor->greatest.has_value() && *factor->greatest <= Rational(1));
  });
}

bool Check::adds_to_pool(const Counting& reaction, std::size_t property) const {
  Rational gain;
  for (const auto& [changed, amount] : reaction.changes) {
    if (pools_[changed] == pools_[property]) {
      gain = gain + amount;
    }
  }
  return gain.sign() > 0;
}

bool Check::raises(std::size_t strain, std::size_t property) const {
  return some_of_line(strain, [&](const StrainCheck& one) {
    return std::ranges::any_of(
        one.reactions, [&](const Counting& reaction) { return adds_to_pool(reaction, property); });
  });
}

bool Check::is_matrix(std::size_t strain) const {
  if (sheds(strain)) {
    return false;
  }
  for (std::size_t species = 0; species < quantities_.species.size(); ++species) {
    const auto& initial = strains_[strain].initial_species[species];
    if (multiplies(strain, species) || (initial.has_value() && !initial->greatest.has_value())) {
      return false;
    }
  }
  for (std::size_t property = 0; property < quantities_.properties.size(); ++property) {
    const auto& initial = strains_[strain].initial_properties[property];
    if (raises(strain, property) ||
        (initial.has_value() &&
         !(initial->least.has_value() && initial->least == initial->greatest))) {
      return false;
    }
  }
  return true;
}

void Check::check_assignments() {
  bool settled = true;
  for (std::size_t index = 0; index < strains_.size(); ++index) {
    if (!settle(strains_[index])) {
      settled = false;
      need(false, path(index, "assignment"),
           "strain " + name(index) + ": an assigned species depends on itself");
    }
  }
  if (!settled) {
    return;
  }
  join_lines();
  divides_in_time_ = divides_in_time();
  find_ranges();
  for (std::size_t index = 0; index < strains_.size(); ++index) {
    for (std::size_t species = 0; species < quantities_.species.size(); ++species) {
      need(is_bounded(strains_[index].assignment[species], rules(index)), path(index, "assignment"),
           "strain " + name(index) + ": the value assigned to " + quantities_.species[species] +
               " " + jumps);
    }
  }
  for (std::size_t index = 0; index < strains_.size(); ++index) {
    std::set<std::size_t> targets;
    for (const auto& [target, condition] : strains_[index].transitions) {
      targets.insert(target);
    }
    for (const auto target : targets) {
      for (std::size_t species = 0; species < quantities_.species.size(); ++species) {
        need(!strains_[index].assignment[species].has_value() ||
                 strains_[target].assignment[species].has_value(),
             path(index, "assignment"),
             "strain " + name(index) + " assigns " + quantities_.species[species] + ", and " +
                 name(target) + ", which its cells become, does not");
      }
    }
  }
}

void Check::check_strain(std::size_t index) {
  const auto& strain = strains_[index];
  const auto refuse_unless = [&](bool holds, const std::string& member, const std::string& reason) {
    need(holds, path(index, member), "strain " + name(index) + ": " + reason);
  };
  const auto growth = growth_bound(index, std::nullopt);
  const auto readable = rules(index);
  refuse_unless(growth.has_value() && growth->is_nonnegative(), "growth",
                std::string("growth may be negative, or ") + jumps);
  const auto keeps_level = [&](const Rule& rule, std::size_t quantity, const std::string& member,
                               const std::string& what) {
    refuse_unless(is_bounded(rule, rates(index)), member, what + " " + jumps);
    refuse_unless(is_nonnegative(rule, rates(index, quantity)), member,
                  what + " may be negative where there is none of it left");
  };
  for (std::size_t species = 0; species < strain.expression.size(); ++species) {
    keeps_level(strain.expression[species], quantities_.one_species(species), "expression",
                "the expression of " + quantities_.species[species]);
  }
  for (std::size_t signal = 0; signal < strain.exchange.size(); ++signal) {
    keeps_level(strain.exchange[signal], quantities_.signal(signal), "exchange",
                "the exchange of " + quantities_.signals[signal]);
  }
  for (std::size_t signal = 0; signal < strain.degradation.size(); ++signal) {
    refuse_unless(
        is_nonnegative(strain.degradation[signal], readable), "degradation",
        "the degradation of " + quantities_.signals[signal] + " may be negative, or " + jumps);
  }
  const auto is_sound = [&](const Rule& condition) {
    return !condition.has_value() || reader_.is_sound_condition(*condition, readable);
  };
  std::string unsound;
  if (!is_sound(strain.division_condition)) {
    unsound = "divisionCondition";
  } else if (!is_sound(strain.death)) {
    unsound = "death";
  } else if (!std::ranges::all_of(strain.transitions, is_sound,
                                  &std::pair<std::size_t, Rule>::second)) {
    unsound = "transitions";
  }
  refuse_unless(unsound.empty(), unsound,
                "a condition for division, death, or a change of strain is not built from "
                "comparisons that vary continuously");
  const auto has_nonnegative = [](const std::optional<Draws>& draws) {
    return !draws.has_value() || (draws->least.has_value() && draws->least->sign() >= 0);
  };
  for (std::size_t species = 0; species < strain.initial_species.size(); ++species) {
    const bool starts = has_nonnegative(strain.initial_species[species]);
    refuse_unless(starts && has_nonnegative(strain.inheritance[species]),
                  starts ? "inheritance" : "initialSpecies",
                  quantities_.species[species] +
                      " may start at a negative level, or be inherited by a negative factor");
  }
  if (strain.stated->division_fraction.has_value()) {
    const auto share = draws_of(*strain.stated->division_fraction);
    refuse_unless(share.least.has_value() && share.least->sign() > 0 &&
                      share.greatest.has_value() && *share.greatest < Rational(1),
                  "divisionFraction", "divisionFraction may leave a daughter nothing");
  }
  const bool swims = is_bounded(strain.swimming, readable);
  refuse_unless(swims && is_bounded(strain.tumbling, readable), swims ? "tumbling" : "swimming",
                std::string("swimming or tumbling ") + jumps);
  for (std::size_t item = 0; item < strain.reactions.size(); ++item) {
    refuse_unless(is_bounded(strain.reactions[item].propensity, readable),
                  "reactions[" + std::to_string(item) + "].propensity",
                  "the propensity of reaction " + std::to_string(item) + " " + jumps);
  }
  for (std::size_t matrix = 0; matrix < strain.shedding.size(); ++matrix) {
    refuse_unless(is_bounded(strain.shedding[matrix], readable), "shedding",
                  "the shedding of " + name(matrix) + " " + jumps);
  }
  std::set<std::size_t> dealt_out;
  bool once = true;
  for (const auto& group : strain.partitions) {
    for (const auto property : group) {
      once = dealt_out.insert(property).second && once;
    }
  }
  for (const auto property : strain.shares) {
    once = dealt_out.insert(property).second && once;
  }
  refuse_unless(once, "partitions", "a property is dealt out twice at division");
}

// What the production of each quantity grows with.
std::vector<Monomials> Check::productions() {
  std::vector<Monomials> production(quantities_.size());
  const auto append = [&](std::size_t quantity, const Monomials& list, const Monomial& times = {}) {
    reader_.spend(list.size());
    for (const auto& monomial : list) {
      auto more = monomial + times;
      if (!std::ranges::contains(production[quantity], more)) {
        production[quantity].push_back(std::move(more));
      }
    }
  };
  const auto one = [](std::size_t quantity) { return Monomial{{quantity, Rational(1)}}; };
  const auto biomass = one(quantities_.biomass());

  Monomials spread{{}, one(quantities_.colony())};
  std::vector<Monomials> growths;
  for (std::size_t index = 0; index < strains_.size(); ++index) {
    const auto& strain = strains_[index];
    const auto readable = rates(index);
    const auto rise = [&](const Rule& rule) {
      const auto bound = rule.has_value() ? reader_.bound(*rule, readable) : std::nullopt;
      return bound.has_value() ? bound->rise : Monomials{};
    };
    const auto growth = growth_bound(index, std::nullopt);
    growths.push_back(growth.has_value() ? growth->rise : Monomials{});
    for (const auto total : {quantities_.biomass(), quantities_.colony()}) {
      append(total, growths.back(), biomass);
      for (const auto& shedding : strain.shedding) {
        append(total, rise(shedding), biomass);
      }
    }
    append(quantities_.length(), growths.back(), one(quantities_.length()));
    for (std::size_t signal = 0; signal < strain.exchange.size(); ++signal) {
      append(quantities_.signal(signal), rise(strain.exchange[signal]), biomass);
    }
    for (std::size_t species = 0; species < strain.expression.size(); ++species) {
      append(quantities_.one_species(species), rise(strain.expression[species]));
    }
    for (const auto& reaction : strain.reactions) {
      const auto propensity = rise(reaction.propensity);
      for (std::size_t property = 0; property < pools_.size(); ++property) {
        if (adds_to_pool(reaction, property)) {
          append(quantities_.count(property), propensity);
        }
      }
    }
    if (strain.swimming.has_value()) {
      if (const auto speed = reader_.bound(*strain.swimming, readable); speed.has_value()) {
        spread.insert(spread.end(), speed->rise.begin(), speed->rise.end());
        spread.insert(spread.end(), speed->fall.begin(), speed->fall.end());
      }
    }
  }

  // The cells push each other outward, and where the flow answers them each
  // moves all the others.
  if (definition_->mechanics.has_value()) {
    append(quantities_.colony(), spread);
    if (definition_->flow_resolve_interval != 0 && region_.has_value()) {
      append(quantities_.colony(), spread, biomass);
    }
  }

  // What a term reads besides counts, where it is at most in proportion to
  // them.
  const auto without_counts = [&](const Monomial& term) -> std::optional<Monomial> {
    Monomial uncounted;
    Exponent counts = Rational(0);
    for (const auto& [held, exponent] : term) {
      if (quantities_.is_count(held)) {
        counts = counts.has_value() && exponent.has_value() ? Exponent(*counts + *exponent)
                                                            : std::nullopt;
      } else {
        uncounted.emplace(held, exponent);
      }
    }
    return counts.has_value() && *counts <= Rational(1) ? std::optional(uncounted) : std::nullopt;
  };
  const auto counts = pools_.size();
  std::vector<Monomials> raising;
  for (std::size_t property = 0; property < counts; ++property) {
    raising.push_back(production[quantities_.count(property)]);
  }

  // The counts that come in an order, in which each is made at most in
  // proportion to earlier ones, as proteins are from messages.
  std::vector<bool> in_order(counts, false);
  for (bool found = true; found;) {
    found = false;
    for (std::size_t property = 0; property < counts; ++property) {
      const bool follows = std::ranges::all_of(raising[property], [&](const Monomial& term) {
        reader_.spend(1 + term.size());
        return without_counts(term).has_value() && std::ranges::all_of(term, [&](const auto& read) {
                 return !quantities_.is_count(read.first) ||
                        in_order[read.first - quantities_.count(0)];
               });
      });
      if (follows && !in_order[property]) {
        in_order[property] = true;
        found = true;
      }
    }
  }

  // Divisions add to what may be left more of. Where growth is at most in
  // proportion to counts, a line divides about as often as the counts are
  // added to, so it is growth without the counts, and what adds to them, that
  // are taken times the quantity. Counts that come in an order are left out of
  // what adds to others as well, and what adds to them is taken too.
  const auto divide = [&](std::size_t strain, std::size_t quantity) {
    for (const auto& term : growths[strain]) {
      const auto uncounted = without_counts(term);
      if (!uncounted.has_value()) {
        append(quantity, {term}, one(quantity));
        continue;
      }
      append(quantity, {*uncounted}, one(quantity));
      std::vector<bool> behind(counts, false);
      std::vector<std::size_t> next;
      const auto follow = [&](const Monomial& reader) {
        for (const auto& [held, exponent] : reader) {
          if (quantities_.is_count(held) && !behind[held - quantities_.count(0)]) {
            behind[held - quantities_.count(0)] = true;
            next.push_back(held - quantities_.count(0));
          }
        }
      };
      follow(term);
      while (!next.empty()) {
        const auto property = next.back();
        next.pop_back();
        if (!in_order[property]) {
          append(quantity, raising[property], one(quantity));
          continue;
        }
        for (const auto& adds : raising[property]) {
          append(quantity, {*without_counts(adds)}, one(quantity));
          follow(adds);
        }
      }
    }
  };
  for (std::size_t index = 0; index < strains_.size(); ++index) {
    for (std::size_t species = 0; species < quantities_.species.size(); ++species) {
      if (multiplies(index, species)) {
        divide(index, quantities_.one_species(species));
      }
    }
    for (std::size_t property = 0; property < pools_.size(); ++property) {
      if (raises(index, property)) {
        divide(index, quantities_.count(property));
      }
    }
  }
  return production;
}

// Nothing runs away where every production is at most linear in the quantities
// of its loop: the quantity itself, and all that feed it and are fed by it.
void Check::check_growth_of_all() {
  const auto production = productions();
  const auto size = quantities_.size();
  std::vector<std::set<std::size_t>> feeders(size);
  for (std::size_t quantity = 0; quantity < size; ++quantity) {
    for (const auto& term : production[quantity]) {
      for (const auto& [feeder, exponent] : term) {
        feeders[quantity].insert(feeder);
      }
    }
  }
  std::vector<std::vector<bool>> sources(size, std::vector<bool>(size, false));
  for (std::size_t quantity = 0; quantity < size; ++quantity) {
    std::vector<std::size_t> next{quantity};
    while (!next.empty()) {
      const auto from = next.back();
      next.pop_back();
      reader_.spend(1 + feeders[from].size());
      for (const auto feeder : feeders[from]) {
        if (!sources[quantity][feeder]) {
          sources[quantity][feeder] = true;
          next.push_back(feeder);
        }
      }
    }
  }
  const auto called = [&](std::size_t quantity) -> std::string {
    if (quantity < quantities_.one_species(0)) {
      return "the signal " + quantities_.signals[quantity];
    }
    if (quantity < quantities_.length()) {
      return "the species " + quantities_.species[quantity - quantities_.one_species(0)];
    }
    if (quantities_.is_count(quantity)) {
      return "the count " + quantities_.properties[quantity - quantities_.count(0)];
    }
    return quantity == quantities_.length()    ? "the length of the cells"
           : quantity == quantities_.biomass() ? "the size of the colony"
                                               : "how far the colony reaches";
  };
  for (std::size_t quantity = 0; quantity < size; ++quantity) {
    const bool tame = std::ranges::all_of(production[quantity], [&](const Monomial& term) {
      Exponent power = Rational(0);
      for (const auto& [feeder, exponent] : term) {
        if (feeder == quantity || (sources[quantity][feeder] && sources[feeder][quantity])) {
          power = power.has_value() && exponent.has_value() ? Exponent(*power + *exponent)
                                                            : std::nullopt;
        }
      }
      return power.has_value() && *power <= Rational(1);
    });
    need(tame, "",
         called(quantity) +
             " cannot be shown to stay finite, since it feeds its own increase faster than in "
             "proportion to itself");
  }
}

// Every way back to a strain, by changes on conditions, has two claims along it
// that cannot hold together.
bool Check::unwinds(std::size_t home, std::size_t strain, std::size_t steps,
                    const std::vector<Claim>& met) {
  if (steps == 0) {
    return true;
  }
  return std::ranges::all_of(strains_[strain].transitions, [&](const auto& change) {
    const auto& [target, condition] = change;
    if (!condition.has_value()) {
      return true;
    }
    auto claims = met;
    const auto more = reader_.claims(*condition);
    claims.insert(claims.end(), more.begin(), more.end());
    reader_.spend(claims.size() * claims.size());
    return are_apart(claims) || (target != home && unwinds(home, target, steps - 1, claims));
  });
}

void Check::check_strains_together() {
  bool lineal = true;
  for (std::size_t index = 0; index < strains_.size(); ++index) {
    for (const auto& [target, condition] : strains_[index].transitions) {
      const auto& range = ranges_[index];
      const auto& other = ranges_[target];
      const auto at_most = [](const Value& first, const Value& second) {
        return !second.has_value() || (first.has_value() && *first <= *second);
      };
      const auto at_least = [](const Value& first, const Value& second) {
        return !second.has_value() || (first.has_value() && *second <= *first);
      };
      lineal = lineal && other.least_radius <= range.least_radius &&
               range.greatest_radius <= other.greatest_radius &&
               (!other.holds_length || range.holds_length) &&
               std::ranges::equal(range.least_property, other.least_property, at_least) &&
               std::ranges::equal(range.most, other.most, at_most) &&
               std::ranges::equal(range.greatest_property, other.most, at_most);
    }
  }
  need(lineal, ".strains",
       "a strain that cells may change to is not known to hold what they bring");

  std::vector<std::size_t> all(strains_.size());
  std::iota(all.begin(), all.end(), std::size_t{0});
  need(std::ranges::all_of(
           all, [&](std::size_t home) { return unwinds(home, home, strains_.size(), {}); }),
       ".strains",
       "changes of strain on conditions form a loop, along which no sum of levels has to travel "
       "from one condition to another");

  need(std::ranges::all_of(strains_,
                           [&](const StrainCheck& strain) {
                             return std::ranges::all_of(all, [&](std::size_t matrix) {
                               return !strain.shedding[matrix].has_value() || is_matrix(matrix);
                             });
                           }),
       ".strains",
       "what cells shed may itself shed, multiply, gain molecules, or start with properties drawn "
       "at random");

  const auto& mechanics = definition_->mechanics;
  const auto cohesion = [&](std::size_t strain, std::size_t other) -> std::optional<float> {
    const auto& held = strains_[strain].stated->cohesion;
    const auto entry = std::ranges::find(held, name(other), &std::pair<std::string, float>::first);
    return entry == held.end() ? std::nullopt : std::optional(entry->second);
  };
  for (std::size_t index = 0; index < strains_.size(); ++index) {
    for (std::size_t other = 0; other < strains_.size(); ++other) {
      const auto force = cohesion(index, other);
      need(!force.has_value() || (mechanics.has_value() &&
                                  Rational::decimal(*force) * Rational(10) <
                                      Rational::decimal(mechanics->contact_stiffness) &&
                                  (index == other || !cohesion(other, index).has_value())),
           path(index, "cohesion"),
           "the cohesion of " + name(index) + " with " + name(other) +
               " needs mechanics, a force below a tenth of contactStiffness, and to be stated by "
               "one of the two strains");
    }
  }
  for (std::size_t index = 0; index < strains_.size(); ++index) {
    const auto& stated = *strains_[index].stated;
    need(stated.joint_strength == 0.0F ||
             (mechanics.has_value() && stated.division_axis == DivisionAxis::same &&
              !stated.tumbling.has_value()),
         path(index, "jointStrength"),
         "strain " + name(index) +
             ": jointStrength needs mechanics, a divisionAxis of Same, and no tumbling");
  }
}

void Check::check_device() {
  const auto& environment = definition_->environment;
  const auto& device = environment.device();
  const auto ports = device_ports(device);

  std::vector<float> bores;
  if (const auto* chamber = std::get_if<Chamber>(&device)) {
    for (const auto& sphere : chamber->spheres) {
      if (sphere.allowed_region == ConstraintRegion::inside) {
        bores.push_back(sphere.radius);
      }
    }
    for (const auto& cylinder : chamber->cylinders) {
      if (cylinder.allowed_region == ConstraintRegion::inside) {
        bores.push_back(cylinder.radius);
      }
    }
  } else if (const auto* dish = std::get_if<Dish>(&device)) {
    bores.push_back(dish->radius);
  }
  need(!definition_->mechanics.has_value() ||
           std::ranges::all_of(bores,
                               [&](float bore) {
                                 return std::ranges::all_of(ranges_, [&](const Range& range) {
                                   return range.greatest_radius < Rational::decimal(bore);
                                 });
                               }),
       ".environment.device",
       "a round wall around the cells is no wider than the thickest of them");

  const std::string opening = ".environment.device.ports";
  need(!region_.has_value() || region_->ports_are_apart(), opening,
       "two ports touch, and where their pressures or their media differ, what passes between them "
       "around the edge they share has no bound: leave a gap between them");
  need(std::ranges::none_of(ports,
                            [](const Port& port) { return static_cast<int>(port.side) / 2 == 2; }),
       opening, "a port opens the floor or the ceiling");
  need(ports.empty() ||
           std::ranges::any_of(ports, [](const Port& port) { return !port.speed.has_value(); }),
       opening, "no port holds a pressure");
  const auto rises = [](const std::vector<float>& times) {
    return std::ranges::adjacent_find(times, std::greater_equal<>{}) == times.end();
  };
  const auto& media = environment.media();
  need(std::ranges::all_of(ports, [&](const Port& port) { return rises(port.schedule.times); }) &&
           std::ranges::all_of(media,
                               [&](const auto& entry) { return rises(entry.second.inlet.times); }),
       opening, "the times of a schedule do not rise");
  need(std::ranges::all_of(media,
                           [](const auto& entry) {
                             const auto& inlet = entry.second.inlet;
                             return inlet.initial >= 0.0F &&
                                    std::ranges::all_of(inlet.values,
                                                        [](float value) { return value >= 0.0F; });
                           }),
       opening, "a medium comes in at a negative concentration");
}

// The least that resists the fluid, for each unit of its speed.
Rational Check::least_resistance() const {
  const auto& environment = definition_->environment;
  const auto viscosity = Rational::decimal(environment.fluid().viscosity) /
                         Rational(static_cast<int>(seconds_per(definition_->time_unit)));
  const auto* layout = std::get_if<Layout>(&environment.device());
  if (layout != nullptr && layout->resolved_flow) {
    const auto twice = Rational(2) * region_->size(2);
    return viscosity / (twice * twice);
  }
  return Rational(12) * viscosity / (region_->depth() * region_->depth());
}

// Whether the pressures of the ports draw no more than the feed brings, because
// of a slab of the device between the ports onto the reservoir and all others.
bool Check::pressures_supply(const std::vector<const ExactPort*>& onto,
                             const std::vector<const ExactPort*>& others,
                             const Rational& feed) const {
  const auto states_one = [](const std::vector<const ExactPort*>& group) {
    return std::ranges::all_of(group, [&](const ExactPort* port) {
      return !port->states_speed && port->value == group.front()->value;
    });
  };
  if (definition_->flow_resolve_interval != 0 || others.empty() || !states_one(onto) ||
      !states_one(others)) {
    return false;
  }
  Rational difference;
  for (const auto& value : onto.front()->value.values) {
    for (const auto& other : others.front()->value.values) {
      difference = std::max(difference, value - other);
    }
  }
  const auto resistance = least_resistance();
  const auto holds_back = [&](std::size_t axis, const std::vector<const ExactPort*>& first,
                              const std::vector<const ExactPort*>& second) {
    auto start = first.front()->opening[axis].second;
    auto end = second.front()->opening[axis].first;
    for (const auto* port : first) {
      start = std::max(start, port->opening[axis].second);
    }
    for (const auto* port : second) {
      end = std::min(end, port->opening[axis].first);
    }
    return start < end && difference * region_->size(axis == 0 ? 1 : 0) * region_->depth() /
                                  (resistance * (end - start)) <=
                              feed;
  };
  return holds_back(0, onto, others) || holds_back(0, others, onto) ||
         holds_back(1, onto, others) || holds_back(1, others, onto);
}

// No reservoir is ever overdrawn. What its ports draw is what enters by them,
// and also what leaves by all the others.
bool Check::is_supplied() const {
  if (!region_.has_value()) {
    return true;
  }
  return std::ranges::all_of(
      definition_->environment.reservoirs(), [&](const Reservoir& reservoir) {
        std::vector<const ExactPort*> onto;
        std::vector<const ExactPort*> others;
        for (const auto& port : region_->ports()) {
          (port.stated->reservoir == reservoir.name ? onto : others).push_back(&port);
        }
        if (onto.empty()) {
          return true;
        }
        const auto feed = Rational::decimal(reservoir.feed_flow);
        // The most that ports carry which all state their speeds.
        const auto carried = [&](const std::vector<const ExactPort*>& group, int sign) -> Value {
          Rational sum;
          for (const auto* port : group) {
            if (!port->states_speed) {
              return std::nullopt;
            }
            Rational most;
            for (const auto& value : port->value.values) {
              most = std::max(most, Rational(sign) * value);
            }
            sum = sum + most * region_->open_area(*port);
          }
          return sum;
        };
        auto drawn = carried(onto, 1);
        if (!drawn.has_value()) {
          drawn = carried(others, -1);
        }
        return drawn.has_value() ? *drawn <= feed : pressures_supply(onto, others, feed);
      });
}

// Cells that push the fluid may turn a flow between two pressures around. That
// changes the media that enter at a bounded rate where the push follows from
// the places of the cells, and not where a signal tells how fast they swim.
bool Check::feedback_is_covered() {
  if (definition_->flow_resolve_interval == 0) {
    return true;
  }
  const auto keeps_media = [&](const ExactPort& port) {
    return port.stated->reservoir.has_value() ||
           std::ranges::all_of(definition_->environment.media(), [&](const auto& entry) {
             const auto& [signal, medium] = entry;
             return std::ranges::contains(port.stated->media, signal.name,
                                          [](const auto& stated) { return stated.first.name; }) ||
                    (medium.inlet.initial == medium.outlet &&
                     std::ranges::all_of(medium.inlet.values,
                                         [&](float value) { return value == medium.outlet; }));
           });
  };
  std::vector<const ExactPort*> pressures;
  if (region_.has_value()) {
    for (const auto& port : region_->ports()) {
      if (!port.states_speed) {
        pressures.push_back(&port);
      }
    }
  }
  return pressures.size() == 1 ||
         std::ranges::all_of(pressures,
                             [&](const ExactPort* port) { return keeps_media(*port); }) ||
         std::ranges::none_of(strains_, [&](const StrainCheck& strain) {
           return strain.swimming.has_value() && reader_.follows_signals(*strain.swimming);
         });
}

void Check::check_flow() {
  const auto& environment = definition_->environment;
  const auto& adhesion = environment.surface().adhesion;
  need(adhesion.strength == 0.0F || (definition_->mechanics.has_value() && adhesion.reach > 0.0F),
       ".environment.surface.adhesion",
       "the adhesion of cells to surfaces needs mechanics, and a reach above zero, over which the "
       "rate at which links bind falls");
  need(is_supplied(), ".environment.reservoirs",
       "the ports may draw more from a reservoir than they return and its feed replaces, or "
       "neither their speeds nor their pressures tell how much");
  const auto ports = device_ports(environment.device());
  need(region_.has_value() || std::holds_alternative<Dish>(environment.device()) ||
           (environment.media().empty() && ports.empty()),
       ".environment.device", "signals or ports have no lattice to live on");
  need(definition_->flow_resolve_interval == 0 ||
           (definition_->mechanics.has_value() && region_.has_value() && !ports.empty()),
       ".numerics.flow.resolveInterval",
       "a flow that is solved again as the cells move needs mechanics, and ports that drive it");
  need(!region_.has_value() || region_->has_depth(), ".environment.device",
       "walls that block signals in a Chamber with ports do not hang from its ceiling, so the "
       "fluid has no one depth over the floor for a flow to go by");
  need(!region_.has_value() || region_->has_ways(), ".environment.device",
       "walls that block signals inside the lattice of a Chamber with ports, where no way is found "
       "from a port that states a speed to one that holds a pressure");
  need(feedback_is_covered(), ".numerics.flow.resolveInterval",
       "a flow that is solved again as the cells move, where cells that swim by a signal may turn "
       "the flow between two pressures around, and with it the media that enter");
}

std::vector<DocumentIssue> Check::issues() {
  check_assignments();
  if (ranges_.size() != strains_.size()) {
    return std::move(issues_);
  }
  if (!region_.has_value() && std::holds_alternative<Layout>(definition_->environment.device())) {
    need(false, ".environment.device",
         "a box of the Layout does not stand on the floor within the window, its walls have no "
         "thickness, a port of it does not open onto fluid, or a port of a Chamber states a span");
    return std::move(issues_);
  }
  for (std::size_t index = 0; index < strains_.size(); ++index) {
    check_strain(index);
  }
  check_growth_of_all();
  check_device();
  check_strains_together();
  check_flow();
  return std::move(issues_);
}

}  // namespace

std::vector<DocumentIssue> ill_posed(const ModelDefinition& definition, const ModelNames& names,
                                     bool experimental_cell_adhesion, bool experimental_eps) {
  if (!experimental_eps) {
    for (const auto& [signal, medium] : definition.environment.media()) {
      if (signal.coating)
        return {{.path = ".environment.media",
                 .message = "EPS is outside the current proof of well-posedness"}};
    }
  }
  if (!experimental_cell_adhesion) {
    for (std::size_t i = 0; i < definition.strains.size(); ++i) {
      if (std::ranges::any_of(definition.strains[i].rules().expression, [](const auto& entry) {
            return entry.first.cell_adhesion.has_value();
          })) {
        return {
            {.path = strain_path(i, "cellAdhesion"),
             .message =
                 "protein-mediated cell adhesion is outside the current proof of well-posedness"}};
      }
    }
  }
  try {
    return Check(definition, names).issues();
  } catch (const CheckLimitError& error) {
    return {
        {.path = {},
         .message = std::string("the model cannot be shown to be well posed: ") + error.what()}};
  }
}

}  // namespace microsimulator::detail
