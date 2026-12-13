#pragma once

#include <cstdint>
#include <initializer_list>
#include <limits>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "microsimulator/expression.hpp"
#include "microsimulator/types.hpp"

namespace microsimulator {

// A random quantity a model draws, such as the length a cell divides at.
struct Distribution {
  enum class Kind : std::uint8_t { constant, uniform, normal };

  Kind kind{Kind::constant};
  // The value of a constant, the lower bound of a uniform draw, or the mean
  // of a normal draw.
  float first{0.0F};
  // The upper bound of a uniform draw or the deviation of a normal draw.
  float second{0.0F};
  // A draw outside these bounds takes the bound.
  float minimum{-std::numeric_limits<float>::infinity()};
  float maximum{std::numeric_limits<float>::infinity()};

  Distribution() = default;
  Distribution(float constant)  // NOLINT(google-explicit-constructor)
      : first(constant) {
  }
  Distribution(Kind kind, float first, float second) : kind(kind), first(first), second(second) {
  }

  [[nodiscard]] Distribution at_least(float bound) const;
  [[nodiscard]] Distribution at_most(float bound) const;
  // Throws ModelError unless the parameters are finite and ordered.
  void validate() const;
};

// Evenly between `lower` and `upper`.
[[nodiscard]] Distribution uniform(float lower, float upper);
// Normally about `mean` with the given standard deviation.
[[nodiscard]] Distribution normal(float mean, float deviation);
// A factor drawn evenly between `lower` and `upper`, for a daughter's share
// of something its parent held.
[[nodiscard]] Distribution noisy(float lower, float upper);

// The small random turn a daughter's axis takes at division.
enum class Jitter : std::uint8_t {
  none,
  // In the x/y plane.
  xy,
  // In all three directions.
  xyz,
};

// A daughter draws one angle in radians. Planar keeps the component along
// the axis. Isotropic draws an independent azimuth about the parent.
struct DivisionOrientation {
  enum class Kind : std::uint8_t { exact, planar, isotropic };
  Kind kind{Kind::exact};
  Distribution angle{};
  Vec3 axis{};
  void validate() const;
};

[[nodiscard]] DivisionOrientation exact_orientation();
[[nodiscard]] DivisionOrientation planar_turn(Distribution angle, Vec3 axis);
[[nodiscard]] DivisionOrientation isotropic_turn(Distribution angle);

struct MonodParameters {
  // The rate where the signal is plentiful.
  float rate{1.0F};
  // The concentration at which the rate is half of that.
  float half{1.0F};
};

// Growth limited by a nutrient: rate * s / (half + s) for concentration s,
// taken as zero where the signal is negative.
[[nodiscard]] Expr monod(const Signal& signal, MonodParameters parameters = {});

// The amount of a nutrient a cell takes up to grow: its increase in volume
// over the step divided by the yield.
[[nodiscard]] Expr growth_yield(float yield);

class Strain;

// What makes a cell of one strain become a cell of another.
struct Trigger {
  // A cell changes with this probability, per step, for each neighbor it
  // touches whose strain is one of these.
  std::vector<std::string> neighbors;
  float probability{0.0F};
  // A cell changes when this is not zero.
  std::optional<Expr> condition;
};

[[nodiscard]] Trigger on_contact_with(std::initializer_list<Strain> neighbors, float probability);
[[nodiscard]] Trigger on_contact_with(std::vector<std::string> neighbors, float probability);
[[nodiscard]] Trigger when(Expr condition);

// What a strain is declared to do. A `Strain` builds one.
struct StrainRules {
  std::string name;
  float radius{0.5F};
  std::optional<Expr> growth;
  std::vector<std::pair<Species, Expr>> expression;
  // Amount per unit time each cell adds to a signal; uptake is negative.
  std::vector<std::pair<Signal, Expr>> exchange;
  // The rate at which a cell's biomass removes a signal, per unit of the
  // signal, where the biomass is.
  std::vector<std::pair<Signal, Expr>> degradation;
  // A species a rule sets outright, after every step.
  std::vector<std::pair<Species, Expr>> assignment;

  // A cell divides when it is longer than the length drawn for it, or when
  // the condition is not zero. With `adds_length` the drawn length is what
  // the cell grows by after its birth.
  std::optional<Distribution> division_length;
  bool adds_length{false};
  std::optional<Expr> division_condition;
  // Omission inherits the model rule. Explicit Jitter::none overrides it.
  std::optional<Jitter> jitter;
  std::optional<DivisionOrientation> division_orientation;
  // Each daughter takes the parent's level of a species times a draw.
  std::vector<std::pair<Species, Distribution>> inheritance;
  // Counts that are doubled and dealt between the daughters, each daughter
  // keeping as many in all as the parent had.
  std::vector<std::vector<Property>> partitions;

  // When a fixed cell divides, the daughter nearer the place its lineage was
  // first fixed stays fixed and the other is released.
  bool anchors{false};

  std::optional<Expr> death;
  std::vector<std::pair<std::string, Trigger>> transitions;
  // The level of a species in a founder that states none.
  std::vector<std::pair<Species, Distribution>> initial_species;
  std::vector<std::pair<Property, Distribution>> initial_properties;
};

// A kind of cell and what it does. Each verb adds one thing and returns the
// strain, so a strain reads as a sentence:
//
//   auto ecoli = Strain{"E. coli"}
//       .grows(monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
//       .consumes(nutrient, growth_yield(0.5F))
//       .divides_at(uniform(3.2F, 3.8F));
//
// A strain is a value. Naming one in another strain's rule refers to it by
// its name, so two strains can each mention the other.
class Strain {
 public:
  explicit Strain(std::string name);

  // The elongation rate of a cell, per unit time, as a fraction of its length.
  Strain& grows(Expr rate);
  // The rate of change of an intracellular concentration. Growth dilutes the
  // concentration besides.
  Strain& expresses(const Species& species, Expr rate);
  // Amount per unit time each cell releases into the medium around it.
  Strain& secretes(const Signal& signal, Expr rate);
  // Amount per unit time each cell takes up from the medium around it.
  Strain& consumes(const Signal& signal, Expr rate);
  // First-order removal of a signal by the cells: the rate, per unit time and
  // per unit of the signal, that a cell's biomass gives the medium it sits in.
  Strain& degrades(const Signal& signal, Expr rate);
  // Holds a species at a value in place of a rate.
  Strain& reports(const Species& species, Expr value);

  Strain& division_orientation(DivisionOrientation orientation);

  // Divides in two equal daughters on reaching a length drawn afresh for
  // every cell.
  Strain& divides_at(Distribution length, std::optional<Jitter> jitter = std::nullopt);
  // Divides after growing by a length drawn afresh for every cell.
  Strain& divides_after_adding(Distribution length, std::optional<Jitter> jitter = std::nullopt);
  // Divides when the condition is not zero.
  Strain& divides_when(Expr condition, std::optional<Jitter> jitter = std::nullopt);
  // Each daughter's level of these species is the parent's times a draw.
  Strain& inheriting(std::initializer_list<Species> species, Distribution factor);
  // Treats these properties as whole counts of things a cell copies before
  // it divides: each is doubled and the copies are dealt at random, so that
  // each daughter holds as many in all as its parent did.
  Strain& partitioning(std::initializer_list<Property> counts);

  // A fixed cell stays where it was first fixed through its divisions: the
  // daughter nearer that place stays fixed and the other is released into
  // the medium. Without this both daughters of a fixed cell are fixed.
  Strain& anchoring();

  // A cell for which the condition is not zero leaves the model.
  Strain& dies_when(Expr condition);
  // A cell becomes a cell of another strain.
  Strain& becomes(const Strain& other, Trigger trigger);

  // The radius of a founder that states none.
  Strain& with_radius(float radius);
  // What a founder that states none starts with.
  Strain& starting_with(const Species& species, Distribution level);
  Strain& starting_with(const Property& property, Distribution value);

  [[nodiscard]] const std::string& name() const noexcept {
    return rules_.name;
  }
  [[nodiscard]] const StrainRules& rules() const noexcept {
    return rules_;
  }
  [[nodiscard]] static Strain from_rules(StrainRules rules);

 private:
  StrainRules rules_;
};

}  // namespace microsimulator
