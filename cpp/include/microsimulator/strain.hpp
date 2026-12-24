#pragma once

#include <cstdint>
#include <initializer_list>
#include <limits>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "microsimulator/expression.hpp"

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
  // The least and the greatest value a draw can take.
  [[nodiscard]] float least() const noexcept;
  [[nodiscard]] float greatest() const noexcept;
};

// Evenly between `lower` and `upper`.
[[nodiscard]] Distribution uniform(float lower, float upper);
// Normally about `mean` with the given standard deviation.
[[nodiscard]] Distribution normal(float mean, float deviation);
// A factor drawn evenly between `lower` and `upper`, for a daughter's share
// of something its parent held.
[[nodiscard]] Distribution noisy(float lower, float upper);

// Throws ModelError unless every draw of a division's fraction lies strictly
// between zero and one.
void validate_division_fraction(const Distribution& fraction);

// The small random turn a daughter's axis takes at division.
enum class Jitter : std::uint8_t {
  none,
  // In the x/y plane.
  xy,
  // In all three directions.
  xyz,
};

// Which way a daughter's axis points, before the jitter turns it. A new axis
// is drawn for each daughter, in the x/y plane where the jitter is and in all
// three directions otherwise.
enum class DivisionAxis : std::uint8_t {
  // Along the parent's.
  same,
  // Across the parent's.
  across,
  // Any way.
  any,
};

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

// How far apart two cells can be and still act on each other by contact,
// where a model does not say.
inline constexpr float contact_reach = 0.1F;

// What makes a cell of one strain become a cell of another.
struct Trigger {
  // Each neighbor whose strain is one of these adds to the rate at which a
  // cell changes. It adds `rate` where the two touch or overlap, and less in
  // proportion as the gap between them widens, to nothing at `reach`.
  std::vector<std::string> neighbors;
  float rate{0.0F};
  float reach{contact_reach};
  // A cell changes when this is not zero.
  std::optional<Expr> condition;
};

[[nodiscard]] Trigger on_contact_with(std::initializer_list<Strain> neighbors, float rate,
                                      float reach = contact_reach);
[[nodiscard]] Trigger on_contact_with(std::vector<std::string> neighbors, float rate,
                                      float reach = contact_reach);
[[nodiscard]] Trigger when(Expr condition);

// A reaction among molecules that a cell holds in whole numbers.
struct Reaction {
  // What one occurrence adds to each property that counts a kind.
  std::vector<std::pair<Property, float>> changes;
  // The probability per unit time that it happens next.
  Expr propensity{0.0F};
};

// What a strain is declared to do. A `Strain` builds one.
struct StrainRules {
  std::string name;
  float radius{0.5F};
  std::optional<Expr> growth;
  // The speed at which a cell swims along its axis, and the rate at which it
  // tumbles to a new direction, drawn in the x/y plane or from all.
  std::optional<Expr> swimming;
  std::optional<Expr> tumbling;
  bool tumbles_in_plane{false};
  std::vector<std::pair<Species, Expr>> expression;
  // Amount per unit time each cell adds to a signal; uptake is negative.
  std::vector<std::pair<Signal, Expr>> exchange;
  // The rate at which a cell's biomass removes a signal, per unit of the
  // signal, where the biomass is.
  std::vector<std::pair<Signal, Expr>> degradation;
  // A species a rule sets outright, after every step.
  std::vector<std::pair<Species, Expr>> assignment;

  // Reactions that happen one at a time and at random among the counts a cell
  // holds.
  std::vector<Reaction> reactions;

  // A cell divides when it is longer than the length drawn for it, or when
  // the condition is not zero. With `adds_length` the drawn length is what
  // the cell grows by after its birth.
  std::optional<Distribution> division_length;
  bool adds_length{false};
  std::optional<Expr> division_condition;
  // The share of the centerline a division leaves that goes to the daughter
  // at the parent's lower end, drawn afresh at every division. Without one
  // the daughters are equal.
  std::optional<Distribution> division_fraction;
  Jitter jitter{Jitter::xy};
  DivisionAxis division_axis{DivisionAxis::same};
  // Each daughter takes the parent's level of a species times a draw.
  std::vector<std::pair<Species, Distribution>> inheritance;
  // Counts that are doubled and dealt between the daughters, each daughter
  // keeping as many in all as the parent had.
  std::vector<std::vector<Property>> partitions;
  // Counts whose molecules each go to one of the daughters at random, to
  // either with the probability of its share of the biomass.
  std::vector<Property> shares;

  // A fixed founder is attached at one place along its length, drawn evenly.
  // When a fixed cell divides, the daughter on that place's side of the split
  // stays fixed and the other is released.
  bool anchors{false};

  // The most that a cell pulls, in pN, at a touching cell of each strain named
  // here to stay together with it. The other cell pulls back as hard.
  std::vector<std::pair<std::string, float>> cohesion;
  // The most, in pN, that the joint between two daughters carries. Zero parts
  // them at division.
  float joint_strength{0.0F};

  // How fast a signal diffuses inside a cell, as a share of its diffusivity in
  // the medium. One leaves diffusion as it is.
  float diffusion_inside{1.0F};

  // Strains whose cells are particles of matrix that a cell sheds, and the rate
  // at which it sheds each, per unit time, as a fraction of its biomass.
  std::vector<std::pair<std::string, Expr>> shedding;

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

  // The rate, per unit time, at which a cell's biomass grows as a fraction of
  // itself. A cell keeps its radius and lengthens.
  Strain& grows(Expr rate);
  // Swims along its axis at this speed, in length per unit time, through fluid
  // that nothing else disturbs. A cell swims by a thrust, so friction and
  // neighbors slow it and a wall can stop it.
  Strain& swims(Expr speed);
  // Turns at once to a direction drawn from all directions alike, at this
  // rate per unit time. A negative rate is none.
  Strain& tumbles(Expr rate);
  // Tumbles to a direction drawn in the x/y plane.
  Strain& tumbles_in_plane(Expr rate);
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

  // A reaction among molecules that a cell holds in whole numbers: what one
  // occurrence adds to each count, and its propensity, the probability per
  // unit time that it happens next. Reactions happen one at a time, at random.
  // One that would take a count below zero does not happen. Two molecules of
  // one kind meet in n (n - 1) / 2 ways, and the propensity of a reaction
  // between them has to say so.
  Strain& reacts(std::vector<std::pair<Property, float>> changes, Expr propensity);

  // Divides in two on reaching a length drawn afresh for every cell. The
  // daughters are equal unless `splitting_at` says otherwise.
  Strain& divides_at(Distribution length, Jitter jitter = Jitter::xy);
  // Divides after growing by a length drawn afresh for every cell.
  Strain& divides_after_adding(Distribution length, Jitter jitter = Jitter::xy);
  // Divides when the condition is not zero.
  Strain& divides_when(Expr condition, Jitter jitter = Jitter::xy);
  // Divides unevenly: the daughter at the parent's lower end takes a share,
  // drawn afresh at every division, of the centerline the division leaves,
  // and the other daughter takes the rest. Every draw has to lie strictly
  // between zero and one, so a normal draw needs bounds.
  Strain& splitting_at(Distribution fraction);
  // Gives each daughter a new axis, as a coccus divides in a new plane.
  Strain& reorienting(DivisionAxis axis);
  // Each daughter's level of these species is the parent's times a draw.
  Strain& inheriting(std::initializer_list<Species> species, Distribution factor);
  // Treats these properties as whole counts of things a cell copies before
  // it divides: each is doubled and the copies are dealt at random, so that
  // each daughter holds as many in all as its parent did.
  Strain& partitioning(std::initializer_list<Property> counts);
  // Shares these counts out: each molecule goes to one daughter or the other
  // at random, with the probability of that daughter's share of the biomass.
  Strain& sharing(const std::vector<Property>& counts);

  // A fixed lineage stays where it is attached: at one place along its
  // founder, drawn evenly over the founder's length. At each division the
  // daughter on that place's side of the split stays fixed and the other is
  // released into the medium. Without this both daughters of a fixed cell are fixed.
  Strain& anchoring();

  // Holds on to the cells of a strain that it touches, as through the polymers
  // on their surfaces: it takes a pull of more than `force`, in pN, to part
  // two of them. A strain may hold on to its own kind. Either strain of a pair
  // states the force for both.
  Strain& sticks_to(const Strain& other, float force);

  // Grows as a chain: the daughters of a division stay joined end to end,
  // until something pulls them apart with `strength`, in pN. A chain bends at
  // its joints, where the caps of its cells press on each other.
  Strain& chains(float strength);

  // Slows the diffusion of every signal where the cells are, as the signal has
  // to go around them or through them. Inside a cell it diffuses at the share
  // `inside` of its diffusivity in the medium, from zero, which nothing enters,
  // to one.
  Strain& slows_diffusion(float inside);

  // Sheds matrix, as a biofilm's cells shed the polymers they live in: round
  // particles that are cells of the strain `matrix` and start where they touch
  // the cell, anywhere on its surface. The rate is the biomass of matrix per
  // unit time as a fraction of the cell's own. It takes nothing from the
  // cell, whose rate of growth has to leave out what goes into the matrix.
  Strain& sheds(const Strain& matrix, Expr rate);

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
