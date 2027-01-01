#pragma once

#include <concepts>
#include <cstdint>
#include <memory>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#include "microsimulator/contact_dynamics.hpp"
#include "microsimulator/json.hpp"
#include "microsimulator/rate_plan.hpp"

namespace microsimulator {

// Raised when a model is declared in a way that cannot run. The message names
// what the model's author wrote: the strain, the rule, and the symbol.
class ModelError : public std::invalid_argument {
 public:
  using std::invalid_argument::invalid_argument;
  ModelError(const std::string& message, std::string path)
      : std::invalid_argument(message), path_(std::move(path)) {
  }

  // The member of a model document's spec the error is about, as a path from
  // the spec such as ".strains[0].growth". Empty when the error names none.
  [[nodiscard]] const std::string& path() const noexcept {
    return path_;
  }

 private:
  std::string path_;
};

enum class MatrixPartners { same_coating, any_cell };

struct Adsorption {
  float binding_rate{};
  float release_rate{};
  float saturation_density{1};
  bool operator==(const Adsorption&) const = default;
};

struct Signal;

// A homophilic protein. The model supplies the seed for the link draws.
struct CellAdhesion {
  float half_density{};
  float binding_rate{};
  float strength{};
  float basal_rate{};
  float stiffness{Adhesion{}.stiffness};
  float reach{Adhesion{}.reach};
  float unbinding_rate{};
  float force_scale{};
  std::uint32_t sites{1};

  [[nodiscard]] Adhesion links() const {
    return {.strength = strength,
            .stiffness = stiffness,
            .reach = reach,
            .binding_rate = binding_rate,
            .unbinding_rate = unbinding_rate,
            .force_scale = force_scale,
            .sites = sites};
  }
  [[nodiscard]] bool operator==(const CellAdhesion&) const = default;
};

// A chemical inside each cell, held as a concentration that growth dilutes.
struct Species {
  std::string name;
  std::optional<CellAdhesion> cell_adhesion{};

  [[nodiscard]] Species with_cell_adhesion(CellAdhesion rule) const {
    return {name, rule};
  }
};

// A number each cell carries that only the model's rules change. A daughter
// inherits it, and growth does not dilute it.
struct Property {
  std::string name;
};

// Something a cell knows about itself. The values in `cell` name them.
struct CellTerminal {
  RateOp operation{RateOp::constant};
};

namespace cell {
inline constexpr CellTerminal x{RateOp::position_x};
inline constexpr CellTerminal y{RateOp::position_y};
inline constexpr CellTerminal z{RateOp::position_z};
// The length of the cell's centerline, between the centers of its two caps.
inline constexpr CellTerminal length{RateOp::cell_length};
inline constexpr CellTerminal radius{RateOp::cell_radius};
inline constexpr CellTerminal growth_rate{RateOp::growth_rate};
// The index of the cell's strain among the strains of its model.
inline constexpr CellTerminal type{RateOp::cell_type};
// The cell's biomass volume, pi * r^2 * (length + 2 * r).
inline constexpr CellTerminal volume{RateOp::cell_volume};
inline constexpr CellTerminal surface_area{RateOp::cell_surface_area};
// The increase of the cell's volume over the step, per unit time. It exists
// only inside a step, so rates may read it and rules decided before a step
// may not.
inline constexpr CellTerminal volume_change_rate{RateOp::cell_volume_change_rate};
}  // namespace cell

namespace detail {
struct ExprNode;
}

// An arithmetic expression over a cell and its surroundings.
//
// An expression is an immutable value. It is built from numbers, symbols, and
// the terminals of `cell` with ordinary operators and the functions declared
// below, and it is evaluated for every cell by the backend a model runs on.
// A comparison yields one where it holds and zero where it does not.
class Expr {
 public:
  // A constant. Throws ModelError unless the value is finite and within
  // single precision.
  template <typename Number>
    requires std::is_arithmetic_v<Number>
  Expr(Number value)  // NOLINT(google-explicit-constructor)
      : Expr(constant(static_cast<double>(value))) {
  }
  Expr(const Signal& signal);      // NOLINT(google-explicit-constructor)
  Expr(const Species& species);    // NOLINT(google-explicit-constructor)
  Expr(const Property& property);  // NOLINT(google-explicit-constructor)
  Expr(CellTerminal terminal);     // NOLINT(google-explicit-constructor)

  [[nodiscard]] static Expr constant(double value);
  [[nodiscard]] static Expr unary(RateOp operation, Expr operand);
  [[nodiscard]] static Expr binary(RateOp operation, Expr first, Expr second);
  [[nodiscard]] static Expr select(Expr condition, Expr when_true, Expr when_false);

  [[nodiscard]] RateOp operation() const noexcept;
  // The value of a constant.
  [[nodiscard]] float value() const noexcept;
  // The name of the signal, species, or property a symbol reads.
  [[nodiscard]] const std::string& symbol() const noexcept;
  [[nodiscard]] std::span<const Expr> operands() const noexcept;
  // Whether this is the same expression object as another, which a compiler
  // uses to emit a shared subexpression once.
  [[nodiscard]] const void* identity() const noexcept;

 private:
  explicit Expr(std::shared_ptr<const detail::ExprNode> node);

  std::shared_ptr<const detail::ExprNode> node_;
};

// The local signal in this expression represents mobile polymer chains in µM.
struct RelativeViscosity {
  Expr ratio;
  bool operator==(const RelativeViscosity& other) const;
};

struct Aggregation {
  float shedding_thickness{}, shedding_fraction{};
  std::optional<Adsorption> adsorption{};
  bool operator==(const Aggregation&) const = default;
};

struct Coating {
  float density{}, half_density{}, decay_rate{};
  Adsorption adsorption;
  float viscosity_coefficient{};
  std::optional<RelativeViscosity> relative_viscosity;
  std::optional<Adsorption> wall_adsorption;
  std::optional<Adhesion> wall, cell;
  MatrixPartners partners{MatrixPartners::same_coating};
  bool coating_reach{};
  float deposition_rate{};
  std::optional<Aggregation> aggregation;
  bool operator==(const Coating&) const = default;
};

// A dissolved chemical carried by the medium around the cells.
struct Signal {
  std::string name;
  std::optional<Coating> coating{};

  [[nodiscard]] Signal with_coating(float density, float half_density, float decay_rate,
                                    Adsorption adsorption) const {
    Signal copy = *this;
    auto& material = copy.coating ? *copy.coating : copy.coating.emplace();
    material.density = density;
    material.half_density = half_density;
    material.decay_rate = decay_rate;
    material.adsorption = adsorption;
    return copy;
  }
  [[nodiscard]] Signal with_viscosity(float coefficient) const {
    Signal copy = *this;
    copy.material().relative_viscosity.reset();
    copy.material().viscosity_coefficient = coefficient;
    return copy;
  }
  [[nodiscard]] Signal with_relative_viscosity(Expr ratio) const {
    Signal copy = *this;
    copy.material().viscosity_coefficient = 0;
    copy.material().relative_viscosity = RelativeViscosity{std::move(ratio)};
    return copy;
  }
  [[nodiscard]] Signal with_coating_reach() const {
    Signal copy = *this;
    copy.material().coating_reach = true;
    return copy;
  }
  [[nodiscard]] Signal with_aggregation(float shedding_thickness, float shedding_fraction,
                                        std::optional<Adsorption> adsorption = {}) const {
    Signal copy = *this;
    copy.material().aggregation = Aggregation{shedding_thickness, shedding_fraction, adsorption};
    return copy;
  }
  [[nodiscard]] Signal with_wall_adhesion(Adhesion links, Adsorption adsorption,
                                          float deposition_rate = 0) const {
    Signal copy = *this;
    copy.material().wall = links;
    copy.material().wall_adsorption = adsorption;
    copy.material().deposition_rate = deposition_rate;
    return copy;
  }
  [[nodiscard]] Signal with_cell_adhesion(Adhesion links, MatrixPartners partners) const {
    Signal copy = *this;
    copy.material().cell = links;
    copy.material().partners = partners;
    return copy;
  }

 private:
  Coating& material() {
    if (!coating) throw ModelError("define a coating before its interactions");
    return *coating;
  }
};

namespace detail {

template <typename T>
concept ExprSymbol =
    std::same_as<std::remove_cvref_t<T>, Expr> || std::same_as<std::remove_cvref_t<T>, Signal> ||
    std::same_as<std::remove_cvref_t<T>, Species> ||
    std::same_as<std::remove_cvref_t<T>, Property> ||
    std::same_as<std::remove_cvref_t<T>, CellTerminal>;

template <typename T>
concept ExprOperand = ExprSymbol<T> || std::is_arithmetic_v<std::remove_cvref_t<T>>;

// Two operands of which at least one is not a plain number, so that ordinary
// arithmetic on numbers keeps its meaning.
template <typename First, typename Second>
concept ExprPair =
    ExprOperand<First> && ExprOperand<Second> && (ExprSymbol<First> || ExprSymbol<Second>);

}  // namespace detail

#define MICROSIMULATOR_EXPR_BINARY(name, operation)                    \
  template <typename First, typename Second>                           \
    requires detail::ExprPair<First, Second>                           \
  [[nodiscard]] Expr name(const First& first, const Second& second) {  \
    return Expr::binary(RateOp::operation, Expr(first), Expr(second)); \
  }

MICROSIMULATOR_EXPR_BINARY(operator+, add)
MICROSIMULATOR_EXPR_BINARY(operator-, subtract)
MICROSIMULATOR_EXPR_BINARY(operator*, multiply)
MICROSIMULATOR_EXPR_BINARY(operator/, divide)
MICROSIMULATOR_EXPR_BINARY(operator<, less)
MICROSIMULATOR_EXPR_BINARY(operator<=, less_equal)
MICROSIMULATOR_EXPR_BINARY(operator>, greater)
MICROSIMULATOR_EXPR_BINARY(operator>=, greater_equal)
MICROSIMULATOR_EXPR_BINARY(operator==, equal)
MICROSIMULATOR_EXPR_BINARY(pow, power)
MICROSIMULATOR_EXPR_BINARY(min, minimum)
MICROSIMULATOR_EXPR_BINARY(max, maximum)

#undef MICROSIMULATOR_EXPR_BINARY

// One where the operands differ, and zero where they are equal.
template <typename First, typename Second>
  requires detail::ExprPair<First, Second>
[[nodiscard]] Expr operator!=(const First& first, const Second& second) {
  return Expr::select(Expr::binary(RateOp::equal, Expr(first), Expr(second)), Expr(0.0F),
                      Expr(1.0F));
}

template <detail::ExprSymbol Operand>
[[nodiscard]] Expr operator-(const Operand& operand) {
  return Expr::unary(RateOp::negate, Expr(operand));
}

template <detail::ExprSymbol Operand>
[[nodiscard]] Expr exp(const Operand& operand) {
  return Expr::unary(RateOp::exponential, Expr(operand));
}

template <detail::ExprSymbol Operand>
[[nodiscard]] Expr log(const Operand& operand) {
  return Expr::unary(RateOp::logarithm, Expr(operand));
}

template <detail::ExprSymbol Operand>
[[nodiscard]] Expr abs(const Operand& operand) {
  const Expr value(operand);
  return Expr::binary(RateOp::maximum, value, Expr::unary(RateOp::negate, value));
}

// `when_true` where the condition is not zero, and `when_false` elsewhere.
template <detail::ExprSymbol Condition, detail::ExprOperand WhenTrue, detail::ExprOperand WhenFalse>
[[nodiscard]] Expr select(const Condition& condition, const WhenTrue& when_true,
                          const WhenFalse& when_false) {
  return Expr::select(Expr(condition), Expr(when_true), Expr(when_false));
}

// One where the operand is zero, and zero elsewhere.
template <detail::ExprSymbol Operand>
[[nodiscard]] Expr operator!(const Operand& operand) {
  return Expr::select(Expr(operand), Expr(0.0F), Expr(1.0F));
}

// One where both operands are not zero. Both are always evaluated.
template <typename First, typename Second>
  requires detail::ExprPair<First, Second>
[[nodiscard]] Expr operator&&(const First& first, const Second& second) {
  return Expr::select(Expr(first), Expr::select(Expr(second), Expr(1.0F), Expr(0.0F)), Expr(0.0F));
}

// One where either operand is not zero. Both are always evaluated.
template <typename First, typename Second>
  requires detail::ExprPair<First, Second>
[[nodiscard]] Expr operator||(const First& first, const Second& second) {
  return Expr::select(Expr(first), Expr(1.0F), Expr::select(Expr(second), Expr(1.0F), Expr(0.0F)));
}

// The expression as it would be written, such as
// "(nutrient / (5 + nutrient))".
[[nodiscard]] std::string to_string(const Expr& expression);

// The closed JSON form of an expression: a number for a constant,
// {"signal": name}, {"species": name}, {"property": name}, or {"cell": name}
// for what it reads, and {"op": name, "args": [...]} for an operation.
[[nodiscard]] JsonValue expression_to_json(const Expr& expression);
// Throws JsonError for anything but that form.
[[nodiscard]] Expr expression_from_json(const JsonValue& value);

// The channels a model declares, each in the order of its index.
struct SymbolTable {
  std::vector<std::string> species;
  std::vector<std::string> signals;
  std::vector<std::string> properties;
};

// Lowers expressions to one instruction list. An expression object used more
// than once, and an operation repeated on the same inputs, is emitted once.
class ExprCompiler {
 public:
  explicit ExprCompiler(const SymbolTable& symbols);

  // The index of the instruction holding the expression's value. Throws
  // ModelError when the expression reads a symbol the table does not hold.
  std::uint32_t add(const Expr& expression);

  [[nodiscard]] std::span<const RateInstruction> instructions() const noexcept;
  [[nodiscard]] std::vector<RateInstruction> take_instructions() noexcept;

 private:
  const SymbolTable* symbols_;
  std::vector<RateInstruction> instructions_;
  // Each expression object lowered so far and where its value is. Holding the
  // expression keeps its identity from being reused by another.
  std::vector<std::pair<Expr, std::uint32_t>> emitted_;
};

// Whether an expression reads the named kind of input anywhere in it.
[[nodiscard]] bool reads(const Expr& expression, RateOp operation);

}  // namespace microsimulator
