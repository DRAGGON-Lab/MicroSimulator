#include "microsimulator/expression.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstring>
#include <limits>
#include <sstream>
#include <string_view>

#include "core/json_reader.hpp"
#include "microsimulator/names.hpp"

namespace microsimulator {
namespace detail {

struct ExprNode {
  RateOp operation{RateOp::constant};
  float value{0.0F};
  std::string symbol;
  std::vector<Expr> operands;
};

}  // namespace detail

namespace {

using detail::ExprNode;

constexpr auto cell_terminals = std::to_array<std::pair<RateOp, std::string_view>>({
    {RateOp::position_x, "x"},
    {RateOp::position_y, "y"},
    {RateOp::position_z, "z"},
    {RateOp::cell_length, "length"},
    {RateOp::cell_radius, "radius"},
    {RateOp::growth_rate, "growth_rate"},
    {RateOp::cell_type, "type"},
    {RateOp::cell_volume, "volume"},
    {RateOp::cell_surface_area, "surface_area"},
    {RateOp::cell_volume_change_rate, "volume_change_rate"},
});

[[nodiscard]] std::string_view cell_terminal_name(RateOp operation) {
  for (const auto& [candidate, name] : cell_terminals) {
    if (candidate == operation) {
      return name;
    }
  }
  return {};
}

[[nodiscard]] std::size_t operand_count(RateOp operation) {
  switch (operation) {
    case RateOp::negate:
    case RateOp::exponential:
    case RateOp::logarithm:
      return 1;
    case RateOp::add:
    case RateOp::subtract:
    case RateOp::multiply:
    case RateOp::divide:
    case RateOp::power:
    case RateOp::minimum:
    case RateOp::maximum:
    case RateOp::less:
    case RateOp::less_equal:
    case RateOp::greater:
    case RateOp::greater_equal:
    case RateOp::equal:
      return 2;
    case RateOp::select:
      return 3;
    default:
      return 0;
  }
}

[[nodiscard]] std::string_view infix(RateOp operation) {
  switch (operation) {
    case RateOp::add:
      return "+";
    case RateOp::subtract:
      return "-";
    case RateOp::multiply:
      return "*";
    case RateOp::divide:
      return "/";
    case RateOp::less:
      return "<";
    case RateOp::less_equal:
      return "<=";
    case RateOp::greater:
      return ">";
    case RateOp::greater_equal:
      return ">=";
    case RateOp::equal:
      return "==";
    default:
      return {};
  }
}

[[nodiscard]] std::string_view function_name(RateOp operation) {
  switch (operation) {
    case RateOp::power:
      return "pow";
    case RateOp::minimum:
      return "min";
    case RateOp::maximum:
      return "max";
    case RateOp::exponential:
      return "exp";
    case RateOp::logarithm:
      return "log";
    case RateOp::select:
      return "select";
    default:
      return {};
  }
}

void write(std::ostringstream& out, const Expr& expression) {
  const auto operation = expression.operation();
  const auto operands = expression.operands();
  if (operation == RateOp::constant) {
    out << expression.value();
  } else if (operation == RateOp::species || operation == RateOp::signal ||
             operation == RateOp::property) {
    out << expression.symbol();
  } else if (const auto terminal = cell_terminal_name(operation); !terminal.empty()) {
    out << "cell." << terminal;
  } else if (operation == RateOp::negate) {
    out << "-";
    write(out, operands[0]);
  } else if (const auto symbol = infix(operation); !symbol.empty()) {
    out << "(";
    write(out, operands[0]);
    out << " " << symbol << " ";
    write(out, operands[1]);
    out << ")";
  } else {
    out << function_name(operation) << "(";
    for (std::size_t index = 0; index < operands.size(); ++index) {
      if (index != 0) {
        out << ", ";
      }
      write(out, operands[index]);
    }
    out << ")";
  }
}

[[nodiscard]] Expr decode(const JsonValue& value, const detail::JsonPath& path) {
  if (value.is_number() || value.is_integer()) {
    return Expr::constant(static_cast<double>(detail::expect_float(value, path)));
  }
  if (!value.is_object() || value.as_object().empty()) {
    detail::fail(path, "expected a number or an expression object");
  }
  if (const auto* name = value.find("signal"); name != nullptr) {
    detail::expect_object(value, path, {"signal"});
    return Expr(Signal{detail::expect_string(*name, path["signal"])});
  }
  if (const auto* name = value.find("species"); name != nullptr) {
    detail::expect_object(value, path, {"species"});
    return Expr(Species{detail::expect_string(*name, path["species"])});
  }
  if (const auto* name = value.find("property"); name != nullptr) {
    detail::expect_object(value, path, {"property"});
    return Expr(Property{detail::expect_string(*name, path["property"])});
  }
  if (const auto* name = value.find("cell"); name != nullptr) {
    detail::expect_object(value, path, {"cell"});
    const auto& text = detail::expect_string(*name, path["cell"]);
    for (const auto& [operation, terminal] : cell_terminals) {
      if (terminal == text) {
        return Expr(CellTerminal{operation});
      }
    }
    detail::fail(path["cell"], "unknown cell terminal '" + text + "'");
  }
  detail::expect_object(value, path, {"op", "args"});
  const auto& name = detail::expect_string(*value.find("op"), path["op"]);
  const auto operation = parse_rate_op(name);
  if (!operation.has_value() || operand_count(*operation) == 0) {
    detail::fail(path["op"], "unknown operation '" + name + "'");
  }
  const auto arguments_path = path["args"];
  const auto& arguments = detail::expect_array(*value.find("args"), arguments_path);
  if (arguments.size() != operand_count(*operation)) {
    detail::fail(arguments_path,
                 "expected exactly " + std::to_string(operand_count(*operation)) + " values");
  }
  std::vector<Expr> operands;
  operands.reserve(arguments.size());
  for (std::size_t index = 0; index < arguments.size(); ++index) {
    operands.push_back(decode(arguments[index], arguments_path[index]));
  }
  if (operands.size() == 1) {
    return Expr::unary(*operation, operands[0]);
  }
  if (operands.size() == 2) {
    return Expr::binary(*operation, operands[0], operands[1]);
  }
  return Expr::select(operands[0], operands[1], operands[2]);
}

[[nodiscard]] std::uint32_t symbol_index(const std::vector<std::string>& names,
                                         const std::string& name, std::string_view kind) {
  const auto found = std::ranges::find(names, name);
  if (found == names.end()) {
    throw ModelError("it reads " + std::string(kind) + " '" + name +
                     "', which the model does not declare");
  }
  return static_cast<std::uint32_t>(found - names.begin());
}

}  // namespace

Expr::Expr(std::shared_ptr<const detail::ExprNode> node) : node_(std::move(node)) {
}

Expr::Expr(const Signal& signal)
    : node_(std::make_shared<ExprNode>(
          ExprNode{.operation = RateOp::signal, .symbol = signal.name})) {
}

Expr::Expr(const Species& species)
    : node_(std::make_shared<ExprNode>(
          ExprNode{.operation = RateOp::species, .symbol = species.name})) {
}

Expr::Expr(const Property& property)
    : node_(std::make_shared<ExprNode>(
          ExprNode{.operation = RateOp::property, .symbol = property.name})) {
}

Expr::Expr(CellTerminal terminal)
    : node_(std::make_shared<ExprNode>(ExprNode{.operation = terminal.operation})) {
  if (cell_terminal_name(terminal.operation).empty()) {
    throw ModelError("a cell terminal must name something a cell knows about itself");
  }
}

Expr Expr::constant(double value) {
  if (!std::isfinite(value) ||
      std::abs(value) > static_cast<double>(std::numeric_limits<float>::max())) {
    throw ModelError("an expression constant must be finite and within single precision");
  }
  return Expr(std::make_shared<ExprNode>(
      ExprNode{.operation = RateOp::constant, .value = static_cast<float>(value)}));
}

Expr Expr::unary(RateOp operation, Expr operand) {
  if (operand_count(operation) != 1) {
    throw ModelError("operation does not take one operand");
  }
  ExprNode node{.operation = operation};
  node.operands.push_back(std::move(operand));
  return Expr(std::make_shared<ExprNode>(std::move(node)));
}

Expr Expr::binary(RateOp operation, Expr first, Expr second) {
  if (operand_count(operation) != 2) {
    throw ModelError("operation does not take two operands");
  }
  ExprNode node{.operation = operation};
  node.operands.push_back(std::move(first));
  node.operands.push_back(std::move(second));
  return Expr(std::make_shared<ExprNode>(std::move(node)));
}

Expr Expr::select(Expr condition, Expr when_true, Expr when_false) {
  ExprNode node{.operation = RateOp::select};
  node.operands.push_back(std::move(condition));
  node.operands.push_back(std::move(when_true));
  node.operands.push_back(std::move(when_false));
  return Expr(std::make_shared<ExprNode>(std::move(node)));
}

RateOp Expr::operation() const noexcept {
  return node_->operation;
}

float Expr::value() const noexcept {
  return node_->value;
}

const std::string& Expr::symbol() const noexcept {
  return node_->symbol;
}

std::span<const Expr> Expr::operands() const noexcept {
  return node_->operands;
}

const void* Expr::identity() const noexcept {
  return node_.get();
}

std::string to_string(const Expr& expression) {
  std::ostringstream out;
  write(out, expression);
  return out.str();
}

JsonValue expression_to_json(const Expr& expression) {
  const auto operation = expression.operation();
  if (operation == RateOp::constant) {
    return JsonValue::number(static_cast<double>(expression.value()));
  }
  if (operation == RateOp::signal) {
    return JsonValue::object({{"signal", JsonValue::string(expression.symbol())}});
  }
  if (operation == RateOp::species) {
    return JsonValue::object({{"species", JsonValue::string(expression.symbol())}});
  }
  if (operation == RateOp::property) {
    return JsonValue::object({{"property", JsonValue::string(expression.symbol())}});
  }
  if (const auto terminal = cell_terminal_name(operation); !terminal.empty()) {
    return JsonValue::object({{"cell", detail::name_json(terminal)}});
  }
  return JsonValue::object({
      {"op", detail::name_json(rate_op_name(operation))},
      {"args", detail::array_json(expression.operands(), expression_to_json)},
  });
}

Expr expression_from_json(const JsonValue& value) {
  return decode(value, detail::JsonPath{});
}

ExprCompiler::ExprCompiler(const SymbolTable& symbols) : symbols_(&symbols) {
}

std::uint32_t ExprCompiler::add(const Expr& expression) {
  for (const auto& [lowered, index] : emitted_) {
    if (lowered.identity() == expression.identity()) {
      return index;
    }
  }
  RateInstruction instruction{.operation = expression.operation()};
  switch (expression.operation()) {
    case RateOp::constant:
      instruction.value = expression.value();
      break;
    case RateOp::species:
      instruction.first = symbol_index(symbols_->species, expression.symbol(), "species");
      break;
    case RateOp::signal:
      instruction.first = symbol_index(symbols_->signals, expression.symbol(), "signal");
      break;
    case RateOp::property:
      instruction.first = symbol_index(symbols_->properties, expression.symbol(), "property");
      break;
    default: {
      const auto operands = expression.operands();
      std::array<std::uint32_t, 3> inputs{};
      for (std::size_t index = 0; index < operands.size(); ++index) {
        inputs[index] = add(operands[index]);
      }
      instruction.first = inputs[0];
      instruction.second = inputs[1];
      instruction.third = inputs[2];
      break;
    }
  }
  const auto same = [&](const RateInstruction& other) {
    return other.operation == instruction.operation && other.first == instruction.first &&
           other.second == instruction.second && other.third == instruction.third &&
           std::memcmp(&other.value, &instruction.value, sizeof(float)) == 0;
  };
  const auto found = std::ranges::find_if(instructions_, same);
  std::uint32_t index = 0;
  if (found != instructions_.end()) {
    index = static_cast<std::uint32_t>(found - instructions_.begin());
  } else {
    if (instructions_.size() >= std::numeric_limits<std::uint32_t>::max()) {
      throw ModelError("the model's expressions exceed the instruction space");
    }
    index = static_cast<std::uint32_t>(instructions_.size());
    instructions_.push_back(instruction);
  }
  emitted_.emplace_back(expression, index);
  return index;
}

std::span<const RateInstruction> ExprCompiler::instructions() const noexcept {
  return instructions_;
}

std::vector<RateInstruction> ExprCompiler::take_instructions() noexcept {
  emitted_.clear();
  return std::move(instructions_);
}

bool reads(const Expr& expression, RateOp operation) {
  if (expression.operation() == operation) {
    return true;
  }
  return std::ranges::any_of(expression.operands(),
                             [operation](const Expr& operand) { return reads(operand, operation); });
}

}  // namespace microsimulator
