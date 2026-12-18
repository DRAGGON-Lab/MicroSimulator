#include "microsimulator/sbml.hpp"

#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <map>
#include <numbers>
#include <optional>
#include <rapidxml/rapidxml.hpp>
#include <set>

#include "microsimulator/atomic_file.hpp"

namespace microsimulator {

namespace {

using Node = rapidxml::xml_node<char>;

// Elements nest no deeper than this, in a document or in a kinetic law.
constexpr std::size_t max_depth = 256;
constexpr double float32_max = 3.4028234663852886e38;

[[nodiscard]] std::string in_quotes(std::string_view text) {
  return "'" + std::string(text) + "'";
}

[[nodiscard]] std::string_view trimmed(std::string_view text) noexcept {
  const auto space = [](char character) {
    return character == ' ' || character == '\t' || character == '\n' || character == '\r';
  };
  while (!text.empty() && space(text.front())) {
    text.remove_prefix(1);
  }
  while (!text.empty() && space(text.back())) {
    text.remove_suffix(1);
  }
  return text;
}

// A name without the namespace prefix it may carry.
[[nodiscard]] std::string_view local_name(std::string_view name) noexcept {
  const auto colon = name.rfind(':');
  return colon == std::string_view::npos ? name : name.substr(colon + 1);
}

[[nodiscard]] std::string_view name_of(const Node& node) noexcept {
  return local_name({node.name(), node.name_size()});
}

[[nodiscard]] bool is_element(const Node& node) noexcept {
  return node.type() == rapidxml::node_element;
}

// The elements directly inside a node.
[[nodiscard]] std::vector<const Node*> elements(const Node& node) {
  std::vector<const Node*> children;
  for (const auto* child = node.first_node(); child != nullptr; child = child->next_sibling()) {
    if (is_element(*child)) {
      children.push_back(child);
    }
  }
  return children;
}

// The elements of one name directly inside a node.
[[nodiscard]] std::vector<const Node*> elements(const Node& node, std::string_view name) {
  auto children = elements(node);
  std::erase_if(children, [name](const Node* child) { return name_of(*child) != name; });
  return children;
}

[[nodiscard]] const Node* element(const Node& node, std::string_view name) {
  const auto children = elements(node, name);
  return children.empty() ? nullptr : children.front();
}

// The members of a list such as listOfSpecies, when the model has the list.
[[nodiscard]] std::vector<const Node*> listed(const Node& parent, std::string_view list,
                                              std::string_view member) {
  const auto* held = element(parent, list);
  return held == nullptr ? std::vector<const Node*>{} : elements(*held, member);
}

// An attribute of SBML Core, which carries no namespace prefix.
[[nodiscard]] std::optional<std::string> attribute(const Node& node, std::string_view name) {
  for (const auto* held = node.first_attribute(); held != nullptr; held = held->next_attribute()) {
    if (std::string_view(held->name(), held->name_size()) == name) {
      return std::string(held->value(), held->value_size());
    }
  }
  return std::nullopt;
}

[[nodiscard]] std::string text_attribute(const Node& node, std::string_view name) {
  return attribute(node, name).value_or(std::string());
}

// A Boolean attribute that a model must state, as SBML Level 3 requires.
[[nodiscard]] bool flag(const Node& node, std::string_view name, const std::string& what) {
  const auto value = attribute(node, name);
  if (value == "true" || value == "1") {
    return true;
  }
  if (value == "false" || value == "0") {
    return false;
  }
  throw SBMLImportError(what + " must state " + std::string(name) + " as true or false");
}

// A decimal number as XML Schema writes a double.
[[nodiscard]] std::optional<double> real(std::string_view text) {
  text = trimmed(text);
  if (text == "INF" || text == "+INF") {
    return std::numeric_limits<double>::infinity();
  }
  if (text == "-INF") {
    return -std::numeric_limits<double>::infinity();
  }
  if (text == "NaN") {
    return std::numeric_limits<double>::quiet_NaN();
  }
  if (!text.empty() && text.front() == '+') {
    text.remove_prefix(1);
  }
  double value = 0.0;
  const auto parsed = std::from_chars(text.data(), text.data() + text.size(), value);
  if (text.empty() || parsed.ec != std::errc{} || parsed.ptr != text.data() + text.size() ||
      !std::isfinite(value)) {
    return std::nullopt;
  }
  return value;
}

[[nodiscard]] double finite_float32(std::optional<double> value, const std::string& path) {
  if (!value.has_value() || !std::isfinite(*value) || std::abs(*value) > float32_max) {
    throw SBMLImportError(path + ": expected a finite float32 value");
  }
  return *value;
}

[[nodiscard]] double number_attribute(const Node& node, std::string_view name,
                                      const std::string& path) {
  const auto text = attribute(node, name);
  return finite_float32(text.has_value() ? real(*text) : std::nullopt, path);
}

// The deepest nesting of elements in a document, found without recursion so
// that the parser's own recursion stays bounded.
[[nodiscard]] std::size_t nesting_of(std::string_view text) {
  std::size_t depth = 0;
  std::size_t deepest = 0;
  std::size_t at = 0;
  const auto skip_past = [&](std::string_view end) {
    const auto found = text.find(end, at);
    at = found == std::string_view::npos ? text.size() : found + end.size();
  };
  while (at < text.size()) {
    if (text[at] != '<') {
      ++at;
      continue;
    }
    const auto rest = text.substr(at);
    if (rest.starts_with("<!--")) {
      skip_past("-->");
    } else if (rest.starts_with("<![CDATA[")) {
      skip_past("]]>");
    } else if (rest.starts_with("<?")) {
      skip_past("?>");
    } else if (rest.starts_with("<!")) {
      skip_past(">");
    } else if (rest.starts_with("</")) {
      depth = depth > 0 ? depth - 1 : 0;
      skip_past(">");
    } else {
      // A start tag: its end lies outside any quoted attribute value.
      char quote = '\0';
      std::size_t end = at + 1;
      for (; end < text.size(); ++end) {
        const char character = text[end];
        if (quote != '\0') {
          quote = character == quote ? '\0' : quote;
        } else if (character == '"' || character == '\'') {
          quote = character;
        } else if (character == '>') {
          break;
        }
      }
      const bool empty = end < text.size() && end > at && text[end - 1] == '/';
      if (!empty) {
        deepest = std::max(deepest, ++depth);
      }
      at = end < text.size() ? end + 1 : text.size();
    }
  }
  return deepest;
}

// The rates of a model's species, built an instruction at a time.
class PlanBuilder {
 public:
  PlanBuilder(std::map<std::string, std::uint32_t, std::less<>> species,
              std::map<std::string, double, std::less<>> parameters, std::string compartment)
      : species_(std::move(species)),
        parameters_(std::move(parameters)),
        compartment_(std::move(compartment)) {
  }

  [[nodiscard]] std::vector<RateInstruction> take() {
    return std::move(instructions_);
  }

  std::uint32_t emit(RateOp operation, std::uint32_t first = 0, std::uint32_t second = 0,
                     float value = 0.0F) {
    if (instructions_.size() >= std::numeric_limits<std::uint32_t>::max()) {
      throw SBMLImportError("SBML rate plan exceeds the uint32 instruction space");
    }
    instructions_.push_back(
        {.operation = operation, .first = first, .second = second, .third = 0, .value = value});
    return static_cast<std::uint32_t>(instructions_.size() - 1);
  }

  std::uint32_t constant(std::optional<double> value, const std::string& path) {
    return emit(RateOp::constant, 0, 0, static_cast<float>(finite_float32(value, path)));
  }

  // The instruction that holds the value of a MathML element.
  std::uint32_t expression(const Node& node,
                           const std::map<std::string, double, std::less<>>& local_parameters,
                           const std::string& path, std::size_t depth = 0) {
    if (depth > max_depth) {
      throw SBMLImportError(path + ": expression nests too deeply");
    }
    const auto name = name_of(node);
    if (name == "semantics") {
      const auto children = elements(node);
      if (children.empty()) {
        throw SBMLImportError(path + ": expression has no operands");
      }
      return expression(*children.front(), local_parameters, path, depth + 1);
    }
    if (name == "cn") {
      return constant(literal(node, path), path);
    }
    if (name == "exponentiale") {
      return constant(std::numbers::e, path);
    }
    if (name == "pi") {
      return constant(std::numbers::pi, path);
    }
    if (name == "csymbol") {
      if (text_attribute(node, "definitionURL").ends_with("/time")) {
        throw SBMLImportError(path + ": time-dependent kinetic laws are not supported");
      }
      throw SBMLImportError(path + ": unsupported MathML node type csymbol");
    }
    if (name == "ci") {
      const std::string_view identifier = trimmed({node.value(), node.value_size()});
      if (const auto local = local_parameters.find(identifier); local != local_parameters.end()) {
        return constant(local->second, path);
      }
      if (const auto global = parameters_.find(identifier); global != parameters_.end()) {
        return constant(global->second, path);
      }
      if (const auto held = species_.find(identifier); held != species_.end()) {
        return emit(RateOp::species, held->second);
      }
      if (identifier == compartment_) {
        return constant(1.0, path);
      }
      throw SBMLImportError(path + ": unresolved identifier " + in_quotes(identifier));
    }
    if (name != "apply") {
      throw SBMLImportError(path + ": unsupported MathML node type " + std::string(name));
    }

    const auto children = elements(node);
    if (children.empty()) {
      throw SBMLImportError(path + ": expression has no operands");
    }
    const auto operation = name_of(*children.front());
    std::vector<std::uint32_t> compiled;
    for (std::size_t index = 1; index < children.size(); ++index) {
      compiled.push_back(expression(*children[index], local_parameters,
                                    path + ".child[" + std::to_string(index - 1) + "]", depth + 1));
    }
    const auto fold = [&](RateOp folded) {
      if (compiled.empty()) {
        throw SBMLImportError(path + ": expression has no operands");
      }
      auto result = compiled.front();
      for (std::size_t index = 1; index < compiled.size(); ++index) {
        result = emit(folded, result, compiled[index]);
      }
      return result;
    };
    const auto taking = [&](std::size_t count, const char* what) {
      if (compiled.size() != count) {
        throw SBMLImportError(path + ": " + what);
      }
    };
    if (operation == "plus") {
      return fold(RateOp::add);
    }
    if (operation == "times") {
      return fold(RateOp::multiply);
    }
    if (operation == "minus") {
      if (compiled.size() == 1) {
        return emit(RateOp::negate, compiled[0]);
      }
      taking(2, "subtraction requires one or two operands");
      return emit(RateOp::subtract, compiled[0], compiled[1]);
    }
    if (operation == "divide") {
      taking(2, "division requires two operands");
      return emit(RateOp::divide, compiled[0], compiled[1]);
    }
    if (operation == "power") {
      taking(2, "power requires two operands");
      return emit(RateOp::power, compiled[0], compiled[1]);
    }
    if (operation == "exp") {
      taking(1, "exponential requires one operand");
      return emit(RateOp::exponential, compiled[0]);
    }
    if (operation == "ln") {
      taking(1, "natural logarithm requires one operand");
      return emit(RateOp::logarithm, compiled[0]);
    }
    throw SBMLImportError(path + ": unsupported MathML node type " + std::string(operation));
  }

 private:
  // The value of a <cn> element: an integer, a real, a rational written as
  // numerator <sep/> denominator, or a mantissa <sep/> exponent.
  [[nodiscard]] static std::optional<double> literal(const Node& node, const std::string& path) {
    std::vector<std::string_view> parts;
    for (const auto* child = node.first_node(); child != nullptr; child = child->next_sibling()) {
      if (child->type() == rapidxml::node_data || child->type() == rapidxml::node_cdata) {
        parts.push_back(trimmed({child->value(), child->value_size()}));
      }
    }
    const auto type = attribute(node, "type").value_or("real");
    if (type == "rational" || type == "e-notation") {
      if (parts.size() != 2) {
        throw SBMLImportError(path + ": a " + type + " literal holds two numbers");
      }
      const auto first = real(parts[0]);
      const auto second = real(parts[1]);
      if (!first.has_value() || !second.has_value()) {
        return std::nullopt;
      }
      if (type == "rational") {
        if (*second == 0.0) {
          throw SBMLImportError(path + ": rational literal has zero denominator");
        }
        return *first / *second;
      }
      return *first * std::pow(10.0, *second);
    }
    if ((type != "real" && type != "integer") || parts.size() != 1) {
      throw SBMLImportError(path + ": unsupported MathML node type cn of type " + type);
    }
    return real(parts[0]);
  }

  std::map<std::string, std::uint32_t, std::less<>> species_;
  std::map<std::string, double, std::less<>> parameters_;
  std::string compartment_;
  std::vector<RateInstruction> instructions_;
};

void reject_unsupported_features(const Node& model) {
  std::string present;
  const auto note = [&](std::string_view list, const char* name) {
    const auto* held = element(model, list);
    if (held != nullptr && !elements(*held).empty()) {
      present += (present.empty() ? "" : ", ") + std::string(name);
    }
  };
  note("listOfRules", "rules");
  note("listOfEvents", "events");
  note("listOfConstraints", "constraints");
  note("listOfInitialAssignments", "initial assignments");
  note("listOfFunctionDefinitions", "function definitions");
  if (!present.empty()) {
    throw SBMLImportError("unsupported SBML constructs: " + present);
  }
  if (attribute(model, "conversionFactor").has_value()) {
    throw SBMLImportError("model conversion factors are not supported");
  }
}

// The identifier of the model's one compartment, which has constant size one.
[[nodiscard]] std::string unit_compartment(const Node& model) {
  const auto compartments = listed(model, "listOfCompartments", "compartment");
  if (compartments.size() != 1) {
    throw SBMLImportError("SBML import requires exactly one compartment");
  }
  const auto& compartment = *compartments.front();
  const auto identifier = text_attribute(compartment, "id");
  if (identifier.empty()) {
    throw SBMLImportError("compartment must have an identifier");
  }
  const auto what = "compartment " + in_quotes(identifier);
  if (!flag(compartment, "constant", what)) {
    throw SBMLImportError(what + " must be constant");
  }
  if (!attribute(compartment, "size").has_value()) {
    throw SBMLImportError(what + " must declare size 1");
  }
  if (number_attribute(compartment, "size", what + " size") != 1.0) {
    throw SBMLImportError(what + " must have size 1");
  }
  return identifier;
}

[[nodiscard]] std::map<std::string, double, std::less<>> global_parameters(const Node& model) {
  std::map<std::string, double, std::less<>> values;
  const auto parameters = listed(model, "listOfParameters", "parameter");
  for (std::size_t index = 0; index < parameters.size(); ++index) {
    const auto& parameter = *parameters[index];
    const auto identifier = text_attribute(parameter, "id");
    if (identifier.empty()) {
      throw SBMLImportError("global parameter " + std::to_string(index) +
                            " must have an identifier");
    }
    const auto what = "global parameter " + in_quotes(identifier);
    if (!flag(parameter, "constant", what)) {
      throw SBMLImportError(what + " must be constant");
    }
    if (!attribute(parameter, "value").has_value()) {
      throw SBMLImportError(what + " must declare a value");
    }
    values[identifier] = number_attribute(parameter, "value", what);
  }
  return values;
}

[[nodiscard]] std::map<std::string, double, std::less<>> local_parameters(
    const Node& kinetic_law, const std::string& reaction) {
  std::map<std::string, double, std::less<>> values;
  for (const auto* parameter : listed(kinetic_law, "listOfLocalParameters", "localParameter")) {
    const auto identifier = text_attribute(*parameter, "id");
    if (identifier.empty()) {
      throw SBMLImportError(reaction + " has an unnamed local parameter");
    }
    if (values.contains(identifier)) {
      continue;
    }
    const auto what = reaction + " parameter " + in_quotes(identifier);
    if (!attribute(*parameter, "value").has_value()) {
      throw SBMLImportError(what + " must declare a value");
    }
    values[identifier] = number_attribute(*parameter, "value", what);
  }
  return values;
}

[[nodiscard]] double stoichiometry(const Node& reference, const std::string& reaction) {
  if (element(reference, "stoichiometryMath") != nullptr ||
      !flag(reference, "constant", reaction + " species reference")) {
    throw SBMLImportError(reaction + " uses dynamic stoichiometry");
  }
  const double value = number_attribute(reference, "stoichiometry", reaction + " stoichiometry");
  if (value < 0.0) {
    throw SBMLImportError(reaction + " stoichiometry must be non-negative");
  }
  return value;
}

[[nodiscard]] SBMLRateModel compile_model(const Node& model) {
  reject_unsupported_features(model);
  const auto compartment = unit_compartment(model);

  SBMLRateModel result;
  result.model_id = text_attribute(model, "id");
  result.model_name = text_attribute(model, "name");
  const auto species = listed(model, "listOfSpecies", "species");
  std::map<std::string, std::uint32_t, std::less<>> indices;
  // Whether each species keeps its level whatever the reactions do.
  std::vector<bool> held;
  for (std::size_t index = 0; index < species.size(); ++index) {
    const auto& each = *species[index];
    const auto identifier = text_attribute(each, "id");
    if (identifier.empty()) {
      throw SBMLImportError("species " + std::to_string(index) + " must have an identifier");
    }
    const auto what = "species " + in_quotes(identifier);
    if (indices.contains(identifier)) {
      throw SBMLImportError("duplicate species identifier " + in_quotes(identifier));
    }
    if (text_attribute(each, "compartment") != compartment) {
      throw SBMLImportError(what + " is not in compartment " + in_quotes(compartment));
    }
    if (flag(each, "hasOnlySubstanceUnits", what)) {
      throw SBMLImportError(what + " must be concentration-valued");
    }
    if (attribute(each, "conversionFactor").has_value()) {
      throw SBMLImportError(what + " conversion factors are not supported");
    }
    const bool has_concentration = attribute(each, "initialConcentration").has_value();
    const bool has_amount = attribute(each, "initialAmount").has_value();
    if (has_concentration == has_amount) {
      throw SBMLImportError(what + " must declare exactly one initial concentration or amount");
    }
    const double initial =
        number_attribute(each, has_concentration ? "initialConcentration" : "initialAmount",
                         what + " initial level");
    if (initial < 0.0) {
      throw SBMLImportError(what + " initial level must be non-negative");
    }
    held.push_back(flag(each, "boundaryCondition", what) || flag(each, "constant", what));
    indices[identifier] = static_cast<std::uint32_t>(index);
    const auto name = text_attribute(each, "name");
    result.species_ids.push_back(identifier);
    result.species_names.push_back(name.empty() ? identifier : name);
    result.initial_levels.push_back(initial);
  }

  PlanBuilder builder(indices, global_parameters(model), compartment);
  const std::uint32_t zero = species.empty() ? 0 : builder.constant(0.0, "zero derivative");
  // For each species, the reactions that change it: a coefficient and the
  // instruction that holds the reaction's rate.
  std::vector<std::vector<std::pair<double, std::uint32_t>>> contributions(species.size());
  const auto reactions = listed(model, "listOfReactions", "reaction");
  for (std::size_t index = 0; index < reactions.size(); ++index) {
    const auto& reaction = *reactions[index];
    const auto identifier = text_attribute(reaction, "id");
    const auto what =
        "reaction " +
        in_quotes(identifier.empty() ? "reaction[" + std::to_string(index) + "]" : identifier);
    const auto* kinetic_law = element(reaction, "kineticLaw");
    if (kinetic_law == nullptr) {
      throw SBMLImportError(what + " must declare a kinetic law");
    }
    const auto* math = element(*kinetic_law, "math");
    const auto terms = math == nullptr ? std::vector<const Node*>{} : elements(*math);
    if (terms.size() != 1) {
      throw SBMLImportError(what + " kinetic law must contain MathML");
    }
    const auto rate = builder.expression(*terms.front(), local_parameters(*kinetic_law, what),
                                         what + " kinetic law");
    const auto contribute = [&](std::string_view list, double sign) {
      for (const auto* reference : listed(reaction, list, "speciesReference")) {
        const auto named = text_attribute(*reference, "species");
        const auto found = indices.find(named);
        if (found == indices.end()) {
          throw SBMLImportError(what + " references unknown species " + in_quotes(named));
        }
        contributions[found->second].emplace_back(sign * stoichiometry(*reference, what), rate);
      }
    };
    contribute("listOfReactants", -1.0);
    contribute("listOfProducts", 1.0);
  }

  std::vector<std::uint32_t> outputs;
  for (std::size_t index = 0; index < species.size(); ++index) {
    auto output = zero;
    if (!held[index]) {
      for (const auto& [coefficient, rate] : contributions[index]) {
        if (coefficient == 1.0) {
          output = builder.emit(RateOp::add, output, rate);
        } else if (coefficient == -1.0) {
          output = builder.emit(RateOp::subtract, output, rate);
        } else {
          const auto factor = builder.constant(
              coefficient, "species " + in_quotes(result.species_ids[index]) + " coefficient");
          output = builder.emit(RateOp::add, output, builder.emit(RateOp::multiply, factor, rate));
        }
      }
    }
    outputs.push_back(output);
  }
  try {
    result.rate_plan = RatePlan(species.size(), 0, builder.take(), std::move(outputs), {});
  } catch (const std::exception& error) {
    throw SBMLImportError(std::string("compiled SBML rate plan is invalid: ") + error.what());
  }
  return result;
}

// The labels of a model's species: each name, or the identifier where the
// name is blank.
[[nodiscard]] std::vector<std::string> labels_of(const SBMLRateModel& model) {
  std::vector<std::string> labels;
  for (std::size_t index = 0; index < model.species_ids.size(); ++index) {
    const auto& name = model.species_names[index];
    labels.push_back(trimmed(name).empty() ? model.species_ids[index] : name);
  }
  return labels;
}

}  // namespace

ChannelMetadata SBMLRateModel::channel_metadata() const {
  const auto labels = labels_of(*this);
  return {.species = ChannelMetadata::Labels(labels.begin(), labels.end()), .signals = {}};
}

std::vector<Species> SBMLRateModel::species() const {
  const auto labels = labels_of(*this);
  const bool distinct = std::set<std::string>(labels.begin(), labels.end()).size() == labels.size();
  std::vector<Species> symbols;
  for (const auto& name : distinct ? labels : species_ids) {
    symbols.push_back(Species{name});
  }
  return symbols;
}

std::vector<std::pair<Species, Expr>> SBMLRateModel::rates() const {
  const auto symbols = species();
  std::vector<Expr> values;
  for (const auto& instruction : rate_plan.instructions()) {
    switch (instruction.operation) {
      case RateOp::constant:
        values.emplace_back(Expr::constant(static_cast<double>(instruction.value)));
        break;
      case RateOp::species:
        values.emplace_back(symbols.at(instruction.first));
        break;
      case RateOp::negate:
      case RateOp::exponential:
      case RateOp::logarithm:
        values.push_back(Expr::unary(instruction.operation, values.at(instruction.first)));
        break;
      default:
        values.push_back(Expr::binary(instruction.operation, values.at(instruction.first),
                                      values.at(instruction.second)));
        break;
    }
  }
  std::vector<std::pair<Species, Expr>> rates;
  const auto outputs = rate_plan.species_outputs();
  for (std::size_t index = 0; index < symbols.size(); ++index) {
    rates.emplace_back(symbols[index], values.at(outputs[index]));
  }
  return rates;
}

Strain& SBMLRateModel::apply(Strain& strain) const {
  const auto held = rates();
  for (std::size_t index = 0; index < held.size(); ++index) {
    strain.starting_with(held[index].first, static_cast<float>(initial_levels[index]))
        .expresses(held[index].first, held[index].second);
  }
  return strain;
}

SBMLRateModel parse_sbml(std::string_view source) {
  if (trimmed(source).empty()) {
    throw SBMLImportError("SBML source must be a nonempty string");
  }
  if (source.size() > max_sbml_bytes) {
    throw SBMLImportError("SBML source exceeds the " + std::to_string(max_sbml_bytes) +
                          "-byte limit");
  }
  if (nesting_of(source) > max_depth) {
    throw SBMLImportError("SBML document is invalid: elements nest too deeply");
  }
  // The parser reads from text it may change, ended by a zero.
  std::vector<char> text(source.begin(), source.end());
  text.push_back('\0');
  rapidxml::xml_document<char> document;
  try {
    // An end tag must name the element it closes.
    document.parse<rapidxml::parse_validate_closing_tags>(text.data());
  } catch (const rapidxml::parse_error& error) {
    const auto* where = error.where<char>();
    const auto line = 1 + std::count(static_cast<const char*>(text.data()), where, '\n');
    throw SBMLImportError("SBML document is invalid: line " + std::to_string(line) + ": " +
                          error.what());
  }
  const Node* root = nullptr;
  for (const auto* child = document.first_node(); child != nullptr; child = child->next_sibling()) {
    if (is_element(*child)) {
      root = child;
      break;
    }
  }
  if (root == nullptr || name_of(*root) != "sbml") {
    throw SBMLImportError("SBML document is invalid: its root element is not sbml");
  }
  if (text_attribute(*root, "level") != "3" || text_attribute(*root, "version") != "2") {
    throw SBMLImportError("SBML import currently requires Level 3 Version 2 Core");
  }
  for (const auto* held = root->first_attribute(); held != nullptr; held = held->next_attribute()) {
    const std::string_view name(held->name(), held->name_size());
    if (name.ends_with(":required") &&
        std::string_view(held->value(), held->value_size()) == "true") {
      throw SBMLImportError("SBML package " +
                            in_quotes(name.substr(0, name.size() - std::strlen(":required"))) +
                            " is required by the document and is not supported");
    }
  }
  const auto models = elements(*root, "model");
  if (models.size() != 1) {
    throw SBMLImportError("SBML document does not contain a model");
  }
  return compile_model(*models.front());
}

SBMLRateModel load_sbml(const std::filesystem::path& path) {
  std::string source;
  try {
    source = read_file_prefix(path, max_sbml_bytes + 1);
  } catch (const FileError&) {
    throw SBMLImportError("could not read SBML file " + path_text(path));
  }
  return parse_sbml(source);
}

}  // namespace microsimulator
