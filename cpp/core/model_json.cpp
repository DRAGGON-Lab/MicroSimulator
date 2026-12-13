#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

#include "core/expression_json.hpp"
#include "core/json_reader.hpp"
#include "core/model_documents.hpp"
#include "core/wire_names.hpp"
#include "microsimulator/model.hpp"
#include "microsimulator/names.hpp"

// The model and run documents: Kubernetes-style resources of API group
// microsimulator.org. Every decoder starts from a default-constructed value
// and replaces only the members a document states, so the defaults a document
// may leave out are the ones the engine's own types hold. Every encoder
// writes each member that has a default and leaves out a member with no
// value, which makes its output the normalized form of a document.
namespace microsimulator {
namespace {

using detail::array_json;
using detail::decode_array;
using detail::expect_array;
using detail::expect_boolean;
using detail::expect_count;
using detail::expect_float;
using detail::expect_string;
using detail::expect_vec3;
using detail::fail;
using detail::JsonPath;
using detail::max_safe_integer;
using detail::name_json;
using detail::ObjectReader;
using detail::parse_pascal;
using detail::pascal_case;
using detail::uint32_max;
using detail::vec3_to_json;

constexpr std::string_view model_kind = "Model";
constexpr std::string_view run_kind = "Run";
constexpr std::string_view list_kind = "List";
constexpr std::string_view list_api_version = "v1";
constexpr std::string_view length_unit = "um";

// Members of Kubernetes object metadata that a cluster fills in. A reader
// accepts them and keeps none of them.
constexpr std::array<std::string_view, 11> server_metadata{
    "uid",
    "resourceVersion",
    "generation",
    "creationTimestamp",
    "deletionTimestamp",
    "deletionGracePeriodSeconds",
    "finalizers",
    "ownerReferences",
    "managedFields",
    "generateName",
    "selfLink",
};

constexpr std::array<std::string_view, 3> distribution_types{"Constant", "Uniform", "Normal"};
constexpr std::array<std::string_view, 3> jitter_names{"None", "XY", "XYZ"};
constexpr std::array<std::string_view, 3> load_types{"None", "Exponential", "Linear"};
constexpr std::array<std::string_view, 3> backend_types{"CPU", "Metal", "CUDA"};
constexpr std::array<std::string_view, 3> time_units{"s", "min", "h"};
constexpr std::array<std::string_view, 5> subject_types{"Model", "Strain", "Signal", "Species",
                                                        "Property"};

// The relations a reference may state, from the BioModels qualifiers.
constexpr std::array<std::string_view, 18> qualifiers{
    "bqbiol:encodes",        "bqbiol:hasPart",        "bqbiol:hasProperty",
    "bqbiol:hasTaxon",       "bqbiol:hasVersion",     "bqbiol:is",
    "bqbiol:isDescribedBy",  "bqbiol:isEncodedBy",    "bqbiol:isHomologTo",
    "bqbiol:isPartOf",       "bqbiol:isPropertyOf",   "bqbiol:isVersionOf",
    "bqbiol:occursIn",       "bqmodel:hasInstance",   "bqmodel:is",
    "bqmodel:isDerivedFrom", "bqmodel:isDescribedBy", "bqmodel:isInstanceOf",
};

// Builds an object member by member, so a member with no value is left out.
class Members {
 public:
  void put(std::string_view key, JsonValue value) {
    members_.push_back({std::string(key), std::move(value)});
  }
  [[nodiscard]] bool empty() const noexcept {
    return members_.empty();
  }
  [[nodiscard]] JsonValue done() {
    return JsonValue::object(std::move(members_));
  }

 private:
  JsonValue::Object members_;
};

[[nodiscard]] JsonValue number(float value) {
  return JsonValue::number(static_cast<double>(value));
}

[[nodiscard]] JsonValue text(const std::string& value) {
  return JsonValue::string(value);
}

[[nodiscard]] JsonValue count_json(std::uint64_t value) {
  return JsonValue::integer(value);
}

template <std::size_t Count>
[[nodiscard]] std::size_t index_of(const std::array<std::string_view, Count>& names,
                                   const std::string& name, const JsonPath& path,
                                   std::string_view what) {
  const auto found = std::ranges::find(names, name);
  if (found == names.end()) {
    fail(path, "unknown " + std::string(what) + " '" + name + "'");
  }
  return static_cast<std::size_t>(found - names.begin());
}

void read_real(ObjectReader& reader, std::string_view key, float& target) {
  reader.read(key, target, expect_float);
}

void read_flag(ObjectReader& reader, std::string_view key, bool& target) {
  reader.read(key, target, expect_boolean);
}

void read_vec3(ObjectReader& reader, std::string_view key, Vec3& target) {
  reader.read(key, target, expect_vec3);
}

template <typename Integer>
void read_count(ObjectReader& reader, std::string_view key, Integer& target, std::uint64_t minimum,
                std::uint64_t maximum) {
  reader.read(key, target, [&](const JsonValue& value, const JsonPath& path) {
    return static_cast<Integer>(expect_count(value, path, minimum, maximum));
  });
}

[[nodiscard]] Expr decode_expr(const JsonValue& value, const JsonPath& path) {
  try {
    return detail::decode_expression(value, path);
  } catch (const ModelError& error) {
    fail(path, error.what());
  }
}

void read_expr(ObjectReader& reader, std::string_view key, std::optional<Expr>& target) {
  if (const auto* member = reader.find(key); member != nullptr) {
    target = decode_expr(*member, reader.at(key));
  }
}

void put_expr(Members& members, std::string_view key, const std::optional<Expr>& expression) {
  if (expression.has_value()) {
    members.put(key, expression_to_json(*expression));
  }
}

// --- Kubernetes names -------------------------------------------------------

[[nodiscard]] bool lower_alphanumeric(char letter) noexcept {
  return (letter >= 'a' && letter <= 'z') || (letter >= '0' && letter <= '9');
}

[[nodiscard]] bool alphanumeric(char letter) noexcept {
  return lower_alphanumeric(letter) || (letter >= 'A' && letter <= 'Z');
}

// A DNS label: lower-case letters, digits, and hyphens, starting and ending
// with a letter or digit, at most 63 characters.
[[nodiscard]] bool is_dns_label(std::string_view name) noexcept {
  if (name.empty() || name.size() > 63 || !lower_alphanumeric(name.front()) ||
      !lower_alphanumeric(name.back())) {
    return false;
  }
  return std::ranges::all_of(
      name, [](char letter) { return lower_alphanumeric(letter) || letter == '-'; });
}

// A DNS subdomain: labels joined by dots, at most 253 characters.
[[nodiscard]] bool is_dns_subdomain(std::string_view name) noexcept {
  if (name.empty() || name.size() > 253) {
    return false;
  }
  while (true) {
    const auto dot = name.find('.');
    if (!is_dns_label(name.substr(0, dot))) {
      return false;
    }
    if (dot == std::string_view::npos) {
      return true;
    }
    name.remove_prefix(dot + 1);
  }
}

// The name part of a label key, and a label value that is not empty.
[[nodiscard]] bool is_label_name(std::string_view name) noexcept {
  if (name.empty() || name.size() > 63 || !alphanumeric(name.front()) ||
      !alphanumeric(name.back())) {
    return false;
  }
  return std::ranges::all_of(name, [](char letter) {
    return alphanumeric(letter) || letter == '-' || letter == '_' || letter == '.';
  });
}

// A label or annotation key: a name, optionally after a DNS subdomain and a
// slash.
[[nodiscard]] bool is_qualified_name(std::string_view key) noexcept {
  const auto slash = key.find('/');
  if (slash == std::string_view::npos) {
    return is_label_name(key);
  }
  return is_dns_subdomain(key.substr(0, slash)) && is_label_name(key.substr(slash + 1));
}

[[nodiscard]] JsonValue decode_string_map(const JsonValue& value, const JsonPath& path,
                                          bool label_values) {
  if (!value.is_object()) {
    fail(path, "expected an object");
  }
  for (const auto& member : value.as_object()) {
    const auto member_path = path[member.key];
    if (!is_qualified_name(member.key)) {
      fail(member_path, "the key is not a Kubernetes qualified name");
    }
    const auto& held = expect_string(member.value, member_path);
    if (label_values && !held.empty() && !is_label_name(held)) {
      fail(member_path, "the value is not a Kubernetes label value");
    }
  }
  return value;
}

[[nodiscard]] ResourceMetadata decode_metadata(const JsonValue& value, const JsonPath& path,
                                               std::string_view fallback_name) {
  ObjectReader reader(value, path);
  ResourceMetadata metadata;
  metadata.name = std::string(fallback_name);
  const bool named = reader.find("name") != nullptr;
  reader.read("name", metadata.name, expect_string);
  if (!named && fallback_name.empty()) {
    fail(path, "missing keys ['name']");
  }
  if (!is_dns_subdomain(metadata.name)) {
    fail(reader.at("name"),
         "a resource name is lower-case letters, digits, hyphens, and dots, at most 253 "
         "characters");
  }
  const bool spaced = reader.find("namespace") != nullptr;
  reader.read("namespace", metadata.name_space, expect_string);
  if (spaced && !is_dns_label(metadata.name_space)) {
    fail(reader.at("namespace"),
         "a namespace is lower-case letters, digits, and hyphens, at most 63 characters");
  }
  reader.read("labels", metadata.labels, [](const JsonValue& labels, const JsonPath& at) {
    return decode_string_map(labels, at, true);
  });
  reader.read("annotations", metadata.annotations,
              [](const JsonValue& annotations, const JsonPath& at) {
                return decode_string_map(annotations, at, false);
              });
  for (const auto key : server_metadata) {
    static_cast<void>(reader.find(key));
  }
  reader.finish();
  return metadata;
}

[[nodiscard]] JsonValue metadata_json(const ResourceMetadata& metadata, std::string_view name) {
  Members members;
  members.put("name", JsonValue::string(std::string(name)));
  if (!metadata.name_space.empty()) {
    members.put("namespace", text(metadata.name_space));
  }
  if (!metadata.labels.as_object().empty()) {
    members.put("labels", metadata.labels);
  }
  if (!metadata.annotations.as_object().empty()) {
    members.put("annotations", metadata.annotations);
  }
  return members.done();
}

[[nodiscard]] std::string model_resource_name(const ModelDefinition& definition) {
  return definition.metadata.name.empty() ? resource_name_from(definition.name)
                                          : definition.metadata.name;
}

// --- Distributions and named entries ----------------------------------------

[[nodiscard]] JsonValue distribution_json(const Distribution& distribution) {
  Members members;
  members.put("type", name_json(distribution_types[static_cast<std::size_t>(distribution.kind)]));
  switch (distribution.kind) {
    case Distribution::Kind::constant:
      members.put("value", number(distribution.first));
      break;
    case Distribution::Kind::uniform:
      members.put("lower", number(distribution.first));
      members.put("upper", number(distribution.second));
      break;
    case Distribution::Kind::normal:
      members.put("mean", number(distribution.first));
      members.put("deviation", number(distribution.second));
      break;
  }
  if (std::isfinite(distribution.minimum)) {
    members.put("minimum", number(distribution.minimum));
  }
  if (std::isfinite(distribution.maximum)) {
    members.put("maximum", number(distribution.maximum));
  }
  return members.done();
}

[[nodiscard]] Distribution decode_distribution(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  const auto& type = expect_string(reader.require("type"), reader.at("type"));
  const auto real = [&](std::string_view key) {
    return expect_float(reader.require(key), reader.at(key));
  };
  Distribution result;
  result.kind = static_cast<Distribution::Kind>(
      index_of(distribution_types, type, reader.at("type"), "distribution"));
  switch (result.kind) {
    case Distribution::Kind::constant:
      result.first = real("value");
      break;
    case Distribution::Kind::uniform:
      result.first = real("lower");
      result.second = real("upper");
      break;
    case Distribution::Kind::normal:
      result.first = real("mean");
      result.second = real("deviation");
      break;
  }
  read_real(reader, "minimum", result.minimum);
  read_real(reader, "maximum", result.maximum);
  reader.finish();
  try {
    result.validate();
  } catch (const ModelError& error) {
    fail(path, error.what());
  }
  return result;
}

constexpr std::array<std::string_view, 3> orientation_names{"Exact", "Planar", "Isotropic"};

void put_orientation(Members& members, const std::optional<DivisionOrientation>& law) {
  if (!law) {
    return;
  }
  Members value;
  value.put("type", name_json(orientation_names[static_cast<std::size_t>(law->kind)]));
  if (law->kind != DivisionOrientation::Kind::exact) {
    value.put("angle", distribution_json(law->angle));
  }
  if (law->kind == DivisionOrientation::Kind::planar) {
    value.put("axis", vec3_to_json(law->axis));
  }
  members.put("divisionOrientation", value.done());
}

void read_orientation(ObjectReader& reader, std::optional<DivisionOrientation>& law) {
  const auto* value = reader.find("divisionOrientation");
  if (value == nullptr) {
    return;
  }
  const auto path = reader.at("divisionOrientation");
  ObjectReader obj(*value, path);
  const auto& type = expect_string(obj.require("type"), obj.at("type"));
  DivisionOrientation result;
  result.kind = static_cast<DivisionOrientation::Kind>(
      index_of(orientation_names, type, obj.at("type"), "division orientation"));
  if (result.kind != DivisionOrientation::Kind::exact) {
    result.angle = decode_distribution(obj.require("angle"), obj.at("angle"));
  }
  if (result.kind == DivisionOrientation::Kind::planar) {
    result.axis = expect_vec3(obj.require("axis"), obj.at("axis"));
  }
  obj.finish();
  try {
    result.validate();
  } catch (const ModelError& error) {
    fail(path, error.what());
  }
  law = result;
}

// A list of named values, such as each species' rate, as an array of
// {"name", "value"} objects in declared order.
template <typename Symbol, typename Value, typename Encode>
[[nodiscard]] JsonValue named_json(const std::vector<std::pair<Symbol, Value>>& entries,
                                   Encode&& encode) {
  return array_json(entries, [&](const std::pair<Symbol, Value>& entry) {
    return JsonValue::object({{"name", text(entry.first.name)}, {"value", encode(entry.second)}});
  });
}

template <typename Symbol, typename Decode>
[[nodiscard]] auto decode_named(const JsonValue& value, const JsonPath& path, Decode&& decode) {
  std::vector<std::string> seen;
  return decode_array(value, path, [&](const JsonValue& item, const JsonPath& item_path) {
    ObjectReader reader(item, item_path);
    auto name = expect_string(reader.require("name"), reader.at("name"));
    if (name.empty()) {
      fail(reader.at("name"), "a name must not be empty");
    }
    if (std::ranges::find(seen, name) != seen.end()) {
      fail(reader.at("name"), "'" + name + "' is named twice");
    }
    seen.push_back(name);
    auto held = decode(reader.require("value"), reader.at("value"));
    reader.finish();
    return std::pair{Symbol{std::move(name)}, std::move(held)};
  });
}

template <typename Symbol, typename Value, typename Decode>
void read_named(ObjectReader& reader, std::string_view key,
                std::vector<std::pair<Symbol, Value>>& target, Decode&& decode) {
  if (const auto* member = reader.find(key); member != nullptr) {
    target = decode_named<Symbol>(*member, reader.at(key), decode);
  }
}

[[nodiscard]] std::vector<std::string> decode_names(const JsonValue& value, const JsonPath& path) {
  return decode_array(value, path, [](const JsonValue& item, const JsonPath& item_path) {
    return expect_string(item, item_path);
  });
}

// --- Strains ----------------------------------------------------------------

[[nodiscard]] JsonValue founder_json(const Founder& founder) {
  Members members;
  members.put("position", vec3_to_json(founder.position));
  members.put("direction", vec3_to_json(founder.direction));
  members.put("length", number(founder.length));
  if (founder.radius != 0.0F) {
    members.put("radius", number(founder.radius));
  }
  members.put("fixed", JsonValue::boolean(founder.fixed));
  members.put("species", named_json(founder.species, number));
  members.put("properties", named_json(founder.properties, number));
  return members.done();
}

[[nodiscard]] Founder decode_founder(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  Founder founder;
  read_vec3(reader, "position", founder.position);
  read_vec3(reader, "direction", founder.direction);
  read_real(reader, "length", founder.length);
  if (const auto* radius = reader.find("radius"); radius != nullptr) {
    founder.radius = expect_float(*radius, reader.at("radius"));
    if (!(founder.radius > 0.0F)) {
      fail(reader.at("radius"),
           "a founder's radius must be positive; leave it out to take the strain's");
    }
  }
  read_flag(reader, "fixed", founder.fixed);
  read_named(reader, "species", founder.species, expect_float);
  read_named(reader, "properties", founder.properties, expect_float);
  reader.finish();
  return founder;
}

[[nodiscard]] JsonValue transition_json(const std::pair<std::string, Trigger>& transition) {
  const auto& trigger = transition.second;
  Members members;
  members.put("target", text(transition.first));
  members.put("neighbors", array_json(trigger.neighbors, text));
  members.put("probability", number(trigger.probability));
  put_expr(members, "condition", trigger.condition);
  return members.done();
}

[[nodiscard]] std::pair<std::string, Trigger> decode_transition(const JsonValue& value,
                                                                const JsonPath& path) {
  ObjectReader reader(value, path);
  auto target = expect_string(reader.require("target"), reader.at("target"));
  Trigger trigger;
  reader.read("neighbors", trigger.neighbors, decode_names);
  read_real(reader, "probability", trigger.probability);
  if (trigger.probability < 0.0F || trigger.probability > 1.0F) {
    fail(reader.at("probability"), "a probability must lie between zero and one");
  }
  read_expr(reader, "condition", trigger.condition);
  reader.finish();
  if (trigger.condition.has_value() != trigger.neighbors.empty()) {
    fail(path, "a transition fires on contact or on a condition");
  }
  return {std::move(target), std::move(trigger)};
}

[[nodiscard]] JsonValue partitions_json(const std::vector<std::vector<Property>>& partitions) {
  return array_json(partitions, [](const std::vector<Property>& group) {
    return array_json(group, [](const Property& property) { return text(property.name); });
  });
}

[[nodiscard]] std::vector<std::vector<Property>> decode_partitions(const JsonValue& value,
                                                                   const JsonPath& path) {
  return decode_array(value, path, [](const JsonValue& group, const JsonPath& group_path) {
    std::vector<Property> properties;
    for (auto& name : decode_names(group, group_path)) {
      properties.push_back({std::move(name)});
    }
    if (properties.empty()) {
      fail(group_path, "a partition needs at least one property");
    }
    return properties;
  });
}

[[nodiscard]] JsonValue strain_json(const StrainRules& rules,
                                    const std::vector<Founder>& founders) {
  Members members;
  members.put("name", text(rules.name));
  members.put("radius", number(rules.radius));
  put_expr(members, "growth", rules.growth);
  members.put("expression", named_json(rules.expression, expression_to_json));
  members.put("exchange", named_json(rules.exchange, expression_to_json));
  members.put("degradation", named_json(rules.degradation, expression_to_json));
  members.put("assignment", named_json(rules.assignment, expression_to_json));
  if (rules.division_length.has_value()) {
    members.put("divisionLength", distribution_json(*rules.division_length));
  }
  members.put("addsLength", JsonValue::boolean(rules.adds_length));
  put_expr(members, "divisionCondition", rules.division_condition);
  if (rules.jitter) {
    members.put("jitter", name_json(jitter_names[static_cast<std::size_t>(*rules.jitter)]));
  }
  put_orientation(members, rules.division_orientation);
  members.put("inheritance", named_json(rules.inheritance, distribution_json));
  members.put("partitions", partitions_json(rules.partitions));
  members.put("anchors", JsonValue::boolean(rules.anchors));
  put_expr(members, "death", rules.death);
  members.put("transitions", array_json(rules.transitions, transition_json));
  members.put("initialSpecies", named_json(rules.initial_species, distribution_json));
  members.put("initialProperties", named_json(rules.initial_properties, distribution_json));
  members.put("founders", array_json(founders, founder_json));
  return members.done();
}

struct DecodedStrain {
  StrainRules rules;
  std::vector<Founder> founders;
};

[[nodiscard]] DecodedStrain decode_strain(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  DecodedStrain strain;
  auto& rules = strain.rules;
  rules.name = expect_string(reader.require("name"), reader.at("name"));
  if (rules.name.empty()) {
    fail(reader.at("name"), "a strain needs a name");
  }
  read_real(reader, "radius", rules.radius);
  if (!(rules.radius > 0.0F)) {
    fail(reader.at("radius"), "a strain's radius must be positive");
  }
  read_expr(reader, "growth", rules.growth);
  read_named(reader, "expression", rules.expression, decode_expr);
  read_named(reader, "exchange", rules.exchange, decode_expr);
  read_named(reader, "degradation", rules.degradation, decode_expr);
  read_named(reader, "assignment", rules.assignment, decode_expr);
  if (const auto* length = reader.find("divisionLength"); length != nullptr) {
    rules.division_length = decode_distribution(*length, reader.at("divisionLength"));
  }
  read_flag(reader, "addsLength", rules.adds_length);
  read_expr(reader, "divisionCondition", rules.division_condition);
  read_orientation(reader, rules.division_orientation);
  if (const auto* jitter = reader.find("jitter"); jitter != nullptr) {
    const auto at = reader.at("jitter");
    if (rules.division_orientation) {
      fail(at, "choose either divisionOrientation or legacy jitter");
    }
    rules.jitter =
        static_cast<Jitter>(index_of(jitter_names, expect_string(*jitter, at), at, "jitter"));
  }
  read_named(reader, "inheritance", rules.inheritance, decode_distribution);
  reader.read("partitions", rules.partitions, decode_partitions);
  read_flag(reader, "anchors", rules.anchors);
  read_expr(reader, "death", rules.death);
  reader.read("transitions", rules.transitions, [](const JsonValue& items, const JsonPath& at) {
    return decode_array(items, at, decode_transition);
  });
  read_named(reader, "initialSpecies", rules.initial_species, decode_distribution);
  read_named(reader, "initialProperties", rules.initial_properties, decode_distribution);
  reader.read("founders", strain.founders, [](const JsonValue& items, const JsonPath& at) {
    return decode_array(items, at, decode_founder);
  });
  reader.finish();
  return strain;
}

// --- Devices ----------------------------------------------------------------

[[nodiscard]] JsonValue face_json(GridFace face) {
  return JsonValue::string(pascal_case(detail::boundary_names[static_cast<std::size_t>(face)]));
}

[[nodiscard]] GridFace decode_face(const JsonValue& value, const JsonPath& path) {
  const auto& name = expect_string(value, path);
  const auto snake = detail::snake_case(name);
  const auto found = std::ranges::find(detail::boundary_names, snake);
  if (found == detail::boundary_names.end() || pascal_case(snake) != name) {
    fail(path, "unknown grid face '" + name + "'");
  }
  return static_cast<GridFace>(found - detail::boundary_names.begin());
}

[[nodiscard]] JsonValue region_json(ConstraintRegion region) {
  return JsonValue::string(pascal_case(constraint_region_name(region)));
}

[[nodiscard]] ConstraintRegion decode_region(const JsonValue& value, const JsonPath& path) {
  const auto& name = expect_string(value, path);
  const auto region = parse_pascal(name, parse_constraint_region);
  if (!region.has_value()) {
    fail(path, "unknown constraint region '" + name + "'");
  }
  return *region;
}

[[nodiscard]] JsonValue port_json(const LayoutPort& port) {
  Members members;
  members.put("side", face_json(port.side));
  members.put("low", number(port.low));
  members.put("high", number(port.high));
  if (port.speed.has_value()) {
    members.put("speed", number(*port.speed));
  }
  members.put("pressure", number(port.pressure));
  members.put("schedule", JsonValue::object({
                              {"times", detail::floats_to_json(port.schedule.times)},
                              {"values", detail::floats_to_json(port.schedule.values)},
                              {"ramp", JsonValue::boolean(port.schedule.ramp)},
                          }));
  if (port.reservoir.has_value()) {
    members.put("reservoir", text(*port.reservoir));
  }
  members.put("media", named_json(port.media, number));
  return members.done();
}

[[nodiscard]] LayoutPort decode_port(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  LayoutPort port;
  reader.read("side", port.side, decode_face);
  port.low = expect_float(reader.require("low"), reader.at("low"));
  port.high = expect_float(reader.require("high"), reader.at("high"));
  if (const auto* speed = reader.find("speed"); speed != nullptr) {
    port.speed = expect_float(*speed, reader.at("speed"));
  }
  read_real(reader, "pressure", port.pressure);
  if (const auto* schedule = reader.find("schedule"); schedule != nullptr) {
    const auto schedule_path = reader.at("schedule");
    ObjectReader schedule_reader(*schedule, schedule_path);
    schedule_reader.read("times", port.schedule.times, detail::expect_floats);
    schedule_reader.read("values", port.schedule.values, detail::expect_floats);
    read_flag(schedule_reader, "ramp", port.schedule.ramp);
    schedule_reader.finish();
    try {
      port.schedule.validate();
    } catch (const ModelError& error) {
      fail(schedule_path, error.what());
    }
  }
  if (const auto* reservoir = reader.find("reservoir"); reservoir != nullptr) {
    port.reservoir = expect_string(*reservoir, reader.at("reservoir"));
  }
  read_named(reader, "media", port.media, expect_float);
  reader.finish();
  return port;
}

struct DeviceEncoder {
  [[nodiscard]] JsonValue operator()(const Substrate&) const {
    return JsonValue::object({{"type", name_json("Substrate")}});
  }

  [[nodiscard]] JsonValue operator()(const TrapChannel& device) const {
    Members members;
    members.put("type", name_json("TrapChannel"));
    members.put("trap", vec3_to_json(device.trap));
    members.put("channelWidth", number(device.channel_width));
    if (device.channel_length != 0.0F) {
      members.put("channelLength", number(device.channel_length));
    }
    members.put("wallThickness", number(device.wall_thickness));
    return members.done();
  }

  [[nodiscard]] JsonValue operator()(const BiopixelTrap& device) const {
    return JsonValue::object({
        {"type", name_json("BiopixelTrap")},
        {"trapDepth", number(device.trap_depth)},
        {"trapWidth", number(device.trap_width)},
        {"trapHeight", number(device.trap_height)},
        {"channelWidth", number(device.channel_width)},
        {"channelHeight", number(device.channel_height)},
        {"channelLength", number(device.channel_length)},
        {"wallThickness", number(device.wall_thickness)},
    });
  }

  [[nodiscard]] JsonValue operator()(const Layout& device) const {
    return JsonValue::object({
        {"type", name_json("Layout")},
        {"boxes", array_json(device.boxes,
                             [](const FluidBox& box) {
                               return JsonValue::object({{"low", vec3_to_json(box.low)},
                                                         {"high", vec3_to_json(box.high)}});
                             })},
        {"size", JsonValue::array({number(device.size[0]), number(device.size[1])})},
        {"inlet", face_json(device.inlet)},
        {"wallThickness", number(device.wall_thickness)},
        {"ports", array_json(device.ports, port_json)},
        {"resolvedFlow", JsonValue::boolean(device.resolved_flow)},
    });
  }

  [[nodiscard]] JsonValue operator()(const Dish& device) const {
    return JsonValue::object({
        {"type", name_json("Dish")},
        {"radius", number(device.radius)},
        {"height", number(device.height)},
        {"center", vec3_to_json(device.center)},
    });
  }

  [[nodiscard]] JsonValue operator()(const Chamber& device) const {
    Members members;
    members.put("type", name_json("Chamber"));
    members.put("planes", array_json(device.planes, [](const PlaneConstraintInit& plane) {
                  return JsonValue::object({
                      {"point", vec3_to_json(plane.point)},
                      {"inwardNormal", vec3_to_json(plane.inward_normal)},
                      {"coefficient", number(plane.coefficient)},
                  });
                }));
    members.put("spheres", array_json(device.spheres, [](const SphereConstraintInit& sphere) {
                  return JsonValue::object({
                      {"center", vec3_to_json(sphere.center)},
                      {"radius", number(sphere.radius)},
                      {"coefficient", number(sphere.coefficient)},
                      {"allowedRegion", region_json(sphere.allowed_region)},
                  });
                }));
    members.put("boxes", array_json(device.boxes, [](const BoxConstraintInit& box) {
                  return JsonValue::object({
                      {"center", vec3_to_json(box.center)},
                      {"halfExtents", vec3_to_json(box.half_extents)},
                      {"coefficient", number(box.coefficient)},
                      {"allowedRegion", region_json(box.allowed_region)},
                  });
                }));
    members.put("cylinders",
                array_json(device.cylinders, [](const CylinderConstraintInit& cylinder) {
                  return JsonValue::object({
                      {"center", vec3_to_json(cylinder.center)},
                      {"radius", number(cylinder.radius)},
                      {"halfHeight", number(cylinder.half_height)},
                      {"coefficient", number(cylinder.coefficient)},
                      {"allowedRegion", region_json(cylinder.allowed_region)},
                  });
                }));
    if (device.lattice.has_value()) {
      members.put("lattice", JsonValue::object({
                                 {"origin", vec3_to_json(device.lattice->origin)},
                                 {"shape", JsonValue::array({
                                               count_json(device.lattice->shape.x),
                                               count_json(device.lattice->shape.y),
                                               count_json(device.lattice->shape.z),
                                           })},
                                 {"spacing", vec3_to_json(device.lattice->spacing)},
                             }));
    }
    members.put("wallsBlockSignals", JsonValue::boolean(device.walls_block_signals));
    members.put("yFlowFaces", JsonValue::boolean(device.y_flow_faces));
    return members.done();
  }
};

[[nodiscard]] Lattice decode_lattice(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  Lattice lattice;
  read_vec3(reader, "origin", lattice.origin);
  const auto shape_path = reader.at("shape");
  const auto& shape = expect_array(reader.require("shape"), shape_path);
  if (shape.size() != 3) {
    fail(shape_path, "expected exactly three values");
  }
  const auto sites = [&](std::size_t axis) {
    return static_cast<std::uint32_t>(expect_count(shape[axis], shape_path[axis], 1, uint32_max));
  };
  lattice.shape = {.x = sites(0), .y = sites(1), .z = sites(2)};
  read_vec3(reader, "spacing", lattice.spacing);
  reader.finish();
  return lattice;
}

[[nodiscard]] PlaneConstraintInit decode_plane(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  PlaneConstraintInit plane;
  read_vec3(reader, "point", plane.point);
  read_vec3(reader, "inwardNormal", plane.inward_normal);
  read_real(reader, "coefficient", plane.coefficient);
  reader.finish();
  return plane;
}

[[nodiscard]] SphereConstraintInit decode_sphere(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  SphereConstraintInit sphere;
  read_vec3(reader, "center", sphere.center);
  read_real(reader, "radius", sphere.radius);
  read_real(reader, "coefficient", sphere.coefficient);
  reader.read("allowedRegion", sphere.allowed_region, decode_region);
  reader.finish();
  return sphere;
}

[[nodiscard]] BoxConstraintInit decode_box(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  BoxConstraintInit box;
  read_vec3(reader, "center", box.center);
  read_vec3(reader, "halfExtents", box.half_extents);
  read_real(reader, "coefficient", box.coefficient);
  reader.read("allowedRegion", box.allowed_region, decode_region);
  reader.finish();
  return box;
}

[[nodiscard]] CylinderConstraintInit decode_cylinder(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  CylinderConstraintInit cylinder;
  read_vec3(reader, "center", cylinder.center);
  read_real(reader, "radius", cylinder.radius);
  read_real(reader, "halfHeight", cylinder.half_height);
  read_real(reader, "coefficient", cylinder.coefficient);
  reader.read("allowedRegion", cylinder.allowed_region, decode_region);
  reader.finish();
  return cylinder;
}

// Reads a member that is an array, decoding each item.
template <typename Item, typename Decode>
void read_items(ObjectReader& reader, std::string_view key, std::vector<Item>& target,
                Decode&& decode) {
  if (const auto* member = reader.find(key); member != nullptr) {
    target = decode_array(*member, reader.at(key), decode);
  }
}

[[nodiscard]] Chamber decode_chamber(ObjectReader& reader) {
  Chamber chamber;
  read_items(reader, "planes", chamber.planes, decode_plane);
  read_items(reader, "spheres", chamber.spheres, decode_sphere);
  read_items(reader, "boxes", chamber.boxes, decode_box);
  read_items(reader, "cylinders", chamber.cylinders, decode_cylinder);
  if (const auto* lattice = reader.find("lattice"); lattice != nullptr) {
    chamber.lattice = decode_lattice(*lattice, reader.at("lattice"));
  }
  read_flag(reader, "wallsBlockSignals", chamber.walls_block_signals);
  read_flag(reader, "yFlowFaces", chamber.y_flow_faces);
  return chamber;
}

[[nodiscard]] FluidBox decode_fluid_box(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  FluidBox box{
      .low = expect_vec3(reader.require("low"), reader.at("low")),
      .high = expect_vec3(reader.require("high"), reader.at("high")),
  };
  reader.finish();
  return box;
}

[[nodiscard]] Layout decode_layout(ObjectReader& reader, float port_tolerance) {
  Layout layout;
  // A layout has no fluid and no window to default to.
  layout.boxes = decode_array(reader.require("boxes"), reader.at("boxes"), decode_fluid_box);
  const auto size_path = reader.at("size");
  const auto& size = expect_array(reader.require("size"), size_path);
  if (size.size() != 2) {
    fail(size_path, "expected exactly two values");
  }
  layout.size = {expect_float(size[0], size_path[0]), expect_float(size[1], size_path[1])};
  reader.read("inlet", layout.inlet, decode_face);
  read_real(reader, "wallThickness", layout.wall_thickness);
  read_items(reader, "ports", layout.ports, decode_port);
  read_flag(reader, "resolvedFlow", layout.resolved_flow);
  layout.flow_tolerance = port_tolerance;
  return layout;
}

// A layout's port tolerance is a numerical setting, stated apart from the
// device and passed in here.
[[nodiscard]] Device decode_device(const JsonValue& value, const JsonPath& path,
                                   float port_tolerance) {
  ObjectReader reader(value, path);
  const auto& type = expect_string(reader.require("type"), reader.at("type"));
  Device device;
  if (type == "TrapChannel") {
    TrapChannel trap;
    read_vec3(reader, "trap", trap.trap);
    read_real(reader, "channelWidth", trap.channel_width);
    if (const auto* length = reader.find("channelLength"); length != nullptr) {
      trap.channel_length = expect_float(*length, reader.at("channelLength"));
      if (!(trap.channel_length > 0.0F)) {
        fail(reader.at("channelLength"),
             "a channel's length must be positive; leave it out for six trap widths");
      }
    }
    read_real(reader, "wallThickness", trap.wall_thickness);
    device = trap;
  } else if (type == "BiopixelTrap") {
    BiopixelTrap trap;
    read_real(reader, "trapDepth", trap.trap_depth);
    read_real(reader, "trapWidth", trap.trap_width);
    read_real(reader, "trapHeight", trap.trap_height);
    read_real(reader, "channelWidth", trap.channel_width);
    read_real(reader, "channelHeight", trap.channel_height);
    read_real(reader, "channelLength", trap.channel_length);
    read_real(reader, "wallThickness", trap.wall_thickness);
    device = trap;
  } else if (type == "Dish") {
    Dish dish;
    read_real(reader, "radius", dish.radius);
    read_real(reader, "height", dish.height);
    read_vec3(reader, "center", dish.center);
    device = dish;
  } else if (type == "Layout") {
    device = decode_layout(reader, port_tolerance);
  } else if (type == "Substrate") {
    device = Substrate{};
  } else if (type == "Chamber") {
    device = decode_chamber(reader);
  } else {
    fail(reader.at("type"), "unknown device '" + type + "'");
  }
  reader.finish();
  return device;
}

// --- Numerics ---------------------------------------------------------------

// The numerical settings of a model document, gathered before the values
// they belong to are assembled.
struct Numerics {
  std::optional<float> time_step;
  std::optional<Vec3> spacing;
  SignalIntegrationKind integration{Environment{}.integration()};
  SignalAdvectionKind advection{Environment{}.advection()};
  SignalSolveParameters solver{};
  // The contact solve's members of the mechanics.
  Mechanics contact{};
  std::uint64_t resolve_interval{ModelDefinition{}.flow_resolve_interval};
  float flow_tolerance{FlowFeedback{}.tolerance};
  std::uint32_t flow_max_iterations{FlowFeedback{}.max_iterations};
  float port_tolerance{Layout{}.flow_tolerance};
  std::uint64_t degradation_interval{ModelDefinition{}.degradation_interval};
};

[[nodiscard]] Numerics numerics_of(const ModelDefinition& definition) {
  const auto& environment = definition.environment;
  Numerics numerics;
  numerics.time_step = definition.time_step;
  numerics.spacing = environment.spacing();
  numerics.integration = environment.integration();
  numerics.advection = environment.advection();
  numerics.solver = environment.solver();
  numerics.contact = definition.mechanics.value_or(Mechanics{});
  numerics.resolve_interval = definition.flow_resolve_interval;
  numerics.flow_tolerance = definition.flow_feedback.tolerance;
  numerics.flow_max_iterations = definition.flow_feedback.max_iterations;
  numerics.degradation_interval = definition.degradation_interval;
  if (const auto* layout = std::get_if<Layout>(&environment.device()); layout != nullptr) {
    numerics.port_tolerance = layout->flow_tolerance;
  }
  return numerics;
}

[[nodiscard]] JsonValue numerics_json(const Numerics& numerics) {
  Members members;
  if (numerics.time_step.has_value()) {
    members.put("timeStep", number(*numerics.time_step));
  }
  Members lattice;
  if (numerics.spacing.has_value()) {
    lattice.put("spacing", vec3_to_json(*numerics.spacing));
  }
  members.put("lattice", lattice.done());
  members.put(
      "signals",
      JsonValue::object({
          {"integration",
           JsonValue::string(pascal_case(signal_integration_kind_name(numerics.integration)))},
          {"advection",
           JsonValue::string(pascal_case(signal_advection_kind_name(numerics.advection)))},
          {"solver", JsonValue::object({
                         {"maxIterations", count_json(numerics.solver.max_iterations)},
                         {"absoluteTolerance", number(numerics.solver.absolute_tolerance)},
                         {"relativeTolerance", number(numerics.solver.relative_tolerance)},
                     })},
      }));
  const auto& contact = numerics.contact;
  members.put("contact",
              JsonValue::object({
                  {"overlapTolerance", number(contact.overlap_tolerance)},
                  {"candidateMargin", number(contact.candidate_margin)},
                  {"maxOverlapRecovery", number(contact.max_overlap_recovery)},
                  {"maxGrowthFraction", number(contact.max_growth_fraction)},
                  {"maxIterations", count_json(contact.max_iterations)},
                  {"maxRefinements", count_json(contact.max_refinements)},
                  {"maxStepHalvings", count_json(contact.max_step_halvings)},
                  {"parallelSineThreshold", number(contact.contact_parallel_sine_threshold)},
                  {"contactDegeneracyEpsilon", number(contact.contact_degeneracy_epsilon)},
                  {"constraintDegeneracyEpsilon", number(contact.constraint_degeneracy_epsilon)},
              }));
  members.put("flow", JsonValue::object({
                          {"resolveInterval", count_json(numerics.resolve_interval)},
                          {"tolerance", number(numerics.flow_tolerance)},
                          {"maxIterations", count_json(numerics.flow_max_iterations)},
                          {"portTolerance", number(numerics.port_tolerance)},
                      }));
  members.put("degradation",
              JsonValue::object({{"interval", count_json(numerics.degradation_interval)}}));
  return members.done();
}

[[nodiscard]] float decode_time_step(const JsonValue& value, const JsonPath& path) {
  const float step = expect_float(value, path);
  if (!(step > 0.0F)) {
    fail(path, "a time step must be positive");
  }
  return step;
}

[[nodiscard]] SignalIntegrationKind decode_integration(const JsonValue& value,
                                                       const JsonPath& path) {
  const auto& name = expect_string(value, path);
  const auto parsed = parse_pascal(name, parse_signal_integration_kind);
  if (!parsed.has_value()) {
    fail(path, "unknown signal integration '" + name + "'");
  }
  return *parsed;
}

[[nodiscard]] SignalAdvectionKind decode_advection(const JsonValue& value, const JsonPath& path) {
  const auto& name = expect_string(value, path);
  const auto parsed = parse_pascal(name, parse_signal_advection_kind);
  if (!parsed.has_value()) {
    fail(path, "unknown signal advection '" + name + "'");
  }
  return *parsed;
}

[[nodiscard]] Numerics decode_numerics(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  Numerics numerics;
  if (const auto* step = reader.find("timeStep"); step != nullptr) {
    numerics.time_step = decode_time_step(*step, reader.at("timeStep"));
  }
  if (const auto* lattice = reader.find("lattice"); lattice != nullptr) {
    ObjectReader lattice_reader(*lattice, reader.at("lattice"));
    if (const auto* spacing = lattice_reader.find("spacing"); spacing != nullptr) {
      numerics.spacing = expect_vec3(*spacing, lattice_reader.at("spacing"));
    }
    lattice_reader.finish();
  }
  if (const auto* signals = reader.find("signals"); signals != nullptr) {
    ObjectReader signals_reader(*signals, reader.at("signals"));
    signals_reader.read("integration", numerics.integration, decode_integration);
    signals_reader.read("advection", numerics.advection, decode_advection);
    if (const auto* solver = signals_reader.find("solver"); solver != nullptr) {
      ObjectReader solver_reader(*solver, signals_reader.at("solver"));
      read_count(solver_reader, "maxIterations", numerics.solver.max_iterations, 1, uint32_max);
      read_real(solver_reader, "absoluteTolerance", numerics.solver.absolute_tolerance);
      read_real(solver_reader, "relativeTolerance", numerics.solver.relative_tolerance);
      solver_reader.finish();
    }
    signals_reader.finish();
  }
  if (const auto* contact = reader.find("contact"); contact != nullptr) {
    ObjectReader contact_reader(*contact, reader.at("contact"));
    auto& held = numerics.contact;
    read_real(contact_reader, "overlapTolerance", held.overlap_tolerance);
    read_real(contact_reader, "candidateMargin", held.candidate_margin);
    read_real(contact_reader, "maxOverlapRecovery", held.max_overlap_recovery);
    read_real(contact_reader, "maxGrowthFraction", held.max_growth_fraction);
    read_count(contact_reader, "maxIterations", held.max_iterations, 0, uint32_max);
    read_count(contact_reader, "maxRefinements", held.max_refinements, 0, uint32_max);
    read_count(contact_reader, "maxStepHalvings", held.max_step_halvings, 0, uint32_max);
    read_real(contact_reader, "parallelSineThreshold", held.contact_parallel_sine_threshold);
    read_real(contact_reader, "contactDegeneracyEpsilon", held.contact_degeneracy_epsilon);
    read_real(contact_reader, "constraintDegeneracyEpsilon", held.constraint_degeneracy_epsilon);
    contact_reader.finish();
  }
  if (const auto* flow = reader.find("flow"); flow != nullptr) {
    ObjectReader flow_reader(*flow, reader.at("flow"));
    read_count(flow_reader, "resolveInterval", numerics.resolve_interval, 0, max_safe_integer);
    read_real(flow_reader, "tolerance", numerics.flow_tolerance);
    read_count(flow_reader, "maxIterations", numerics.flow_max_iterations, 1, uint32_max);
    read_real(flow_reader, "portTolerance", numerics.port_tolerance);
    flow_reader.finish();
  }
  if (const auto* degradation = reader.find("degradation"); degradation != nullptr) {
    ObjectReader degradation_reader(*degradation, reader.at("degradation"));
    read_count(degradation_reader, "interval", numerics.degradation_interval, 1, max_safe_integer);
    degradation_reader.finish();
  }
  reader.finish();
  return numerics;
}

// --- Environment ------------------------------------------------------------

[[nodiscard]] JsonValue medium_json(const std::pair<Signal, Medium>& entry) {
  const auto& medium = entry.second;
  return JsonValue::object({
      {"signal", text(entry.first.name)},
      {"diffusion", number(medium.diffusion)},
      {"inlet", JsonValue::object({
                    {"initial", number(medium.inlet.initial)},
                    {"times", detail::floats_to_json(medium.inlet.times)},
                    {"values", detail::floats_to_json(medium.inlet.values)},
                    {"ramp", JsonValue::boolean(medium.inlet.ramp)},
                })},
      {"outlet", number(medium.outlet)},
      {"initial", number(medium.initial)},
  });
}

[[nodiscard]] JsonValue environment_json(const Environment& environment) {
  Members members;
  members.put("device", std::visit(DeviceEncoder{}, environment.device()));
  members.put("fluid", JsonValue::object({
                           {"viscosity", number(environment.fluid().viscosity)},
                           {"density", number(environment.fluid().density)},
                       }));
  const auto& adhesion = environment.surface().adhesion;
  members.put("surface",
              JsonValue::object({
                  {"friction", number(environment.surface().friction)},
                  {"adhesion", JsonValue::object({
                                   {"strength", number(adhesion.strength)},
                                   {"stiffness", number(adhesion.stiffness)},
                                   {"reach", number(adhesion.reach)},
                                   {"bindingRate", number(adhesion.binding_rate)},
                                   {"unbindingRate", number(adhesion.unbinding_rate)},
                                   {"forceScale", number(adhesion.force_scale)},
                                   {"sites", JsonValue::integer(std::int64_t{adhesion.sites})},
                               })},
              }));
  members.put("flowSpeed", number(environment.flow_speed()));
  members.put("reservoirs", array_json(environment.reservoirs(), [](const Reservoir& reservoir) {
                return JsonValue::object({
                    {"name", text(reservoir.name)},
                    {"volume", number(reservoir.volume)},
                    {"initial", named_json(reservoir.initial, number)},
                    {"feedFlow", number(reservoir.feed_flow)},
                    {"feed", named_json(reservoir.feed, number)},
                });
              }));
  members.put("media", array_json(environment.media(), medium_json));
  put_expr(members, "removal", environment.removal());
  return members.done();
}

// Runs one step of assembling a value and reports what it rejects at the
// path of the member it came from.
template <typename Step>
void at_path(const JsonPath& path, Step&& step) {
  try {
    step();
  } catch (const JsonError&) {
    throw;
  } catch (const std::invalid_argument& error) {
    fail(path, error.what());
  }
}

[[nodiscard]] InletSchedule decode_inlet(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  float initial = 0.0F;
  std::vector<float> times;
  std::vector<float> values;
  bool ramp = false;
  read_real(reader, "initial", initial);
  reader.read("times", times, detail::expect_floats);
  reader.read("values", values, detail::expect_floats);
  read_flag(reader, "ramp", ramp);
  reader.finish();
  InletSchedule schedule;
  at_path(path,
          [&] { schedule = InletSchedule(initial, std::move(times), std::move(values), ramp); });
  return schedule;
}

[[nodiscard]] Environment decode_environment(const JsonValue* value, const JsonPath& path,
                                             float port_tolerance) {
  if (value == nullptr) {
    return Environment{};
  }
  ObjectReader reader(*value, path);
  Environment environment;
  if (const auto* device = reader.find("device"); device != nullptr) {
    environment = std::visit([](auto held) { return Environment(std::move(held)); },
                             decode_device(*device, reader.at("device"), port_tolerance));
  }
  if (const auto* fluid = reader.find("fluid"); fluid != nullptr) {
    const auto fluid_path = reader.at("fluid");
    ObjectReader fluid_reader(*fluid, fluid_path);
    Fluid held;
    read_real(fluid_reader, "viscosity", held.viscosity);
    read_real(fluid_reader, "density", held.density);
    fluid_reader.finish();
    if (held.viscosity <= 0.0F) {
      fail(fluid_reader.at("viscosity"), "a fluid needs a positive viscosity");
    }
    if (held.density < 0.0F) {
      fail(fluid_reader.at("density"), "a fluid needs a density that is not negative");
    }
    at_path(fluid_path, [&] { environment.with_fluid(held); });
  }
  if (const auto* surface = reader.find("surface"); surface != nullptr) {
    const auto surface_path = reader.at("surface");
    ObjectReader surface_reader(*surface, surface_path);
    Surface held;
    read_real(surface_reader, "friction", held.friction);
    if (const auto* adhesion = surface_reader.find("adhesion"); adhesion != nullptr) {
      const auto adhesion_path = surface_reader.at("adhesion");
      ObjectReader adhesion_reader(*adhesion, adhesion_path);
      read_real(adhesion_reader, "strength", held.adhesion.strength);
      read_real(adhesion_reader, "stiffness", held.adhesion.stiffness);
      read_real(adhesion_reader, "reach", held.adhesion.reach);
      read_real(adhesion_reader, "bindingRate", held.adhesion.binding_rate);
      read_real(adhesion_reader, "unbindingRate", held.adhesion.unbinding_rate);
      read_real(adhesion_reader, "forceScale", held.adhesion.force_scale);
      read_count(adhesion_reader, "sites", held.adhesion.sites, 1, max_adhesion_sites);
      adhesion_reader.finish();
      if (held.adhesion.stiffness <= 0.0F) {
        fail(adhesion_reader.at("stiffness"), "a link's stiffness is positive");
      }
      const std::array<std::pair<std::string_view, float>, 5> not_negative{{
          {"strength", held.adhesion.strength},
          {"reach", held.adhesion.reach},
          {"bindingRate", held.adhesion.binding_rate},
          {"unbindingRate", held.adhesion.unbinding_rate},
          {"forceScale", held.adhesion.force_scale},
      }};
      for (const auto& [name, value] : not_negative) {
        if (value < 0.0F) {
          fail(adhesion_reader.at(name),
               "an adhesion's strength, reach, rates, and force scale are not negative");
        }
      }
    }
    surface_reader.finish();
    if (held.friction < 0.0F) {
      fail(surface_reader.at("friction"), "a surface needs a friction that is not negative");
    }
    at_path(surface_path, [&] { environment.with_surface(held); });
  }
  if (const auto* speed = reader.find("flowSpeed"); speed != nullptr) {
    const auto speed_path = reader.at("flowSpeed");
    const float held = expect_float(*speed, speed_path);
    at_path(speed_path, [&] { environment.flowing(held); });
  }
  if (const auto* media = reader.find("media"); media != nullptr) {
    const auto media_path = reader.at("media");
    const auto& items = expect_array(*media, media_path);
    std::vector<std::string> seen;
    for (std::size_t index = 0; index < items.size(); ++index) {
      const auto item_path = media_path[index];
      ObjectReader item_reader(items[index], item_path);
      auto name = expect_string(item_reader.require("signal"), item_reader.at("signal"));
      if (std::ranges::find(seen, name) != seen.end()) {
        fail(item_reader.at("signal"), "'" + name + "' is named twice");
      }
      seen.push_back(name);
      Medium medium;
      read_real(item_reader, "diffusion", medium.diffusion);
      item_reader.read("inlet", medium.inlet, decode_inlet);
      read_real(item_reader, "outlet", medium.outlet);
      read_real(item_reader, "initial", medium.initial);
      item_reader.finish();
      at_path(item_path, [&] { environment.carrying(Signal{std::move(name)}, medium); });
    }
  }
  if (const auto* reservoirs = reader.find("reservoirs"); reservoirs != nullptr) {
    const auto reservoirs_path = reader.at("reservoirs");
    const auto& items = expect_array(*reservoirs, reservoirs_path);
    std::vector<std::string> seen;
    for (std::size_t index = 0; index < items.size(); ++index) {
      const auto item_path = reservoirs_path[index];
      ObjectReader item_reader(items[index], item_path);
      Reservoir reservoir;
      reservoir.name = expect_string(item_reader.require("name"), item_reader.at("name"));
      if (std::ranges::find(seen, reservoir.name) != seen.end()) {
        fail(item_reader.at("name"), "'" + reservoir.name + "' is named twice");
      }
      seen.push_back(reservoir.name);
      reservoir.volume = expect_float(item_reader.require("volume"), item_reader.at("volume"));
      read_named(item_reader, "initial", reservoir.initial, expect_float);
      read_real(item_reader, "feedFlow", reservoir.feed_flow);
      read_named(item_reader, "feed", reservoir.feed, expect_float);
      item_reader.finish();
      at_path(item_path, [&] { environment.with_reservoir(std::move(reservoir)); });
    }
  }
  if (const auto* removal = reader.find("removal"); removal != nullptr) {
    environment.removing_cells_where(decode_expr(*removal, reader.at("removal")));
  }
  reader.finish();
  return environment;
}

// --- Mechanics --------------------------------------------------------------

[[nodiscard]] JsonValue mechanics_json(const std::optional<Mechanics>& mechanics) {
  const Mechanics held = mechanics.value_or(Mechanics{});
  Members members;
  members.put("enabled", JsonValue::boolean(mechanics.has_value()));
  members.put("contactStiffness", number(held.contact_stiffness));
  members.put("wallStiffness", number(held.wall_stiffness));
  members.put("axialStiffness", number(held.axial_stiffness));
  members.put("load", JsonValue::object({
                          {"type", name_json(load_types[static_cast<std::size_t>(held.load.law)])},
                          {"sensitivity", number(held.load.sensitivity)},
                          {"freeLoad", number(held.load.free_load)},
                          {"stallLoad", number(held.load.stall_load)},
                      }));
  if (held.mechanics_version == 2) {
    members.put("version", count_json(held.mechanics_version));
    members.put("pairResistance", number(held.pair_resistance));
    members.put("roofModulus", number(held.roof_modulus));
    members.put("roofPoissonRatio", number(held.roof_poisson_ratio));
    members.put("roofFootprint", number(held.roof_footprint));
    members.put("roofFriction", number(held.roof_friction));
  }
  return members.done();
}

// Reads the physical members into mechanics that already hold the contact
// solve's settings, and says whether mechanics are enabled.
[[nodiscard]] bool decode_mechanics(const JsonValue* value, const JsonPath& path,
                                    Mechanics& mechanics) {
  if (value == nullptr) {
    return true;
  }
  ObjectReader reader(*value, path);
  bool enabled = true;
  read_flag(reader, "enabled", enabled);
  read_count(reader, "version", mechanics.mechanics_version, 1, 2);
  if (mechanics.mechanics_version == 2) {
    if (!enabled) fail(path, "mechanics version 2 requires enabled mechanics");
    read_real(reader, "pairResistance", mechanics.pair_resistance);
    read_real(reader, "roofModulus", mechanics.roof_modulus);
    read_real(reader, "roofPoissonRatio", mechanics.roof_poisson_ratio);
    read_real(reader, "roofFootprint", mechanics.roof_footprint);
    read_real(reader, "roofFriction", mechanics.roof_friction);
  }
  read_real(reader, "contactStiffness", mechanics.contact_stiffness);
  read_real(reader, "wallStiffness", mechanics.wall_stiffness);
  read_real(reader, "axialStiffness", mechanics.axial_stiffness);
  if (const auto* load = reader.find("load"); load != nullptr) {
    ObjectReader load_reader(*load, reader.at("load"));
    load_reader.read("type", mechanics.load.law, [](const JsonValue& law, const JsonPath& at) {
      return static_cast<GrowthLoadLaw>(
          index_of(load_types, expect_string(law, at), at, "growth load response"));
    });
    read_real(load_reader, "sensitivity", mechanics.load.sensitivity);
    read_real(load_reader, "freeLoad", mechanics.load.free_load);
    read_real(load_reader, "stallLoad", mechanics.load.stall_load);
    load_reader.finish();
  }
  reader.finish();
  return enabled;
}

// --- Descriptive members ----------------------------------------------------

[[nodiscard]] bool is_digit(char letter) noexcept {
  return letter >= '0' && letter <= '9';
}

// An absolute URI: a scheme, a colon, and something after it, with no
// whitespace or control characters.
[[nodiscard]] bool is_uri(std::string_view value) noexcept {
  const auto colon = value.find(':');
  if (colon == std::string_view::npos || colon == 0 || colon + 1 == value.size() ||
      !((value.front() >= 'a' && value.front() <= 'z') ||
        (value.front() >= 'A' && value.front() <= 'Z'))) {
    return false;
  }
  for (const char letter : value.substr(0, colon)) {
    if (!alphanumeric(letter) && letter != '+' && letter != '-' && letter != '.') {
      return false;
    }
  }
  return std::ranges::all_of(value, [](char letter) {
    return static_cast<unsigned char>(letter) > 0x20U && letter != 0x7F;
  });
}

// An ORCID identifier as its URL, https://orcid.org/0000-0000-0000-000X.
[[nodiscard]] bool is_orcid(std::string_view value) noexcept {
  constexpr std::string_view prefix = "https://orcid.org/";
  if (!value.starts_with(prefix) || value.size() != prefix.size() + 19) {
    return false;
  }
  value.remove_prefix(prefix.size());
  for (std::size_t index = 0; index < value.size(); ++index) {
    const char letter = value[index];
    if (index % 5 == 4) {
      if (letter != '-') {
        return false;
      }
    } else if (!is_digit(letter) && !(index == 18 && letter == 'X')) {
      return false;
    }
  }
  return true;
}

[[nodiscard]] bool matches_shape(std::string_view value, std::string_view shape) noexcept {
  if (value.size() < shape.size()) {
    return false;
  }
  for (std::size_t index = 0; index < shape.size(); ++index) {
    if (shape[index] == 'd' ? !is_digit(value[index]) : value[index] != shape[index]) {
      return false;
    }
  }
  return true;
}

// An RFC 3339 date and time, such as 2026-11-28T09:30:00Z.
[[nodiscard]] bool is_timestamp(std::string_view value) noexcept {
  constexpr std::string_view shape = "dddd-dd-ddTdd:dd:dd";
  if (!matches_shape(value, shape)) {
    return false;
  }
  value.remove_prefix(shape.size());
  if (value.starts_with('.')) {
    value.remove_prefix(1);
    std::size_t digits = 0;
    while (digits < value.size() && is_digit(value[digits])) {
      ++digits;
    }
    if (digits == 0) {
      return false;
    }
    value.remove_prefix(digits);
  }
  if (value == "Z") {
    return true;
  }
  return value.size() == 6 && (value.front() == '+' || value.front() == '-') &&
         matches_shape(value.substr(1), "dd:dd");
}

[[nodiscard]] JsonValue decode_uris(const JsonValue& value, const JsonPath& path) {
  const auto& items = expect_array(value, path);
  for (std::size_t index = 0; index < items.size(); ++index) {
    if (!is_uri(expect_string(items[index], path[index]))) {
      fail(path[index], "expected an absolute URI");
    }
  }
  return value;
}

[[nodiscard]] JsonValue decode_author(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  Members members;
  const auto& family = expect_string(reader.require("familyName"), reader.at("familyName"));
  if (family.empty()) {
    fail(reader.at("familyName"), "an author needs a family name");
  }
  members.put("familyName", text(family));
  for (const std::string_view key : {"givenName", "affiliation", "orcid"}) {
    if (const auto* member = reader.find(key); member != nullptr) {
      const auto& held = expect_string(*member, reader.at(key));
      if (key == "orcid" && !is_orcid(held)) {
        fail(reader.at(key), "expected an ORCID URL such as https://orcid.org/0000-0002-1825-0097");
      }
      if (!held.empty()) {
        members.put(key, text(held));
      }
    }
  }
  reader.finish();
  return members.done();
}

}  // namespace

namespace detail {

JsonValue decode_about(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  Members members;
  if (const auto* authors = reader.find("authors"); authors != nullptr) {
    const auto authors_path = reader.at("authors");
    const auto& items = expect_array(*authors, authors_path);
    if (!items.empty()) {
      JsonValue::Array held;
      for (std::size_t index = 0; index < items.size(); ++index) {
        held.push_back(decode_author(items[index], authors_path[index]));
      }
      members.put("authors", JsonValue::array(std::move(held)));
    }
  }
  if (const auto* license = reader.find("license"); license != nullptr) {
    const auto& held = expect_string(*license, reader.at("license"));
    const auto allowed = [](char letter) {
      return alphanumeric(letter) || letter == '.' || letter == '+' || letter == '-' ||
             letter == '(' || letter == ')' || letter == ' ';
    };
    if (!std::ranges::all_of(held, allowed)) {
      fail(reader.at("license"), "expected an SPDX license identifier or expression");
    }
    if (!held.empty()) {
      members.put("license", text(held));
    }
  }
  for (const std::string_view key : {"citations", "derivedFrom"}) {
    if (const auto* uris = reader.find(key); uris != nullptr) {
      auto held = decode_uris(*uris, reader.at(key));
      if (!held.as_array().empty()) {
        members.put(key, std::move(held));
      }
    }
  }
  for (const std::string_view key : {"created", "modified"}) {
    if (const auto* stamp = reader.find(key); stamp != nullptr) {
      const auto& held = expect_string(*stamp, reader.at(key));
      if (!is_timestamp(held)) {
        fail(reader.at(key), "expected an RFC 3339 date and time such as 2026-11-28T09:30:00Z");
      }
      members.put(key, text(held));
    }
  }
  if (const auto* generator = reader.find("generator"); generator != nullptr) {
    const auto& held = expect_string(*generator, reader.at("generator"));
    if (!held.empty()) {
      members.put("generator", text(held));
    }
  }
  reader.finish();
  return members.done();
}

void check_reference(const ModelReference& reference, const JsonPath& path) {
  if ((reference.subject == ReferenceSubject::model) != reference.name.empty()) {
    fail(path["subject"], reference.subject == ReferenceSubject::model
                              ? "a reference to the model names nothing else"
                              : "a reference needs the name of what it is about");
  }
  if (std::ranges::find(qualifiers, reference.qualifier) == qualifiers.end()) {
    fail(path["qualifier"], "unknown qualifier '" + reference.qualifier + "'");
  }
  if (!is_uri(reference.resource)) {
    fail(path["resource"], "expected an absolute URI");
  }
}

bool is_resource_name(std::string_view name) noexcept {
  return is_dns_subdomain(name);
}

std::string_view time_unit_code(TimeUnit unit) noexcept {
  return time_units[static_cast<std::size_t>(unit)];
}

std::string_view reference_subject_name(ReferenceSubject subject) noexcept {
  return subject_types[static_cast<std::size_t>(subject)];
}

}  // namespace detail

namespace {

[[nodiscard]] JsonValue reference_json(const ModelReference& reference) {
  Members subject;
  subject.put("type", name_json(detail::reference_subject_name(reference.subject)));
  if (!reference.name.empty()) {
    subject.put("name", text(reference.name));
  }
  return JsonValue::object({
      {"subject", subject.done()},
      {"qualifier", text(reference.qualifier)},
      {"resource", text(reference.resource)},
  });
}

[[nodiscard]] ModelReference decode_reference(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  ModelReference reference;
  {
    ObjectReader subject(reader.require("subject"), reader.at("subject"));
    reference.subject = static_cast<ReferenceSubject>(
        index_of(subject_types, expect_string(subject.require("type"), subject.at("type")),
                 subject.at("type"), "reference subject"));
    subject.read("name", reference.name, expect_string);
    subject.finish();
  }
  reference.qualifier = expect_string(reader.require("qualifier"), reader.at("qualifier"));
  reference.resource = expect_string(reader.require("resource"), reader.at("resource"));
  reader.finish();
  detail::check_reference(reference, path);
  return reference;
}

[[nodiscard]] std::vector<std::string> decode_extension_names(const JsonValue& value,
                                                              const JsonPath& path) {
  auto names = decode_names(value, path);
  for (std::size_t index = 0; index < names.size(); ++index) {
    if (names[index].empty()) {
      fail(path[index], "an extension needs a name");
    }
    for (std::size_t earlier = 0; earlier < index; ++earlier) {
      if (names[earlier] == names[index]) {
        fail(path[index], "'" + names[index] + "' is named twice");
      }
    }
  }
  return names;
}

// --- Model ------------------------------------------------------------------

[[nodiscard]] JsonValue model_spec_json(const ModelDefinition& definition) {
  Members spec;
  spec.put("title", text(definition.name));
  put_orientation(spec, definition.division_orientation);
  if (!definition.description.empty()) {
    spec.put("description", text(definition.description));
  }
  Members units;
  units.put("length", name_json(length_unit));
  units.put("time", name_json(detail::time_unit_code(definition.time_unit)));
  spec.put("units", units.done());
  if (!definition.about.as_object().empty()) {
    spec.put("about", definition.about);
  }
  if (!definition.references.empty()) {
    spec.put("references", array_json(definition.references, reference_json));
  }
  if (!definition.extensions.as_object().empty()) {
    spec.put("extensions", definition.extensions);
  }
  if (!definition.extensions_required.empty()) {
    spec.put("extensionsRequired", array_json(definition.extensions_required, text));
  }

  JsonValue::Array strains;
  for (std::size_t index = 0; index < definition.strains.size(); ++index) {
    static const std::vector<Founder> none;
    strains.push_back(
        strain_json(definition.strains[index].rules(),
                    index < definition.founders.size() ? definition.founders[index] : none));
  }
  spec.put("strains", JsonValue::array(std::move(strains)));
  spec.put("environment", environment_json(definition.environment));
  spec.put("mechanics", mechanics_json(definition.mechanics));
  const auto& feedback = definition.flow_feedback;
  spec.put("flowFeedback", JsonValue::object({
                               {"hindrance", number(feedback.hindrance)},
                               {"maxVolumeFraction", number(feedback.max_volume_fraction)},
                               {"averagingRadius", number(feedback.averaging_radius)},
                               {"couplingTolerance", number(feedback.coupling_tolerance)},
                           }));
  spec.put("degradation",
           JsonValue::object({{"averagingRadius", number(definition.degradation_radius)}}));
  spec.put("numerics", numerics_json(numerics_of(definition)));
  return spec.done();
}

[[nodiscard]] JsonValue decode_extensions(const JsonValue& value, const JsonPath& path) {
  if (!value.is_object()) {
    fail(path, "expected an object");
  }
  return value;
}

[[nodiscard]] ModelDefinition decode_model_spec(const JsonValue& value, const JsonPath& path,
                                                ResourceMetadata metadata) {
  ObjectReader reader(value, path);
  ModelDefinition definition;
  definition.name = metadata.name;
  definition.metadata = std::move(metadata);
  reader.read("title", definition.name, expect_string);
  read_orientation(reader, definition.division_orientation);
  if (definition.name.empty()) {
    fail(reader.at("title"), "a model needs a title");
  }
  reader.read("description", definition.description, expect_string);
  if (const auto* units = reader.find("units"); units != nullptr) {
    ObjectReader units_reader(*units, reader.at("units"));
    if (const auto* length = units_reader.find("length"); length != nullptr) {
      if (expect_string(*length, units_reader.at("length")) != length_unit) {
        fail(units_reader.at("length"), "lengths are in micrometers, written 'um'");
      }
    }
    if (const auto* time = units_reader.find("time"); time != nullptr) {
      definition.time_unit =
          static_cast<TimeUnit>(index_of(time_units, expect_string(*time, units_reader.at("time")),
                                         units_reader.at("time"), "time unit"));
    }
    units_reader.finish();
  }
  reader.read("about", definition.about, detail::decode_about);
  read_items(reader, "references", definition.references, decode_reference);
  reader.read("extensions", definition.extensions, decode_extensions);
  reader.read("extensionsRequired", definition.extensions_required, decode_extension_names);

  // The numerical settings come first: some belong inside values that the
  // other members build.
  Numerics numerics;
  const auto numerics_path = reader.at("numerics");
  if (const auto* held = reader.find("numerics"); held != nullptr) {
    numerics = decode_numerics(*held, numerics_path);
  }
  definition.time_step = numerics.time_step;
  definition.flow_resolve_interval = numerics.resolve_interval;
  definition.degradation_interval = numerics.degradation_interval;

  if (const auto* strains = reader.find("strains"); strains != nullptr) {
    const auto strains_path = reader.at("strains");
    const auto& items = expect_array(*strains, strains_path);
    for (std::size_t index = 0; index < items.size(); ++index) {
      auto strain = decode_strain(items[index], strains_path[index]);
      definition.strains.push_back(Strain::from_rules(std::move(strain.rules)));
      definition.founders.push_back(std::move(strain.founders));
    }
  }

  definition.environment = decode_environment(reader.find("environment"), reader.at("environment"),
                                              numerics.port_tolerance);
  const auto signals_path = numerics_path["signals"];
  if (numerics.spacing.has_value()) {
    const auto lattice_path = numerics_path["lattice"];
    at_path(lattice_path["spacing"],
            [&] { definition.environment.resolved_at(*numerics.spacing); });
  }
  at_path(signals_path["integration"],
          [&] { definition.environment.integrating(numerics.integration); });
  at_path(signals_path["advection"], [&] { definition.environment.advecting(numerics.advection); });
  at_path(signals_path["solver"], [&] { definition.environment.solving(numerics.solver); });

  Mechanics mechanics = numerics.contact;
  if (decode_mechanics(reader.find("mechanics"), reader.at("mechanics"), mechanics)) {
    definition.mechanics = mechanics;
  } else {
    definition.mechanics.reset();
  }

  auto& feedback = definition.flow_feedback;
  if (const auto* held = reader.find("flowFeedback"); held != nullptr) {
    ObjectReader feedback_reader(*held, reader.at("flowFeedback"));
    read_real(feedback_reader, "hindrance", feedback.hindrance);
    read_real(feedback_reader, "maxVolumeFraction", feedback.max_volume_fraction);
    read_real(feedback_reader, "averagingRadius", feedback.averaging_radius);
    read_real(feedback_reader, "couplingTolerance", feedback.coupling_tolerance);
    feedback_reader.finish();
  }
  feedback.tolerance = numerics.flow_tolerance;
  feedback.max_iterations = numerics.flow_max_iterations;

  if (const auto* held = reader.find("degradation"); held != nullptr) {
    ObjectReader degradation_reader(*held, reader.at("degradation"));
    read_real(degradation_reader, "averagingRadius", definition.degradation_radius);
    degradation_reader.finish();
  }
  reader.finish();
  return definition;
}

[[nodiscard]] const JsonValue& empty_object() {
  static const JsonValue value = JsonValue::object({});
  return value;
}

// Reads the members every resource has and returns its spec, or an empty
// object for a resource that states none.
[[nodiscard]] const JsonValue& read_resource(ObjectReader& reader, std::string_view kind,
                                             ResourceMetadata& metadata, bool spec_required) {
  const auto& version = expect_string(reader.require("apiVersion"), reader.at("apiVersion"));
  if (version != document_api_version) {
    fail(reader.at("apiVersion"), "unsupported API version '" + version + "'; this reader reads " +
                                      std::string(document_api_version));
  }
  const auto& held_kind = expect_string(reader.require("kind"), reader.at("kind"));
  if (held_kind != kind) {
    fail(reader.at("kind"), "expected kind '" + std::string(kind) + "'");
  }
  metadata = decode_metadata(reader.require("metadata"), reader.at("metadata"), {});
  if (const auto* status = reader.find("status"); status != nullptr && !status->is_object()) {
    fail(reader.at("status"), "expected an object");
  }
  const auto* spec = spec_required ? &reader.require("spec") : reader.find("spec");
  reader.finish();
  return spec == nullptr ? empty_object() : *spec;
}

[[nodiscard]] ModelDefinition decode_model(const JsonValue& value, const JsonPath& path) {
  ObjectReader reader(value, path);
  ResourceMetadata metadata;
  const auto& spec = read_resource(reader, model_kind, metadata, false);
  return decode_model_spec(spec, reader.at("spec"), std::move(metadata));
}

// --- Run --------------------------------------------------------------------

[[nodiscard]] std::uint64_t decode_seed(const JsonValue& value, const JsonPath& path) {
  const auto& digits = expect_string(value, path);
  std::uint64_t seed = 0;
  if (digits.empty() || (digits.size() > 1 && digits.front() == '0') ||
      !std::ranges::all_of(digits, is_digit) || !detail::parse_uint64(digits, seed)) {
    fail(path, "expected an unsigned 64-bit integer as a decimal string");
  }
  return seed;
}

[[nodiscard]] JsonValue run_spec_json(const RunDefinition& run) {
  Members spec;
  if (run.model.has_value()) {
    spec.put("model",
             JsonValue::object({
                 {"metadata", metadata_json(run.model->metadata, model_resource_name(*run.model))},
                 {"spec", model_spec_json(*run.model)},
             }));
  } else {
    spec.put("modelRef", JsonValue::object({{"name", text(run.model_ref)}}));
  }
  spec.put("seed", JsonValue::string(std::to_string(run.seed)));
  if (run.time_step.has_value()) {
    spec.put("timeStep", number(*run.time_step));
  }
  Members stop;
  if (run.stop.steps.has_value()) {
    stop.put("steps", count_json(*run.stop.steps));
  }
  if (run.stop.cell_count.has_value()) {
    stop.put("cellCount", count_json(*run.stop.cell_count));
  }
  if (!stop.empty()) {
    spec.put("stop", stop.done());
  }
  spec.put("backend",
           JsonValue::object({
               {"type", name_json(backend_types[static_cast<std::size_t>(run.backend.kind)])},
               {"deviceIndex", count_json(run.backend.device_index)},
           }));
  spec.put("checkpoint", JsonValue::object({{"every", count_json(run.checkpoint_every)}}));
  if (!run.output.empty()) {
    spec.put("output", JsonValue::object({{"path", text(run.output)}}));
  }
  spec.put("reservedCapacity", count_json(run.reserved_capacity));
  return spec.done();
}

[[nodiscard]] std::string run_resource_name(const RunDefinition& run) {
  if (!run.metadata.name.empty()) {
    return run.metadata.name;
  }
  return run.model.has_value() ? model_resource_name(*run.model) : run.model_ref;
}

[[nodiscard]] BackendKind decode_backend_type(const JsonValue& value, const JsonPath& path) {
  return static_cast<BackendKind>(
      index_of(backend_types, expect_string(value, path), path, "backend"));
}

[[nodiscard]] RunDefinition decode_run(const JsonValue& value, const JsonPath& path) {
  ObjectReader resource(value, path);
  RunDefinition run;
  const auto& spec = read_resource(resource, run_kind, run.metadata, true);
  ObjectReader reader(spec, resource.at("spec"));

  const auto* reference = reader.find("modelRef");
  const auto* inline_model = reader.find("model");
  if ((reference == nullptr) == (inline_model == nullptr)) {
    fail(reader.path(), "a run names its model with exactly one of modelRef and model");
  }
  if (reference != nullptr) {
    ObjectReader reference_reader(*reference, reader.at("modelRef"));
    run.model_ref = expect_string(reference_reader.require("name"), reference_reader.at("name"));
    if (!is_dns_subdomain(run.model_ref)) {
      fail(reference_reader.at("name"), "expected the resource name of a model");
    }
    reference_reader.finish();
  } else {
    ObjectReader model_reader(*inline_model, reader.at("model"));
    const auto* metadata = model_reader.find("metadata");
    const auto* model_spec = model_reader.find("spec");
    auto held = metadata == nullptr
                    ? ResourceMetadata{.name = run.metadata.name}
                    : decode_metadata(*metadata, model_reader.at("metadata"), run.metadata.name);
    model_reader.finish();
    run.model = decode_model_spec(model_spec == nullptr ? empty_object() : *model_spec,
                                  model_reader.at("spec"), std::move(held));
  }

  reader.read("seed", run.seed, decode_seed);
  if (const auto* step = reader.find("timeStep"); step != nullptr) {
    run.time_step = decode_time_step(*step, reader.at("timeStep"));
  }
  if (const auto* stop = reader.find("stop"); stop != nullptr) {
    ObjectReader stop_reader(*stop, reader.at("stop"));
    if (const auto* steps = stop_reader.find("steps"); steps != nullptr) {
      run.stop.steps = expect_count(*steps, stop_reader.at("steps"), 0, max_safe_integer);
    }
    if (const auto* cells = stop_reader.find("cellCount"); cells != nullptr) {
      run.stop.cell_count = expect_count(*cells, stop_reader.at("cellCount"), 1, max_safe_integer);
    }
    stop_reader.finish();
  }
  if (const auto* backend = reader.find("backend"); backend != nullptr) {
    ObjectReader backend_reader(*backend, reader.at("backend"));
    backend_reader.read("type", run.backend.kind, decode_backend_type);
    read_count(backend_reader, "deviceIndex", run.backend.device_index, 0, uint32_max);
    backend_reader.finish();
  }
  if (const auto* checkpoint = reader.find("checkpoint"); checkpoint != nullptr) {
    ObjectReader checkpoint_reader(*checkpoint, reader.at("checkpoint"));
    read_count(checkpoint_reader, "every", run.checkpoint_every, 0, max_safe_integer);
    checkpoint_reader.finish();
  }
  if (const auto* output = reader.find("output"); output != nullptr) {
    ObjectReader output_reader(*output, reader.at("output"));
    run.output = expect_string(output_reader.require("path"), output_reader.at("path"));
    if (run.output.empty()) {
      fail(output_reader.at("path"), "an output needs a path");
    }
    output_reader.finish();
  }
  read_count(reader, "reservedCapacity", run.reserved_capacity, 0, max_safe_integer);
  reader.finish();
  return run;
}

// --- Documents --------------------------------------------------------------

[[nodiscard]] const std::string& kind_of(const JsonValue& document, const JsonPath& path) {
  if (!document.is_object()) {
    fail(path, "expected an object");
  }
  const auto* kind = document.find("kind");
  if (kind == nullptr) {
    fail(path, "missing keys ['kind']");
  }
  return expect_string(*kind, path["kind"]);
}

// The items of a list document, which holds models and runs.
[[nodiscard]] const JsonValue::Array& list_items(const JsonValue& document, const JsonPath& path) {
  ObjectReader reader(document, path);
  const auto& version = expect_string(reader.require("apiVersion"), reader.at("apiVersion"));
  if (version != list_api_version) {
    fail(reader.at("apiVersion"), "a list's API version is 'v1'");
  }
  static_cast<void>(reader.require("kind"));
  static_cast<void>(reader.find("metadata"));
  const auto& items = expect_array(reader.require("items"), reader.at("items"));
  reader.finish();
  return items;
}

[[nodiscard]] JsonValue normalize_at(const JsonValue& document, const JsonPath& path) {
  const auto& kind = kind_of(document, path);
  if (kind == model_kind) {
    return model_definition_to_json(decode_model(document, path));
  }
  if (kind == run_kind) {
    return run_definition_to_json(decode_run(document, path));
  }
  fail(path["kind"], "unknown kind '" + kind + "'");
}

}  // namespace

std::string resource_name_from(std::string_view title) {
  std::string name;
  for (const char letter : title) {
    if (lower_alphanumeric(letter)) {
      name += letter;
    } else if (letter >= 'A' && letter <= 'Z') {
      name += static_cast<char>(letter - 'A' + 'a');
    } else if (!name.empty() && name.back() != '-') {
      name += '-';
    }
  }
  if (name.size() > 253) {
    name.resize(253);
  }
  while (!name.empty() && name.back() == '-') {
    name.pop_back();
  }
  return name.empty() ? "model" : name;
}

JsonValue model_definition_to_json(const ModelDefinition& definition) {
  return JsonValue::object({
      {"apiVersion", name_json(document_api_version)},
      {"kind", name_json(model_kind)},
      {"metadata", metadata_json(definition.metadata, model_resource_name(definition))},
      {"spec", model_spec_json(definition)},
  });
}

ModelDefinition model_definition_from_json(const JsonValue& value) {
  return decode_model(value, JsonPath{});
}

JsonValue run_definition_to_json(const RunDefinition& run) {
  return JsonValue::object({
      {"apiVersion", name_json(document_api_version)},
      {"kind", name_json(run_kind)},
      {"metadata", metadata_json(run.metadata, run_resource_name(run))},
      {"spec", run_spec_json(run)},
  });
}

RunDefinition run_definition_from_json(const JsonValue& value) {
  return decode_run(value, JsonPath{});
}

JsonValue normalize_document(const JsonValue& document) {
  const JsonPath root;
  if (kind_of(document, root) != list_kind) {
    return normalize_at(document, root);
  }
  const auto& items = list_items(document, root);
  const auto items_path = root["items"];
  JsonValue::Array normalized;
  normalized.reserve(items.size());
  for (std::size_t index = 0; index < items.size(); ++index) {
    normalized.push_back(normalize_at(items[index], items_path[index]));
  }
  return JsonValue::object({
      {"apiVersion", name_json(list_api_version)},
      {"kind", name_json(list_kind)},
      {"items", JsonValue::array(std::move(normalized))},
  });
}

RunDefinition resolve_document(const JsonValue& document) {
  const JsonPath root;
  const auto& kind = kind_of(document, root);
  if (kind == model_kind) {
    return run_of(decode_model(document, root), Backend{});
  }
  if (kind == run_kind) {
    auto run = decode_run(document, root);
    if (!run.model.has_value()) {
      const auto spec_path = root["spec"];
      fail(spec_path["modelRef"],
           "model '" + run.model_ref +
               "' is not in this document; put the run and the model in one List");
    }
    return run;
  }
  if (kind != list_kind) {
    fail(root["kind"], "unknown kind '" + kind + "'");
  }

  const auto& items = list_items(document, root);
  const auto items_path = root["items"];
  std::optional<RunDefinition> run;
  std::size_t run_index = 0;
  std::vector<ModelDefinition> models;
  for (std::size_t index = 0; index < items.size(); ++index) {
    const auto item_path = items_path[index];
    const auto& item_kind = kind_of(items[index], item_path);
    if (item_kind == model_kind) {
      auto model = decode_model(items[index], item_path);
      for (const auto& other : models) {
        if (other.metadata.name == model.metadata.name) {
          const auto metadata_path = item_path["metadata"];
          fail(metadata_path["name"], "model '" + model.metadata.name + "' is in the list twice");
        }
      }
      models.push_back(std::move(model));
    } else if (item_kind == run_kind) {
      if (run.has_value()) {
        fail(items_path, "a list holds exactly one run to be resolved");
      }
      run = decode_run(items[index], item_path);
      run_index = index;
    } else {
      fail(item_path["kind"], "unknown kind '" + item_kind + "'");
    }
  }
  if (!run.has_value()) {
    fail(items_path, "a list holds exactly one run to be resolved");
  }
  if (!run->model.has_value()) {
    const auto found = std::ranges::find_if(models, [&](const ModelDefinition& model) {
      return model.metadata.name == run->model_ref;
    });
    if (found == models.end()) {
      const auto run_path = items_path[run_index];
      const auto spec_path = run_path["spec"];
      const auto reference_path = spec_path["modelRef"];
      fail(reference_path["name"], "the list holds no model named '" + run->model_ref + "'");
    }
    run->model = std::move(*found);
    run->model_ref.clear();
  }
  return std::move(*run);
}

JsonValue read_document(const std::filesystem::path& path) {
  const auto encoded = read_file_prefix(path, max_document_bytes + 1);
  if (encoded.size() > max_document_bytes) {
    throw FileError("document exceeds " + std::to_string(max_document_bytes) +
                    " bytes: " + path_text(path));
  }
  return parse_json(encoded);
}

void write_document(const std::filesystem::path& path, const JsonValue& document) {
  write_file_atomically(path, pretty_json(document));
}

namespace {

// Builds the model a run holds and reports what stops it, at a path under the
// place the model's spec sits in the document.
void check_build(const RunDefinition& run, const std::string& spec_path,
                 std::vector<DocumentIssue>& issues) {
  try {
    auto checked = run;
    checked.backend = Backend::cpu();
    static_cast<void>(Model(checked));
  } catch (const ModelError& error) {
    issues.push_back({.path = spec_path + error.path(), .message = error.what()});
  } catch (const std::exception& error) {
    issues.push_back({.path = spec_path, .message = error.what()});
  }
}

[[nodiscard]] DocumentIssue issue_of(const detail::LocatedJsonError& error) {
  return {.path = error.path(), .message = error.reason()};
}

}  // namespace

std::vector<DocumentIssue> validate_document(const JsonValue& document) {
  std::vector<DocumentIssue> issues;
  const JsonPath root;
  try {
    const auto& kind = kind_of(document, root);
    if (kind == model_kind) {
      check_build(run_of(decode_model(document, root), Backend::cpu()), "$.spec", issues);
      return issues;
    }
    if (kind == run_kind) {
      const auto run = decode_run(document, root);
      if (!run.model.has_value()) {
        issues.push_back({.path = "$.spec.modelRef",
                          .message = "model '" + run.model_ref +
                                     "' is not in this document; put the run and the model in "
                                     "one List"});
      } else {
        check_build(run, "$.spec.model.spec", issues);
      }
      return issues;
    }
    if (kind != list_kind) {
      fail(root["kind"], "unknown kind '" + kind + "'");
    }
  } catch (const detail::LocatedJsonError& error) {
    issues.push_back(issue_of(error));
    return issues;
  }

  // A list: each model is checked alone, and each run with the model it
  // holds or names.
  struct ListedModel {
    std::size_t index;
    ModelDefinition definition;
  };
  std::vector<ListedModel> models;
  std::vector<std::pair<std::size_t, RunDefinition>> runs;
  try {
    const auto& items = list_items(document, root);
    const auto items_path = root["items"];
    for (std::size_t index = 0; index < items.size(); ++index) {
      const auto item_path = items_path[index];
      try {
        const auto& kind = kind_of(items[index], item_path);
        if (kind == model_kind) {
          models.push_back({index, decode_model(items[index], item_path)});
        } else if (kind == run_kind) {
          runs.emplace_back(index, decode_run(items[index], item_path));
        } else {
          fail(item_path["kind"], "unknown kind '" + kind + "'");
        }
      } catch (const detail::LocatedJsonError& error) {
        issues.push_back(issue_of(error));
      }
    }
  } catch (const detail::LocatedJsonError& error) {
    issues.push_back(issue_of(error));
    return issues;
  }
  const auto item_at = [](std::size_t index) { return "$.items[" + std::to_string(index) + "]"; };
  for (const auto& model : models) {
    check_build(run_of(model.definition, Backend::cpu()), item_at(model.index) + ".spec", issues);
  }
  for (auto& [index, run] : runs) {
    if (run.model.has_value()) {
      check_build(run, item_at(index) + ".spec.model.spec", issues);
      continue;
    }
    const auto found = std::ranges::find_if(models, [&](const ListedModel& model) {
      return model.definition.metadata.name == run.model_ref;
    });
    if (found == models.end()) {
      issues.push_back({.path = item_at(index) + ".spec.modelRef.name",
                        .message = "the list holds no model named '" + run.model_ref + "'"});
      continue;
    }
    run.model = found->definition;
    check_build(run, item_at(found->index) + ".spec", issues);
  }
  return issues;
}

ModelDefinition run_model_definition(const RunDefinition& run) {
  if (!run.model.has_value()) {
    throw ModelError("the run names model '" + run.model_ref + "' and holds none");
  }
  auto definition = *run.model;
  definition.seed = run.seed;
  definition.reserved_capacity = run.reserved_capacity;
  if (run.time_step.has_value()) {
    definition.time_step = run.time_step;
  }
  return definition;
}

RunDefinition run_of(const ModelDefinition& definition, Backend backend) {
  RunDefinition run;
  run.metadata.name = model_resource_name(definition);
  run.model = definition;
  run.seed = definition.seed;
  run.backend = backend;
  run.reserved_capacity = definition.reserved_capacity;
  return run;
}

}  // namespace microsimulator
