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

#include "core/json_reader.hpp"
#include "microsimulator/model.hpp"
#include "microsimulator/names.hpp"

namespace microsimulator {
namespace {

using detail::array_json;
using detail::decode_array;
using detail::expect_array;
using detail::expect_boolean;
using detail::expect_float;
using detail::expect_object;
using detail::expect_string;
using detail::expect_unsigned;
using detail::expect_vec3;
using detail::fail;
using detail::JsonPath;
using detail::name_json;
using detail::vec3_to_json;

constexpr std::uint64_t uint64_max = std::numeric_limits<std::uint64_t>::max();

[[nodiscard]] JsonValue number(float value) {
  return JsonValue::number(static_cast<double>(value));
}

[[nodiscard]] JsonValue text(const std::string& value) {
  return JsonValue::string(value);
}

[[nodiscard]] JsonValue unsigned_json(std::uint64_t value) {
  return JsonValue::integer(value);
}

// A bound of a distribution, which may be infinite: null stands for none.
[[nodiscard]] JsonValue bound_json(float value) {
  return std::isfinite(value) ? number(value) : JsonValue{};
}

[[nodiscard]] Expr decode_expr(const JsonValue& value, const JsonPath& path) {
  try {
    return expression_from_json(value);
  } catch (const JsonError& error) {
    // The expression reports paths from its own root.
    fail(path, std::string(error.what()).substr(1));
  } catch (const ModelError& error) {
    fail(path, error.what());
  }
}

[[nodiscard]] JsonValue optional_expr(const std::optional<Expr>& expression) {
  return expression.has_value() ? expression_to_json(*expression) : JsonValue{};
}

[[nodiscard]] std::optional<Expr> decode_optional_expr(const JsonValue& value,
                                                       const JsonPath& path) {
  if (value.is_null()) {
    return std::nullopt;
  }
  return decode_expr(value, path);
}

[[nodiscard]] JsonValue distribution_json(const Distribution& distribution) {
  constexpr std::array<std::string_view, 3> kinds{"constant", "uniform", "normal"};
  return JsonValue::object({
      {"kind", name_json(kinds[static_cast<std::size_t>(distribution.kind)])},
      {"first", number(distribution.first)},
      {"second", number(distribution.second)},
      {"minimum", bound_json(distribution.minimum)},
      {"maximum", bound_json(distribution.maximum)},
  });
}

[[nodiscard]] Distribution decode_distribution(const JsonValue& value, const JsonPath& path) {
  expect_object(value, path, {"kind", "first", "second", "minimum", "maximum"});
  const auto& kind = expect_string(*value.find("kind"), path["kind"]);
  Distribution result;
  if (kind == "constant") {
    result.kind = Distribution::Kind::constant;
  } else if (kind == "uniform") {
    result.kind = Distribution::Kind::uniform;
  } else if (kind == "normal") {
    result.kind = Distribution::Kind::normal;
  } else {
    fail(path["kind"], "unknown distribution '" + kind + "'");
  }
  result.first = expect_float(*value.find("first"), path["first"]);
  result.second = expect_float(*value.find("second"), path["second"]);
  if (const auto& minimum = *value.find("minimum"); !minimum.is_null()) {
    result.minimum = expect_float(minimum, path["minimum"]);
  }
  if (const auto& maximum = *value.find("maximum"); !maximum.is_null()) {
    result.maximum = expect_float(maximum, path["maximum"]);
  }
  try {
    result.validate();
  } catch (const ModelError& error) {
    fail(path, error.what());
  }
  return result;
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
  return decode_array(value, path, [&](const JsonValue& item, const JsonPath& item_path) {
    expect_object(item, item_path, {"name", "value"});
    return std::pair{Symbol{expect_string(*item.find("name"), item_path["name"])},
                     decode(*item.find("value"), item_path["value"])};
  });
}

[[nodiscard]] std::vector<std::string> decode_names(const JsonValue& value, const JsonPath& path) {
  return decode_array(value, path, [](const JsonValue& item, const JsonPath& item_path) {
    return expect_string(item, item_path);
  });
}

constexpr std::array<std::string_view, 3> jitter_names{"none", "xy", "xyz"};

[[nodiscard]] JsonValue strain_json(const StrainRules& rules) {
  return JsonValue::object({
      {"name", text(rules.name)},
      {"radius", number(rules.radius)},
      {"growth", optional_expr(rules.growth)},
      {"expression", named_json(rules.expression, expression_to_json)},
      {"exchange", named_json(rules.exchange, expression_to_json)},
      {"degradation", named_json(rules.degradation, expression_to_json)},
      {"assignment", named_json(rules.assignment, expression_to_json)},
      {"division_length",
       rules.division_length.has_value() ? distribution_json(*rules.division_length) : JsonValue{}},
      {"adds_length", JsonValue::boolean(rules.adds_length)},
      {"division_condition", optional_expr(rules.division_condition)},
      {"jitter", name_json(jitter_names[static_cast<std::size_t>(rules.jitter)])},
      {"inheritance", named_json(rules.inheritance, distribution_json)},
      {"partitions", array_json(rules.partitions,
                                [](const std::vector<Property>& group) {
                                  return array_json(group, [](const Property& property) {
                                    return text(property.name);
                                  });
                                })},
      {"anchors", JsonValue::boolean(rules.anchors)},
      {"death", optional_expr(rules.death)},
      {"transitions", array_json(rules.transitions,
                                 [](const std::pair<std::string, Trigger>& transition) {
                                   const auto& trigger = transition.second;
                                   return JsonValue::object({
                                       {"target", text(transition.first)},
                                       {"neighbors", array_json(trigger.neighbors, text)},
                                       {"probability", number(trigger.probability)},
                                       {"condition", optional_expr(trigger.condition)},
                                   });
                                 })},
      {"initial_species", named_json(rules.initial_species, distribution_json)},
      {"initial_properties", named_json(rules.initial_properties, distribution_json)},
  });
}

[[nodiscard]] StrainRules decode_strain(const JsonValue& value, const JsonPath& path) {
  expect_object(
      value, path,
      {"name", "radius", "growth", "expression", "exchange", "degradation", "assignment",
       "division_length", "adds_length", "division_condition", "jitter", "inheritance",
       "partitions", "anchors", "death", "transitions", "initial_species", "initial_properties"});
  const auto member = [&](std::string_view key) -> const JsonValue& { return *value.find(key); };
  StrainRules rules;
  rules.name = expect_string(member("name"), path["name"]);
  if (rules.name.empty()) {
    fail(path["name"], "a strain needs a name");
  }
  rules.radius = expect_float(member("radius"), path["radius"]);
  if (!(rules.radius > 0.0F)) {
    fail(path["radius"], "a strain's radius must be positive");
  }
  rules.growth = decode_optional_expr(member("growth"), path["growth"]);
  rules.expression = decode_named<Species>(member("expression"), path["expression"], decode_expr);
  rules.exchange = decode_named<Signal>(member("exchange"), path["exchange"], decode_expr);
  rules.degradation = decode_named<Signal>(member("degradation"), path["degradation"], decode_expr);
  rules.assignment = decode_named<Species>(member("assignment"), path["assignment"], decode_expr);
  if (const auto& length = member("division_length"); !length.is_null()) {
    rules.division_length = decode_distribution(length, path["division_length"]);
  }
  rules.adds_length = expect_boolean(member("adds_length"), path["adds_length"]);
  rules.division_condition =
      decode_optional_expr(member("division_condition"), path["division_condition"]);
  const auto& jitter = expect_string(member("jitter"), path["jitter"]);
  const auto found = std::ranges::find(jitter_names, jitter);
  if (found == jitter_names.end()) {
    fail(path["jitter"], "unknown jitter '" + jitter + "'");
  }
  rules.jitter = static_cast<Jitter>(found - jitter_names.begin());
  rules.inheritance =
      decode_named<Species>(member("inheritance"), path["inheritance"], decode_distribution);
  rules.partitions = decode_array(member("partitions"), path["partitions"],
                                  [](const JsonValue& group, const JsonPath& group_path) {
                                    std::vector<Property> properties;
                                    for (auto& name : decode_names(group, group_path)) {
                                      properties.push_back({std::move(name)});
                                    }
                                    if (properties.empty()) {
                                      fail(group_path, "a partition needs at least one property");
                                    }
                                    return properties;
                                  });
  rules.anchors = expect_boolean(member("anchors"), path["anchors"]);
  rules.death = decode_optional_expr(member("death"), path["death"]);
  rules.transitions = decode_array(
      member("transitions"), path["transitions"],
      [](const JsonValue& item, const JsonPath& item_path) {
        expect_object(item, item_path, {"target", "neighbors", "probability", "condition"});
        Trigger trigger;
        trigger.neighbors = decode_names(*item.find("neighbors"), item_path["neighbors"]);
        trigger.probability = expect_float(*item.find("probability"), item_path["probability"]);
        if (trigger.probability < 0.0F || trigger.probability > 1.0F) {
          fail(item_path["probability"], "a probability must lie between zero and one");
        }
        trigger.condition = decode_optional_expr(*item.find("condition"), item_path["condition"]);
        if (trigger.condition.has_value() != trigger.neighbors.empty()) {
          fail(item_path, "a transition fires on contact or on a condition");
        }
        return std::pair{expect_string(*item.find("target"), item_path["target"]),
                         std::move(trigger)};
      });
  rules.initial_species = decode_named<Species>(member("initial_species"), path["initial_species"],
                                                decode_distribution);
  rules.initial_properties = decode_named<Property>(
      member("initial_properties"), path["initial_properties"], decode_distribution);
  return rules;
}

[[nodiscard]] JsonValue founder_json(const Founder& founder) {
  return JsonValue::object({
      {"position", vec3_to_json(founder.position)},
      {"direction", vec3_to_json(founder.direction)},
      {"length", number(founder.length)},
      {"radius", number(founder.radius)},
      {"fixed", JsonValue::boolean(founder.fixed)},
      {"species", named_json(founder.species, number)},
      {"properties", named_json(founder.properties, number)},
  });
}

[[nodiscard]] Founder decode_founder(const JsonValue& value, const JsonPath& path) {
  expect_object(value, path,
                {"position", "direction", "length", "radius", "fixed", "species", "properties"});
  Founder founder;
  founder.position = expect_vec3(*value.find("position"), path["position"]);
  founder.direction = expect_vec3(*value.find("direction"), path["direction"]);
  founder.length = expect_float(*value.find("length"), path["length"]);
  founder.radius = expect_float(*value.find("radius"), path["radius"]);
  founder.fixed = expect_boolean(*value.find("fixed"), path["fixed"]);
  founder.species = decode_named<Species>(*value.find("species"), path["species"], expect_float);
  founder.properties =
      decode_named<Property>(*value.find("properties"), path["properties"], expect_float);
  return founder;
}

[[nodiscard]] JsonValue face_json(GridFace face) {
  return name_json(detail::boundary_names[static_cast<std::size_t>(face)]);
}

[[nodiscard]] GridFace decode_face(const JsonValue& value, const JsonPath& path) {
  const auto& name = expect_string(value, path);
  const auto found = std::ranges::find(detail::boundary_names, name);
  if (found == detail::boundary_names.end()) {
    fail(path, "unknown grid face '" + name + "'");
  }
  return static_cast<GridFace>(found - detail::boundary_names.begin());
}

[[nodiscard]] JsonValue region_json(ConstraintRegion region) {
  return name_json(constraint_region_name(region));
}

[[nodiscard]] ConstraintRegion decode_region(const JsonValue& value, const JsonPath& path) {
  const auto& name = expect_string(value, path);
  const auto region = parse_constraint_region(name);
  if (!region.has_value()) {
    fail(path, "unknown constraint region '" + name + "'");
  }
  return *region;
}

[[nodiscard]] std::uint32_t decode_count(const JsonValue& value, const JsonPath& path) {
  return static_cast<std::uint32_t>(expect_unsigned(value, path, 1, detail::uint32_max));
}

struct DeviceEncoder {
  [[nodiscard]] JsonValue operator()(const TrapChannel& device) const {
    return JsonValue::object({
        {"kind", name_json("trap_channel")},
        {"trap", vec3_to_json(device.trap)},
        {"channel_width", number(device.channel_width)},
        {"channel_length", number(device.channel_length)},
        {"wall_thickness", number(device.wall_thickness)},
    });
  }

  [[nodiscard]] JsonValue operator()(const BiopixelTrap& device) const {
    return JsonValue::object({
        {"kind", name_json("biopixel_trap")},
        {"trap_depth", number(device.trap_depth)},
        {"trap_width", number(device.trap_width)},
        {"trap_height", number(device.trap_height)},
        {"channel_width", number(device.channel_width)},
        {"channel_height", number(device.channel_height)},
        {"channel_length", number(device.channel_length)},
        {"wall_thickness", number(device.wall_thickness)},
    });
  }

  [[nodiscard]] JsonValue operator()(const Layout& device) const {
    return JsonValue::object({
        {"kind", name_json("layout")},
        {"boxes", array_json(device.boxes,
                             [](const FluidBox& box) {
                               return JsonValue::object({{"low", vec3_to_json(box.low)},
                                                         {"high", vec3_to_json(box.high)}});
                             })},
        {"size", JsonValue::array({number(device.size[0]), number(device.size[1])})},
        {"inlet", face_json(device.inlet)},
        {"wall_thickness", number(device.wall_thickness)},
        {"ports", array_json(device.ports,
                             [](const LayoutPort& port) {
                               return JsonValue::object({
                                   {"side", face_json(port.side)},
                                   {"low", number(port.low)},
                                   {"high", number(port.high)},
                                   {"speed",
                                    port.speed.has_value() ? number(*port.speed) : JsonValue{}},
                                   {"pressure", number(port.pressure)},
                                   {"media", named_json(port.media, number)},
                               });
                             })},
        {"resolved_flow", JsonValue::boolean(device.resolved_flow)},
        {"flow_tolerance", number(device.flow_tolerance)},
    });
  }

  [[nodiscard]] JsonValue operator()(const Dish& device) const {
    return JsonValue::object({
        {"kind", name_json("dish")},
        {"radius", number(device.radius)},
        {"height", number(device.height)},
        {"center", vec3_to_json(device.center)},
    });
  }

  [[nodiscard]] JsonValue operator()(const Chamber& device) const {
    return JsonValue::object({
        {"kind", name_json("chamber")},
        {"planes", array_json(device.planes,
                              [](const PlaneConstraintInit& plane) {
                                return JsonValue::object({
                                    {"point", vec3_to_json(plane.point)},
                                    {"inward_normal", vec3_to_json(plane.inward_normal)},
                                    {"coefficient", number(plane.coefficient)},
                                });
                              })},
        {"spheres", array_json(device.spheres,
                               [](const SphereConstraintInit& sphere) {
                                 return JsonValue::object({
                                     {"center", vec3_to_json(sphere.center)},
                                     {"radius", number(sphere.radius)},
                                     {"coefficient", number(sphere.coefficient)},
                                     {"allowed_region", region_json(sphere.allowed_region)},
                                 });
                               })},
        {"boxes", array_json(device.boxes,
                             [](const BoxConstraintInit& box) {
                               return JsonValue::object({
                                   {"center", vec3_to_json(box.center)},
                                   {"half_extents", vec3_to_json(box.half_extents)},
                                   {"coefficient", number(box.coefficient)},
                                   {"allowed_region", region_json(box.allowed_region)},
                               });
                             })},
        {"cylinders", array_json(device.cylinders,
                                 [](const CylinderConstraintInit& cylinder) {
                                   return JsonValue::object({
                                       {"center", vec3_to_json(cylinder.center)},
                                       {"radius", number(cylinder.radius)},
                                       {"half_height", number(cylinder.half_height)},
                                       {"coefficient", number(cylinder.coefficient)},
                                       {"allowed_region", region_json(cylinder.allowed_region)},
                                   });
                                 })},
        {"lattice", device.lattice.has_value()
                        ? JsonValue::object({
                              {"origin", vec3_to_json(device.lattice->origin)},
                              {"shape", JsonValue::array({
                                            unsigned_json(device.lattice->shape.x),
                                            unsigned_json(device.lattice->shape.y),
                                            unsigned_json(device.lattice->shape.z),
                                        })},
                              {"spacing", vec3_to_json(device.lattice->spacing)},
                          })
                        : JsonValue{}},
        {"walls_block_signals", JsonValue::boolean(device.walls_block_signals)},
        {"y_flow_faces", JsonValue::boolean(device.y_flow_faces)},
    });
  }
};

[[nodiscard]] Device decode_device(const JsonValue& value, const JsonPath& path) {
  if (!value.is_object() || value.find("kind") == nullptr) {
    fail(path, "expected a device object");
  }
  const auto member = [&](std::string_view key) -> const JsonValue& { return *value.find(key); };
  const auto real = [&](std::string_view key) { return expect_float(member(key), path[key]); };
  const auto& kind = expect_string(member("kind"), path["kind"]);
  if (kind == "trap_channel") {
    expect_object(value, path,
                  {"kind", "trap", "channel_width", "channel_length", "wall_thickness"});
    return TrapChannel{
        .trap = expect_vec3(member("trap"), path["trap"]),
        .channel_width = real("channel_width"),
        .channel_length = real("channel_length"),
        .wall_thickness = real("wall_thickness"),
    };
  }
  if (kind == "biopixel_trap") {
    expect_object(value, path,
                  {"kind", "trap_depth", "trap_width", "trap_height", "channel_width",
                   "channel_height", "channel_length", "wall_thickness"});
    return BiopixelTrap{
        .trap_depth = real("trap_depth"),
        .trap_width = real("trap_width"),
        .trap_height = real("trap_height"),
        .channel_width = real("channel_width"),
        .channel_height = real("channel_height"),
        .channel_length = real("channel_length"),
        .wall_thickness = real("wall_thickness"),
    };
  }
  if (kind == "dish") {
    expect_object(value, path, {"kind", "radius", "height", "center"});
    return Dish{
        .radius = real("radius"),
        .height = real("height"),
        .center = expect_vec3(member("center"), path["center"]),
    };
  }
  if (kind == "layout") {
    expect_object(value, path,
                  {"kind", "boxes", "size", "inlet", "wall_thickness", "ports", "resolved_flow",
                   "flow_tolerance"});
    Layout layout;
    layout.boxes = decode_array(member("boxes"), path["boxes"],
                                [](const JsonValue& item, const JsonPath& item_path) {
                                  expect_object(item, item_path, {"low", "high"});
                                  return FluidBox{
                                      .low = expect_vec3(*item.find("low"), item_path["low"]),
                                      .high = expect_vec3(*item.find("high"), item_path["high"]),
                                  };
                                });
    const auto& size = expect_array(member("size"), path["size"]);
    if (size.size() != 2) {
      fail(path["size"], "expected exactly two values");
    }
    layout.size = {expect_float(size[0], path["size"][0]), expect_float(size[1], path["size"][1])};
    layout.inlet = decode_face(member("inlet"), path["inlet"]);
    layout.wall_thickness = real("wall_thickness");
    layout.ports = decode_array(
        member("ports"), path["ports"], [](const JsonValue& item, const JsonPath& item_path) {
          expect_object(item, item_path, {"side", "low", "high", "speed", "pressure", "media"});
          LayoutPort port;
          port.side = decode_face(*item.find("side"), item_path["side"]);
          port.low = expect_float(*item.find("low"), item_path["low"]);
          port.high = expect_float(*item.find("high"), item_path["high"]);
          if (const auto& speed = *item.find("speed"); !speed.is_null()) {
            port.speed = expect_float(speed, item_path["speed"]);
          }
          port.pressure = expect_float(*item.find("pressure"), item_path["pressure"]);
          port.media = decode_named<Signal>(*item.find("media"), item_path["media"], expect_float);
          return port;
        });
    layout.resolved_flow = expect_boolean(member("resolved_flow"), path["resolved_flow"]);
    layout.flow_tolerance = real("flow_tolerance");
    return layout;
  }
  if (kind != "chamber") {
    fail(path["kind"], "unknown device '" + kind + "'");
  }
  expect_object(value, path,
                {"kind", "planes", "spheres", "boxes", "cylinders", "lattice",
                 "walls_block_signals", "y_flow_faces"});
  Chamber chamber;
  chamber.planes = decode_array(
      member("planes"), path["planes"], [](const JsonValue& item, const JsonPath& item_path) {
        expect_object(item, item_path, {"point", "inward_normal", "coefficient"});
        return PlaneConstraintInit{
            .point = expect_vec3(*item.find("point"), item_path["point"]),
            .inward_normal = expect_vec3(*item.find("inward_normal"), item_path["inward_normal"]),
            .coefficient = expect_float(*item.find("coefficient"), item_path["coefficient"]),
        };
      });
  chamber.spheres = decode_array(
      member("spheres"), path["spheres"], [](const JsonValue& item, const JsonPath& item_path) {
        expect_object(item, item_path, {"center", "radius", "coefficient", "allowed_region"});
        return SphereConstraintInit{
            .center = expect_vec3(*item.find("center"), item_path["center"]),
            .radius = expect_float(*item.find("radius"), item_path["radius"]),
            .coefficient = expect_float(*item.find("coefficient"), item_path["coefficient"]),
            .allowed_region =
                decode_region(*item.find("allowed_region"), item_path["allowed_region"]),
        };
      });
  chamber.boxes = decode_array(
      member("boxes"), path["boxes"], [](const JsonValue& item, const JsonPath& item_path) {
        expect_object(item, item_path, {"center", "half_extents", "coefficient", "allowed_region"});
        return BoxConstraintInit{
            .center = expect_vec3(*item.find("center"), item_path["center"]),
            .half_extents = expect_vec3(*item.find("half_extents"), item_path["half_extents"]),
            .coefficient = expect_float(*item.find("coefficient"), item_path["coefficient"]),
            .allowed_region =
                decode_region(*item.find("allowed_region"), item_path["allowed_region"]),
        };
      });
  chamber.cylinders = decode_array(
      member("cylinders"), path["cylinders"], [](const JsonValue& item, const JsonPath& item_path) {
        expect_object(item, item_path,
                      {"center", "radius", "half_height", "coefficient", "allowed_region"});
        return CylinderConstraintInit{
            .center = expect_vec3(*item.find("center"), item_path["center"]),
            .radius = expect_float(*item.find("radius"), item_path["radius"]),
            .half_height = expect_float(*item.find("half_height"), item_path["half_height"]),
            .coefficient = expect_float(*item.find("coefficient"), item_path["coefficient"]),
            .allowed_region =
                decode_region(*item.find("allowed_region"), item_path["allowed_region"]),
        };
      });
  if (const auto& lattice = member("lattice"); !lattice.is_null()) {
    const auto lattice_path = path["lattice"];
    expect_object(lattice, lattice_path, {"origin", "shape", "spacing"});
    const auto shape_path = lattice_path["shape"];
    const auto& shape = expect_array(*lattice.find("shape"), shape_path);
    if (shape.size() != 3) {
      fail(shape_path, "expected exactly three values");
    }
    chamber.lattice = Lattice{
        .origin = expect_vec3(*lattice.find("origin"), lattice_path["origin"]),
        .shape = {.x = decode_count(shape[0], shape_path[0]),
                  .y = decode_count(shape[1], shape_path[1]),
                  .z = decode_count(shape[2], shape_path[2])},
        .spacing = expect_vec3(*lattice.find("spacing"), lattice_path["spacing"]),
    };
  }
  chamber.walls_block_signals =
      expect_boolean(member("walls_block_signals"), path["walls_block_signals"]);
  chamber.y_flow_faces = expect_boolean(member("y_flow_faces"), path["y_flow_faces"]);
  return chamber;
}

[[nodiscard]] JsonValue environment_json(const Environment& environment) {
  const auto& solver = environment.solver();
  return JsonValue::object({
      {"device", std::visit(DeviceEncoder{}, environment.device())},
      {"flow_speed", number(environment.flow_speed())},
      {"media", array_json(environment.media(),
                           [](const std::pair<Signal, Medium>& entry) {
                             const auto& medium = entry.second;
                             return JsonValue::object({
                                 {"signal", text(entry.first.name)},
                                 {"diffusion", number(medium.diffusion)},
                                 {"inlet",
                                  JsonValue::object({
                                      {"initial", number(medium.inlet.initial)},
                                      {"times", detail::floats_to_json(medium.inlet.times)},
                                      {"values", detail::floats_to_json(medium.inlet.values)},
                                      {"ramp", JsonValue::boolean(medium.inlet.ramp)},
                                  })},
                                 {"outlet", number(medium.outlet)},
                                 {"initial", number(medium.initial)},
                             });
                           })},
      {"removal", optional_expr(environment.removal())},
      {"spacing",
       environment.spacing().has_value() ? vec3_to_json(*environment.spacing()) : JsonValue{}},
      {"integration", name_json(signal_integration_kind_name(environment.integration()))},
      {"advection", name_json(signal_advection_kind_name(environment.advection()))},
      {"solver", JsonValue::object({
                     {"max_iterations", unsigned_json(solver.max_iterations)},
                     {"absolute_tolerance", number(solver.absolute_tolerance)},
                     {"relative_tolerance", number(solver.relative_tolerance)},
                 })},
  });
}

[[nodiscard]] Environment decode_environment(const JsonValue& value, const JsonPath& path) {
  expect_object(value, path,
                {"device", "flow_speed", "media", "removal", "spacing", "integration", "advection",
                 "solver"});
  Environment environment = std::visit([](auto device) { return Environment(std::move(device)); },
                                       decode_device(*value.find("device"), path["device"]));
  try {
    environment.flowing(expect_float(*value.find("flow_speed"), path["flow_speed"]));
    const auto media_path = path["media"];
    const auto& media = expect_array(*value.find("media"), media_path);
    for (std::size_t index = 0; index < media.size(); ++index) {
      const auto& item = media[index];
      const auto item_path = media_path[index];
      expect_object(item, item_path, {"signal", "diffusion", "inlet", "outlet", "initial"});
      const auto& inlet = *item.find("inlet");
      const auto inlet_path = item_path["inlet"];
      expect_object(inlet, inlet_path, {"initial", "times", "values", "ramp"});
      environment.carrying(
          Signal{expect_string(*item.find("signal"), item_path["signal"])},
          Medium{
              .diffusion = expect_float(*item.find("diffusion"), item_path["diffusion"]),
              .inlet =
                  InletSchedule(expect_float(*inlet.find("initial"), inlet_path["initial"]),
                                detail::expect_floats(*inlet.find("times"), inlet_path["times"]),
                                detail::expect_floats(*inlet.find("values"), inlet_path["values"]),
                                expect_boolean(*inlet.find("ramp"), inlet_path["ramp"])),
              .outlet = expect_float(*item.find("outlet"), item_path["outlet"]),
              .initial = expect_float(*item.find("initial"), item_path["initial"]),
          });
    }
    if (auto removal = decode_optional_expr(*value.find("removal"), path["removal"]);
        removal.has_value()) {
      environment.removing_cells_where(std::move(*removal));
    }
    if (const auto& spacing = *value.find("spacing"); !spacing.is_null()) {
      environment.resolved_at(expect_vec3(spacing, path["spacing"]));
    }
    const auto& integration = expect_string(*value.find("integration"), path["integration"]);
    const auto kind = parse_signal_integration_kind(integration);
    if (!kind.has_value()) {
      fail(path["integration"], "unknown signal integration kind '" + integration + "'");
    }
    environment.integrating(*kind);
    const auto& advection = expect_string(*value.find("advection"), path["advection"]);
    const auto scheme = parse_signal_advection_kind(advection);
    if (!scheme.has_value()) {
      fail(path["advection"], "unknown signal advection kind '" + advection + "'");
    }
    environment.advecting(*scheme);
    const auto& solver = *value.find("solver");
    const auto solver_path = path["solver"];
    expect_object(solver, solver_path,
                  {"max_iterations", "absolute_tolerance", "relative_tolerance"});
    environment.solving({
        .max_iterations =
            decode_count(*solver.find("max_iterations"), solver_path["max_iterations"]),
        .absolute_tolerance =
            expect_float(*solver.find("absolute_tolerance"), solver_path["absolute_tolerance"]),
        .relative_tolerance =
            expect_float(*solver.find("relative_tolerance"), solver_path["relative_tolerance"]),
    });
  } catch (const ModelError& error) {
    fail(path, error.what());
  } catch (const std::invalid_argument& error) {
    if (dynamic_cast<const JsonError*>(&error) != nullptr) {
      throw;
    }
    fail(path, error.what());
  }
  return environment;
}

constexpr std::array<std::string_view, 3> load_laws{"none", "exponential", "linear"};

[[nodiscard]] JsonValue mechanics_json(const Mechanics& mechanics) {
  return JsonValue::object({
      {"drag", number(mechanics.drag)},
      {"contact_stiffness", number(mechanics.contact_stiffness)},
      {"wall_stiffness", number(mechanics.wall_stiffness)},
      {"overlap_tolerance", number(mechanics.overlap_tolerance)},
      {"candidate_margin", number(mechanics.candidate_margin)},
      {"max_overlap_recovery", number(mechanics.max_overlap_recovery)},
      {"max_growth_fraction", number(mechanics.max_growth_fraction)},
      {"max_iterations", unsigned_json(mechanics.max_iterations)},
      {"max_refinements", unsigned_json(mechanics.max_refinements)},
      {"max_step_halvings", unsigned_json(mechanics.max_step_halvings)},
      {"flow_drift", JsonValue::boolean(mechanics.flow_drift)},
      {"load", JsonValue::object({
                   {"law", name_json(load_laws[static_cast<std::size_t>(mechanics.load.law)])},
                   {"sensitivity", number(mechanics.load.sensitivity)},
                   {"free_load", number(mechanics.load.free_load)},
                   {"stall_load", number(mechanics.load.stall_load)},
               })},
      {"contact_parallel_sine_threshold", number(mechanics.contact_parallel_sine_threshold)},
      {"contact_degeneracy_epsilon", number(mechanics.contact_degeneracy_epsilon)},
      {"constraint_degeneracy_epsilon", number(mechanics.constraint_degeneracy_epsilon)},
  });
}

[[nodiscard]] Mechanics decode_mechanics(const JsonValue& value, const JsonPath& path) {
  expect_object(
      value, path,
      {"drag", "contact_stiffness", "wall_stiffness", "overlap_tolerance", "candidate_margin",
       "max_overlap_recovery", "max_growth_fraction", "max_iterations", "max_refinements",
       "max_step_halvings", "flow_drift", "load", "contact_parallel_sine_threshold",
       "contact_degeneracy_epsilon", "constraint_degeneracy_epsilon"});
  const auto real = [&](std::string_view key) { return expect_float(*value.find(key), path[key]); };
  const auto count = [&](std::string_view key) {
    return static_cast<std::uint32_t>(
        expect_unsigned(*value.find(key), path[key], 0, detail::uint32_max));
  };
  const auto& load = *value.find("load");
  const auto load_path = path["load"];
  expect_object(load, load_path, {"law", "sensitivity", "free_load", "stall_load"});
  const auto& law = expect_string(*load.find("law"), load_path["law"]);
  const auto found = std::ranges::find(load_laws, law);
  if (found == load_laws.end()) {
    fail(load_path["law"], "unknown growth load law '" + law + "'");
  }
  return {
      .drag = real("drag"),
      .contact_stiffness = real("contact_stiffness"),
      .wall_stiffness = real("wall_stiffness"),
      .overlap_tolerance = real("overlap_tolerance"),
      .candidate_margin = real("candidate_margin"),
      .max_overlap_recovery = real("max_overlap_recovery"),
      .max_growth_fraction = real("max_growth_fraction"),
      .max_iterations = count("max_iterations"),
      .max_refinements = count("max_refinements"),
      .max_step_halvings = count("max_step_halvings"),
      .flow_drift = expect_boolean(*value.find("flow_drift"), path["flow_drift"]),
      .load = {.law = static_cast<GrowthLoadLaw>(found - load_laws.begin()),
               .sensitivity = expect_float(*load.find("sensitivity"), load_path["sensitivity"]),
               .free_load = expect_float(*load.find("free_load"), load_path["free_load"]),
               .stall_load = expect_float(*load.find("stall_load"), load_path["stall_load"])},
      .contact_parallel_sine_threshold = real("contact_parallel_sine_threshold"),
      .contact_degeneracy_epsilon = real("contact_degeneracy_epsilon"),
      .constraint_degeneracy_epsilon = real("constraint_degeneracy_epsilon"),
  };
}

}  // namespace

JsonValue model_definition_to_json(const ModelDefinition& definition) {
  JsonValue::Array strains;
  for (std::size_t index = 0; index < definition.strains.size(); ++index) {
    strains.push_back(JsonValue::object({
        {"rules", strain_json(definition.strains[index].rules())},
        {"founders", array_json(definition.founders[index], founder_json)},
    }));
  }
  const auto& feedback = definition.flow_feedback;
  return JsonValue::object({
      {"name", text(definition.name)},
      {"seed", unsigned_json(definition.seed)},
      {"environment", environment_json(definition.environment)},
      {"strains", JsonValue::array(std::move(strains))},
      {"mechanics",
       definition.mechanics.has_value() ? mechanics_json(*definition.mechanics) : JsonValue{}},
      {"flow_feedback", JsonValue::object({
                            {"interval", unsigned_json(definition.flow_resolve_interval)},
                            {"drag", number(feedback.drag)},
                            {"max_volume_fraction", number(feedback.max_volume_fraction)},
                            {"averaging_radius", number(feedback.averaging_radius)},
                            {"moving_biomass", JsonValue::boolean(feedback.moving_biomass)},
                            {"fixed_cells_only", JsonValue::boolean(feedback.fixed_cells_only)},
                            {"tolerance", number(feedback.tolerance)},
                            {"max_iterations", unsigned_json(feedback.max_iterations)},
                        })},
      {"degradation", JsonValue::object({
                          {"interval", unsigned_json(definition.degradation_interval)},
                          {"averaging_radius", number(definition.degradation_radius)},
                      })},
      {"reserved_capacity", unsigned_json(definition.reserved_capacity)},
  });
}

ModelDefinition model_definition_from_json(const JsonValue& value) {
  const JsonPath path;
  expect_object(value, path,
                {"name", "seed", "environment", "strains", "mechanics", "flow_feedback",
                 "degradation", "reserved_capacity"});
  ModelDefinition definition;
  definition.name = expect_string(*value.find("name"), path["name"]);
  definition.seed = expect_unsigned(*value.find("seed"), path["seed"], 0, uint64_max);
  definition.environment = decode_environment(*value.find("environment"), path["environment"]);
  const auto strains_path = path["strains"];
  const auto& strains = expect_array(*value.find("strains"), strains_path);
  for (std::size_t index = 0; index < strains.size(); ++index) {
    const auto item_path = strains_path[index];
    expect_object(strains[index], item_path, {"rules", "founders"});
    definition.strains.push_back(
        Strain::from_rules(decode_strain(*strains[index].find("rules"), item_path["rules"])));
    definition.founders.push_back(
        decode_array(*strains[index].find("founders"), item_path["founders"], decode_founder));
  }
  definition.mechanics.reset();
  if (const auto& mechanics = *value.find("mechanics"); !mechanics.is_null()) {
    definition.mechanics = decode_mechanics(mechanics, path["mechanics"]);
  }
  const auto& feedback = *value.find("flow_feedback");
  const auto feedback_path = path["flow_feedback"];
  expect_object(feedback, feedback_path,
                {"interval", "drag", "max_volume_fraction", "averaging_radius", "moving_biomass",
                 "fixed_cells_only", "tolerance", "max_iterations"});
  definition.flow_resolve_interval =
      expect_unsigned(*feedback.find("interval"), feedback_path["interval"], 0, uint64_max);
  definition.flow_feedback = {
      .drag = expect_float(*feedback.find("drag"), feedback_path["drag"]),
      .max_volume_fraction =
          expect_float(*feedback.find("max_volume_fraction"), feedback_path["max_volume_fraction"]),
      .averaging_radius =
          expect_float(*feedback.find("averaging_radius"), feedback_path["averaging_radius"]),
      .moving_biomass =
          expect_boolean(*feedback.find("moving_biomass"), feedback_path["moving_biomass"]),
      .fixed_cells_only =
          expect_boolean(*feedback.find("fixed_cells_only"), feedback_path["fixed_cells_only"]),
      .tolerance = expect_float(*feedback.find("tolerance"), feedback_path["tolerance"]),
      .max_iterations =
          decode_count(*feedback.find("max_iterations"), feedback_path["max_iterations"]),
  };
  const auto& degradation = *value.find("degradation");
  const auto degradation_path = path["degradation"];
  expect_object(degradation, degradation_path, {"interval", "averaging_radius"});
  definition.degradation_interval =
      expect_unsigned(*degradation.find("interval"), degradation_path["interval"], 1, uint64_max);
  definition.degradation_radius =
      expect_float(*degradation.find("averaging_radius"), degradation_path["averaging_radius"]);
  definition.reserved_capacity = static_cast<std::size_t>(
      expect_unsigned(*value.find("reserved_capacity"), path["reserved_capacity"], 0,
                      std::numeric_limits<std::size_t>::max()));
  return definition;
}

}  // namespace microsimulator
