#include "microsimulator/design.hpp"

#include <algorithm>
#include <charconv>
#include <cmath>
#include <limits>
#include <string>
#include <tuple>
#include <utility>

#include "microsimulator/atomic_file.hpp"
#include "microsimulator/json.hpp"

namespace microsimulator {

namespace {

// A drawn rectangle near a window.
struct Drawn {
  std::string path;
  double height{0.0};
  DesignPoint corner{};
  DesignPoint far{};
};

[[nodiscard]] std::string in_quotes(std::string_view text) {
  return "'" + std::string(text) + "'";
}

[[nodiscard]] const JsonValue& field(const JsonValue& held, std::string_view name) {
  const auto* value = held.find(name);
  if (value == nullptr) {
    throw DesignSceneError("design scene has no " + in_quotes(name));
  }
  return *value;
}

[[nodiscard]] const JsonValue& mapping(const JsonValue& value, const std::string& what) {
  if (!value.is_object()) {
    throw DesignSceneError(what + " must be a JSON object");
  }
  return value;
}

[[nodiscard]] const JsonValue::Array& sequence(const JsonValue& value, const std::string& what) {
  if (!value.is_array()) {
    throw DesignSceneError(what + " must be a JSON array");
  }
  return value.as_array();
}

[[nodiscard]] std::string text_of(const JsonValue& value, const std::string& what) {
  if (!value.is_string()) {
    throw DesignSceneError(what + " must be a string");
  }
  return value.as_string();
}

[[nodiscard]] bool flag(const JsonValue& value, const std::string& what) {
  if (!value.is_boolean()) {
    throw DesignSceneError(what + " must be true or false");
  }
  return value.as_boolean();
}

[[nodiscard]] double number(const JsonValue& value, const std::string& what) {
  double result = 0.0;
  if (value.is_integer()) {
    result = std::stod(value.as_integer_token());
  } else if (value.is_number()) {
    result = value.as_number();
  } else {
    throw DesignSceneError(what + " must be a number");
  }
  if (!std::isfinite(result)) {
    throw DesignSceneError(what + " must be finite");
  }
  return result;
}

[[nodiscard]] std::uint64_t count_of(const JsonValue& value, const std::string& what) {
  std::uint64_t result = 0;
  if (value.is_integer()) {
    const auto& token = value.as_integer_token();
    const auto parsed = std::from_chars(token.data(), token.data() + token.size(), result);
    if (parsed.ec == std::errc{} && parsed.ptr == token.data() + token.size()) {
      return result;
    }
  }
  throw DesignSceneError(what + " must be a non-negative whole number");
}

[[nodiscard]] std::map<std::string, double> numbers(const JsonValue& value,
                                                    const std::string& what) {
  std::map<std::string, double> result;
  for (const auto& member : mapping(value, what).as_object()) {
    result.emplace(member.key, number(member.value, what + "[" + in_quotes(member.key) + "]"));
  }
  return result;
}

[[nodiscard]] DesignPoint pair_of(const JsonValue& value, const std::string& what) {
  const auto& held = sequence(value, what);
  if (held.size() != 2) {
    throw DesignSceneError(what + " must hold two numbers");
  }
  return {number(held[0], what), number(held[1], what)};
}

[[nodiscard]] std::pair<DesignPoint, DesignPoint> corners(const JsonValue& value,
                                                          const std::string& what) {
  const auto& held = sequence(value, what);
  if (held.size() != 4) {
    throw DesignSceneError(what + " must hold four numbers");
  }
  const DesignPoint low{number(held[0], what), number(held[1], what)};
  const DesignPoint high{number(held[2], what), number(held[3], what)};
  if (high[0] < low[0] || high[1] < low[1]) {
    throw DesignSceneError(what + " must run from its low corner to its high corner");
  }
  return {low, high};
}

[[nodiscard]] DesignLayer layer_of(const JsonValue& value) {
  const auto& held = mapping(value, "a layer");
  const double height = number(field(held, "height_um"), "a layer's height_um");
  if (height <= 0.0) {
    throw DesignSceneError("a layer's height_um must be positive");
  }
  return {.name = text_of(field(held, "name"), "a layer's name"), .height = height};
}

[[nodiscard]] DesignRectangle rectangle_of(const JsonValue& value) {
  const auto& held = mapping(value, "a shape");
  const auto [low, high] = corners(field(held, "rect"), "a shape's rect");
  return {.path = text_of(field(held, "path"), "a shape's path"),
          .layer = text_of(field(held, "layer"), "a shape's layer"),
          .low = low,
          .high = high};
}

[[nodiscard]] DesignRow row_of(const JsonValue& value) {
  const auto& held = mapping(value, "a translates row");
  return {.path = text_of(field(held, "path"), "a row's path"),
          .outline = text_of(field(held, "outline"), "a row's outline"),
          .origin = pair_of(field(held, "origin"), "a row's origin"),
          .step = pair_of(field(held, "step"), "a row's step"),
          .count = count_of(field(held, "count"), "a row's count"),
          .quarter_turns = count_of(field(held, "quarter_turns"), "a row's quarter_turns")};
}

[[nodiscard]] DesignPort port_of(const JsonValue& value) {
  const auto& held = mapping(value, "a port");
  return {.path = text_of(field(held, "path"), "a port's path"),
          .at = pair_of(field(held, "at"), "a port's at"),
          .width = number(field(held, "width_um"), "a port's width_um"),
          .layer = text_of(field(held, "layer"), "a port's layer"),
          .facing = pair_of(field(held, "facing"), "a port's facing")};
}

[[nodiscard]] DesignFlow flow_of(const JsonValue& value) {
  const auto& held = mapping(value, "a flow");
  return {.element = text_of(field(held, "element"), "a flow's element"),
          .start = text_of(field(held, "start"), "a flow's start"),
          .end = text_of(field(held, "end"), "a flow's end"),
          .flow_ul_min = number(field(held, "flow_ul_min"), "a flow's flow_ul_min"),
          .velocity_mm_s = number(field(held, "velocity_mm_s"), "a flow's velocity_mm_s"),
          .shear_pa = number(field(held, "shear_pa"), "a flow's shear_pa"),
          .reynolds = number(field(held, "reynolds"), "a flow's reynolds")};
}

[[nodiscard]] DesignInstance instance_of(const JsonValue& value) {
  const auto& held = mapping(value, "an instance");
  DesignInstance instance{.path = text_of(field(held, "path"), "an instance's path"),
                          .region = text_of(field(held, "region"), "an instance's region"),
                          .low = std::nullopt,
                          .high = std::nullopt};
  const auto* rect = held.find("rect");
  if (rect != nullptr && !rect->is_null()) {
    const auto [low, high] = corners(*rect, "an instance's rect");
    instance.low = low;
    instance.high = high;
  }
  return instance;
}

// One numeric component of a semantic version: digits with no leading zero.
[[nodiscard]] std::optional<std::uint64_t> version_part(std::string_view part) {
  if (part.empty() || (part.size() > 1 && part.front() == '0') ||
      !std::ranges::all_of(part, [](char digit) { return digit >= '0' && digit <= '9'; })) {
    return std::nullopt;
  }
  std::uint64_t value = 0;
  const auto parsed = std::from_chars(part.data(), part.data() + part.size(), value);
  if (parsed.ec != std::errc{}) {
    return std::numeric_limits<std::uint64_t>::max();
  }
  return value;
}

[[nodiscard]] std::string checked_version(const JsonValue* version) {
  const auto major = std::to_string(design_scene_version[0]);
  const auto minor = std::to_string(design_scene_version[1]);
  const auto read = major + "." + minor + "." + std::to_string(design_scene_minimum_patch) +
                    " and later patches of " + major + "." + minor;
  if (version == nullptr || !version->is_string()) {
    throw DesignSceneError("design scene states no semantic version; this reader takes " + read);
  }
  const std::string& stated = version->as_string();
  const auto first = stated.find('.');
  const auto second = first == std::string::npos ? first : stated.find('.', first + 1);
  std::array<std::optional<std::uint64_t>, 3> parts;
  if (second != std::string::npos) {
    const std::string_view view(stated);
    parts = {version_part(view.substr(0, first)),
             version_part(view.substr(first + 1, second - first - 1)),
             version_part(view.substr(second + 1))};
  }
  if (!parts[0].has_value() || !parts[1].has_value() || !parts[2].has_value()) {
    throw DesignSceneError("design scene version " + in_quotes(stated) +
                           " is not a semantic version; this reader takes " + read);
  }
  if (*parts[0] != design_scene_version[0] || *parts[1] != design_scene_version[1] ||
      *parts[2] < design_scene_minimum_patch) {
    throw DesignSceneError("design scene is version " + stated + "; this reader takes " + read);
  }
  return stated;
}

// A rectangle's corners after whole counterclockwise quarter turns about the
// origin.
[[nodiscard]] std::pair<DesignPoint, DesignPoint> turned(const DesignRectangle& rectangle,
                                                         std::uint64_t quarter_turns) {
  const double x0 = rectangle.low[0];
  const double y0 = rectangle.low[1];
  const double x1 = rectangle.high[0];
  const double y1 = rectangle.high[1];
  switch (quarter_turns % 4) {
    case 0:
      return {{x0, y0}, {x1, y1}};
    case 1:
      return {{-y1, x0}, {-y0, x1}};
    case 2:
      return {{-x1, -y1}, {-x0, -y0}};
    default:
      return {{y0, -x1}, {y1, -x0}};
  }
}

// The placements of a row whose rectangle may reach or touch the window, as
// the first index and the one past the last.
//
// The range is the interval of indices that overlap the window on both axes,
// widened by one against rounding and so that a placement lying against the
// window's side from outside is among them; clipping discards any that do
// not reach inside.
[[nodiscard]] std::pair<std::uint64_t, std::uint64_t> reaching(const DesignRow& row,
                                                               DesignPoint corner, DesignPoint far,
                                                               DesignPoint low, DesignPoint high) {
  // Indices as real numbers: a row's count may exceed what a window reaches
  // by many orders of magnitude.
  double first = 0.0;
  double last = static_cast<double>(row.count) - 1.0;
  for (const std::size_t axis : {std::size_t{0}, std::size_t{1}}) {
    const double step = row.step[axis];
    const double start = corner[axis] + row.origin[axis];
    const double end = far[axis] + row.origin[axis];
    if (step == 0.0) {
      if (end < low[axis] || start > high[axis]) {
        return {0, 0};
      }
      continue;
    }
    // A placement overlaps when its far edge is past the window's low edge
    // and its near edge is short of the window's high edge.
    const auto bounds = std::minmax({(low[axis] - end) / step, (high[axis] - start) / step});
    first = std::max(first, std::floor(bounds.first) - 1.0);
    last = std::min(last, std::ceil(bounds.second) + 1.0);
  }
  if (row.step[0] == 0.0 && row.step[1] == 0.0) {
    // Every placement is the same rectangle: one stands for them all.
    last = std::min(last, first);
  }
  if (!(last >= first)) {
    return {0, 0};
  }
  return {static_cast<std::uint64_t>(first), static_cast<std::uint64_t>(last) + 1};
}

// Whether a rectangle holds the points just above, or just below, a
// coordinate.
[[nodiscard]] bool holds(const Drawn& drawn, std::size_t axis, double at, bool above) {
  const double start = drawn.corner[axis];
  const double end = drawn.far[axis];
  return above ? start <= at && at < end : start < at && at <= end;
}

// The height and path of the tallest rectangle that spans a coordinate.
[[nodiscard]] std::pair<double, std::string> tallest(const std::vector<const Drawn*>& drawn,
                                                     std::size_t along, double at) {
  std::pair<double, std::string> best{0.0, ""};
  bool found = false;
  for (const auto* each : drawn) {
    if (each->corner[along] < at && at < each->far[along]) {
      const std::pair<double, std::string> candidate{each->height, each->path};
      if (!found || candidate > best) {
        best = candidate;
        found = true;
      }
    }
  }
  return best;
}

// Where fluid inside a window meets fluid outside it across a side.
[[nodiscard]] std::vector<DesignCrossing> crossings_of(const std::vector<Drawn>& near,
                                                       DesignPoint low, DesignPoint high) {
  struct Side {
    GridFace face;
    std::size_t axis;
    double at;
    bool upper;
  };
  const std::array<Side, 4> sides{{
      {GridFace::x_lower, 0, low[0], false},
      {GridFace::x_upper, 0, high[0], true},
      {GridFace::y_lower, 1, low[1], false},
      {GridFace::y_upper, 1, high[1], true},
  }};
  std::vector<DesignCrossing> crossings;
  for (const auto& side : sides) {
    const std::size_t along = 1 - side.axis;
    // A rectangle lies inside the side when it holds the points just within
    // the window there, and outside it when it holds those just beyond.
    std::vector<const Drawn*> inside;
    std::vector<const Drawn*> outside;
    std::vector<double> edges;
    for (const auto& drawn : near) {
      const bool within = holds(drawn, side.axis, side.at, !side.upper);
      const bool beyond = holds(drawn, side.axis, side.at, side.upper);
      if (within) {
        inside.push_back(&drawn);
      }
      if (beyond) {
        outside.push_back(&drawn);
      }
      if (within || beyond) {
        for (const double edge : {drawn.corner[along], drawn.far[along]}) {
          edges.push_back(std::min(std::max(edge, low[along]), high[along]));
        }
      }
    }
    std::ranges::sort(edges);
    edges.erase(std::unique(edges.begin(), edges.end()), edges.end());

    std::optional<double> open_from;
    double height = 0.0;
    std::string path;
    for (std::size_t index = 0; index + 1 < edges.size(); ++index) {
      const double start = edges[index];
      const double middle = (start + edges[index + 1]) * 0.5;
      const auto within = tallest(inside, along, middle);
      const auto beyond = tallest(outside, along, middle);
      const bool crosses = within.first > 0.0 && beyond.first > 0.0;
      if (open_from.has_value() && (!crosses || within.first != height)) {
        crossings.push_back({.side = side.face,
                             .low = *open_from - low[along],
                             .high = start - low[along],
                             .height = height,
                             .path = path});
        open_from.reset();
      }
      if (crosses && !open_from.has_value()) {
        open_from = start;
        height = within.first;
        path = within.second;
      }
    }
    if (open_from.has_value()) {
      crossings.push_back({.side = side.face,
                           .low = *open_from - low[along],
                           .high = edges.back() - low[along],
                           .height = height,
                           .path = path});
    }
  }
  return crossings;
}

}  // namespace

std::vector<FluidBox> DesignWindow::fluid_boxes() const {
  std::vector<FluidBox> result;
  result.reserve(boxes.size());
  const auto vec3 = [](const std::array<double, 3>& point) {
    return Vec3{static_cast<float>(point[0]), static_cast<float>(point[1]),
                static_cast<float>(point[2])};
  };
  for (const auto& box : boxes) {
    result.push_back({.low = vec3(box.low), .high = vec3(box.high)});
  }
  return result;
}

const DesignInstance& DesignScene::instance(std::string_view path) const {
  for (const auto& instance : instances) {
    if (instance.path == path) {
      return instance;
    }
  }
  throw DesignSceneError("the design places no region at " + in_quotes(path));
}

std::vector<DesignFlow> DesignScene::flows_of(std::string_view element) const {
  std::vector<DesignFlow> result;
  for (const auto& flow : flows) {
    if (flow.element == element) {
      result.push_back(flow);
    }
  }
  return result;
}

double DesignScene::fraction(const std::string& species, const std::string& vertex) const {
  const auto shares = fractions.find(species);
  if (shares == fractions.end()) {
    throw DesignSceneError("the design feeds no species " + in_quotes(species));
  }
  const auto share = shares->second.find(vertex);
  if (share == shares->second.end()) {
    throw DesignSceneError("the design's flow graph has no vertex " + in_quotes(vertex));
  }
  return share->second;
}

DesignWindow DesignScene::window(DesignPoint low, DesignPoint high) const {
  if (!std::isfinite(low[0]) || !std::isfinite(low[1]) || !std::isfinite(high[0]) ||
      !std::isfinite(high[1])) {
    throw DesignSceneError("a window's corners must be finite");
  }
  if (high[0] <= low[0] || high[1] <= low[1]) {
    throw DesignSceneError("a window's high corner must lie beyond its low corner");
  }
  std::map<std::string, double, std::less<>> heights;
  for (const auto& layer : layers) {
    heights[layer.name] = layer.height;
  }
  DesignWindow window{
      .origin = low, .size = {high[0] - low[0], high[1] - low[1]}, .boxes = {}, .crossings = {}};
  std::vector<Drawn> near;
  const auto clip = [&](const std::string& path, const std::string& layer, DesignPoint corner,
                        DesignPoint far) {
    const auto height = heights.find(layer);
    if (height == heights.end()) {
      throw DesignSceneError("a rectangle is drawn on unknown layer " + in_quotes(layer));
    }
    if (far[0] > corner[0] && far[1] > corner[1]) {
      near.push_back({.path = path, .height = height->second, .corner = corner, .far = far});
    }
    const double x0 = std::max(corner[0], low[0]);
    const double y0 = std::max(corner[1], low[1]);
    const double x1 = std::min(far[0], high[0]);
    const double y1 = std::min(far[1], high[1]);
    if (x1 > x0 && y1 > y0) {
      window.boxes.push_back({.low = {x0 - low[0], y0 - low[1], 0.0},
                              .high = {x1 - low[0], y1 - low[1], height->second}});
    }
  };
  for (const auto& rectangle : rectangles) {
    clip(rectangle.path, rectangle.layer, rectangle.low, rectangle.high);
  }
  for (const auto& row : rows) {
    const auto outline = outlines.find(row.outline);
    if (outline == outlines.end()) {
      throw DesignSceneError("row " + in_quotes(row.path) + " places unknown outline " +
                             in_quotes(row.outline));
    }
    for (const auto& rectangle : outline->second) {
      const auto [corner, far] = turned(rectangle, row.quarter_turns);
      const auto [first, end] = reaching(row, corner, far, low, high);
      for (auto index = first; index < end; ++index) {
        const double dx = row.origin[0] + static_cast<double>(index) * row.step[0];
        const double dy = row.origin[1] + static_cast<double>(index) * row.step[1];
        clip(row.path, rectangle.layer, {corner[0] + dx, corner[1] + dy},
             {far[0] + dx, far[1] + dy});
      }
    }
  }
  window.crossings = crossings_of(near, low, high);
  return window;
}

DesignScene parse_design_scene(std::string_view text) {
  JsonValue document;
  try {
    document = parse_json(text);
  } catch (const JsonError& error) {
    throw DesignSceneError(std::string("design scene is not valid JSON: ") + error.what());
  }
  const auto& held = mapping(document, "the scene");
  DesignScene scene;
  scene.version = checked_version(held.find("version"));
  const auto each = [&held](const char* name) -> const JsonValue::Array& {
    return sequence(field(held, name), name);
  };
  for (const auto& member : mapping(field(held, "outlines"), "outlines").as_object()) {
    auto& outline = scene.outlines[member.key];
    for (const auto& shape : sequence(member.value, "outline " + in_quotes(member.key))) {
      outline.push_back(rectangle_of(shape));
    }
  }
  scene.design = text_of(field(held, "design"), "design");
  scene.passes = flag(field(held, "passes"), "passes");
  for (const auto& layer : each("layers")) {
    scene.layers.push_back(layer_of(layer));
  }
  for (const auto& shape : each("shapes")) {
    scene.rectangles.push_back(rectangle_of(shape));
  }
  for (const auto& row : each("translates")) {
    scene.rows.push_back(row_of(row));
  }
  for (const auto& port : each("ports")) {
    scene.ports.push_back(port_of(port));
  }
  for (const auto& flow : each("flows")) {
    scene.flows.push_back(flow_of(flow));
  }
  scene.pressures_mbar = numbers(field(held, "pressures_mbar"), "pressures_mbar");
  const auto* viscosity = held.find("viscosity_mpa_s");
  if (viscosity != nullptr && !viscosity->is_null()) {
    scene.viscosity_mpa_s = number(*viscosity, "viscosity_mpa_s");
  }
  for (const auto& member : mapping(field(held, "fractions"), "fractions").as_object()) {
    scene.fractions[member.key] = numbers(member.value, "fractions of " + in_quotes(member.key));
  }
  for (const auto& instance : each("instances")) {
    scene.instances.push_back(instance_of(instance));
  }
  return scene;
}

DesignScene load_design_scene(const std::filesystem::path& path, std::size_t max_bytes) {
  std::string encoded;
  try {
    encoded = read_file_prefix(path, max_bytes + 1);
  } catch (const FileError&) {
    throw DesignSceneError("could not read design scene " + path_text(path));
  }
  if (encoded.size() > max_bytes) {
    throw DesignSceneError("design scene exceeds the " + std::to_string(max_bytes) + "-byte limit");
  }
  return parse_design_scene(encoded);
}

}  // namespace microsimulator
