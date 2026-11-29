#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <map>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

#include "microsimulator/environment.hpp"
#include "microsimulator/signals.hpp"

// Reading a chip design's scene into device geometry.
//
// The `microfluidics` design tool describes a chip as rectangles drawn on
// layers of stated height, solves the flow through it, and writes the result
// as one JSON document, its scene. `parse_design_scene` reads that document as
// plain data, and `DesignScene::window` cuts a window out of it: the fluid
// boxes of one part of the chip, in coordinates local to the window. A
// `Layout` device takes those boxes.
//
// A scene is authoring input, like a photomask. The reader is closed: it
// parses JSON within a size bound, reads the members named here, passes over
// every other, and executes nothing. It reads scenes of one format version
// and refuses any other, since a member of another version may mean something
// else.
//
// Scene lengths are micrometers, which are also model lengths. Flow is
// reported in physical units (millimeters per second, microliters per
// minute); a model converts them with its own choice of seconds per model
// time unit.
namespace microsimulator {

inline constexpr std::size_t max_design_scene_bytes = std::size_t{64} << 20U;

// The scene format read. While the format's major version is 0, its minor is
// raised when a member changes meaning and its patch when members are added,
// so a scene of this major and minor with at least this patch holds every
// member the reader uses.
inline constexpr std::array<std::uint32_t, 2> design_scene_version{0, 6};
inline constexpr std::uint32_t design_scene_minimum_patch = 0;

// Raised when a design scene cannot be safely read or interpreted.
class DesignSceneError : public std::invalid_argument {
 public:
  using std::invalid_argument::invalid_argument;
};

// A point of the design, or an extent in it, in micrometers.
using DesignPoint = std::array<double, 2>;

// A layer of the chip: every rectangle drawn on it is a cavity this high
// above the glass.
struct DesignLayer {
  std::string name;
  double height{0.0};
};

// One rectangle drawn on a layer, by the path of what drew it.
struct DesignRectangle {
  std::string path;
  std::string layer;
  DesignPoint low{};
  DesignPoint high{};
};

// `count` placements of one outline, each `step` from the last. The
// outline's rectangles are turned counterclockwise about its own origin by
// `quarter_turns` quarter turns, then moved to `origin` plus the placement's
// index times `step`.
struct DesignRow {
  std::string path;
  std::string outline;
  DesignPoint origin{};
  DesignPoint step{};
  std::uint64_t count{0};
  std::uint64_t quarter_turns{0};
};

// Where a channel leaves a region, and the direction it leaves in.
struct DesignPort {
  std::string path;
  DesignPoint at{};
  double width{0.0};
  std::string layer;
  DesignPoint facing{};
};

// What flows through one edge of the design's flow graph. `flow_ul_min` is
// signed from `start` to `end`. `velocity_mm_s` is the mean speed in the
// edge's narrowest duct.
struct DesignFlow {
  std::string element;
  std::string start;
  std::string end;
  double flow_ul_min{0.0};
  double velocity_mm_s{0.0};
  double shear_pa{0.0};
  double reynolds{0.0};
};

// One placed region: its path, its kind, and the box about what it drew,
// when the scene states one.
struct DesignInstance {
  std::string path;
  std::string region;
  std::optional<DesignPoint> low;
  std::optional<DesignPoint> high;
};

// Where a channel passes through one side of a window. `side` is the
// window's side as a face of the device's grid. `low` and `high` bound the
// channel along that side in window coordinates: along y on an x side and
// along x on a y side. `height` is the fluid's height just inside the
// window, and `path` names what was drawn there.
struct DesignCrossing {
  GridFace side{GridFace::x_lower};
  double low{0.0};
  double high{0.0};
  double height{0.0};
  std::string path;
};

// A box of fluid, from its low corner to its high corner.
struct DesignBox {
  std::array<double, 3> low{};
  std::array<double, 3> high{};

  [[nodiscard]] bool operator==(const DesignBox&) const = default;
};

// The fluid of one rectangular part of a chip.
//
// `boxes` are in window coordinates: the window's low corner is the origin,
// the glass is z = 0, and each box rises from the glass to the height of its
// layer. `origin` is the window's low corner in design coordinates and `size`
// its extent in x and y.
//
// `crossings` are where fluid inside the window meets fluid outside it across
// one of the window's sides: the places a model opens as ports. Fluid that
// only touches a side, with a wall beyond, is not a crossing.
struct DesignWindow {
  DesignPoint origin{};
  DesignPoint size{};
  std::vector<DesignBox> boxes;
  std::vector<DesignCrossing> crossings;

  // A point of the design in window coordinates.
  [[nodiscard]] DesignPoint local(double x, double y) const noexcept {
    return {x - origin[0], y - origin[1]};
  }
  // The boxes as a `Layout` takes them.
  [[nodiscard]] std::vector<FluidBox> fluid_boxes() const;
};

// A chip design as its scene states it.
//
// `fractions` holds, for each fed species, the share from 0 to 1 of what
// arrives at each vertex of the flow graph. `pressures_mbar`, `fractions`,
// and the `start` and `end` of each flow name the same vertices. `passes` is
// whether the design passed every check of the design tool.
struct DesignScene {
  std::string version;
  std::string design;
  bool passes{false};
  std::vector<DesignLayer> layers;
  std::vector<DesignRectangle> rectangles;
  std::vector<DesignRow> rows;
  std::map<std::string, std::vector<DesignRectangle>> outlines;
  std::vector<DesignPort> ports;
  std::vector<DesignFlow> flows;
  std::map<std::string, double> pressures_mbar;
  std::optional<double> viscosity_mpa_s;
  std::map<std::string, std::map<std::string, double>> fractions;
  std::vector<DesignInstance> instances;

  // The placed region at `path`. Throws DesignSceneError when there is none.
  [[nodiscard]] const DesignInstance& instance(std::string_view path) const;
  // The flow through every edge that belongs to one region or channel.
  [[nodiscard]] std::vector<DesignFlow> flows_of(std::string_view element) const;
  // The share of what arrives at a vertex that is `species`, from 0 to 1.
  // Throws DesignSceneError for a species the design does not feed or a
  // vertex its flow graph does not have.
  [[nodiscard]] double fraction(const std::string& species, const std::string& vertex) const;
  // The fluid inside the rectangle from `low` to `high`, in design
  // coordinates. Every rectangle is clipped to the window. Of a row of
  // placements only those that reach the window are placed, so a window on a
  // chip with many thousands of repeated features costs what the window
  // holds.
  [[nodiscard]] DesignWindow window(DesignPoint low, DesignPoint high) const;
};

// Reads a chip design's scene from its JSON text.
[[nodiscard]] DesignScene parse_design_scene(std::string_view text);
// Reads the scene file a chip design was written to, of at most `max_bytes`.
[[nodiscard]] DesignScene load_design_scene(const std::filesystem::path& path,
                                            std::size_t max_bytes = max_design_scene_bytes);

}  // namespace microsimulator
