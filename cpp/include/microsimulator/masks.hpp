#pragma once

#include <array>
#include <cstddef>
#include <filesystem>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

// Extraction of device geometry from photomask CAD.
//
// A mask DXF is authoring input: geometry is read once into plain data and a
// running model never touches CAD. The reader is minimal and closed. It reads
// `LWPOLYLINE` outlines from the `ENTITIES` section of an ASCII DXF, and on
// request from block definitions, and passes over every other entity kind.
// It reads four groups of a polyline: its layer (8), its flags (70), and its
// vertex coordinates (10 and 20). Entities are not filtered by space, so a
// paper-space polyline in `ENTITIES` is read like any other. Files are
// size-bounded and nothing is executed.
//
// Coordinates remain in drawing units unless the caller gives
// `extract_rectangles` a `unit_scale`; the reader does not infer physical
// units from a DXF header or file convention.
namespace microsimulator {

inline constexpr std::size_t max_mask_bytes = std::size_t{64} << 20U;

// Raised when a mask file cannot be safely read or interpreted.
class MaskError : public std::invalid_argument {
 public:
  using std::invalid_argument::invalid_argument;
};

// One polyline of a mask drawing, in drawing units.
struct MaskPolyline {
  std::string layer;
  bool closed{false};
  std::vector<std::array<double, 2>> vertices;
  // The block definition the polyline is drawn in. None for model space.
  std::optional<std::string> block;

  [[nodiscard]] bool operator==(const MaskPolyline&) const = default;
};

// An axis-aligned rectangle of a mask, by its center and size.
struct MaskRectangle {
  std::string layer;
  std::array<double, 2> center{};
  double width{0.0};
  double height{0.0};

  [[nodiscard]] bool operator==(const MaskRectangle&) const = default;
};

// Reads the polylines of ASCII DXF text.
//
// Polylines of the `ENTITIES` section always load. With `include_blocks`,
// polylines inside block definitions load as authored and carry their block
// name. INSERT transforms are not applied, so block geometry means what it
// says only where its definition uses the wanted coordinates directly.
//
// Throws MaskError for text that is not group-coded DXF, a group that is not
// a finite decimal number where one is read, and a drawing with no polyline.
[[nodiscard]] std::vector<MaskPolyline> parse_mask_polylines(std::string_view text,
                                                             bool include_blocks = false);
// Reads the polylines of an ASCII DXF mask file of at most `max_bytes`.
[[nodiscard]] std::vector<MaskPolyline> load_mask_polylines(const std::filesystem::path& path,
                                                            std::size_t max_bytes = max_mask_bytes,
                                                            bool include_blocks = false);

// The closed axis-aligned rectangles among the polylines, optionally those of
// one layer.
//
// A rectangle is a closed outline of four or five vertices (the fifth may
// repeat the first) whose vertices lie, within `alignment_tolerance`, on the
// four corners of its bounding box and reach all four. Coordinates and sizes
// are multiplied by `unit_scale`.
[[nodiscard]] std::vector<MaskRectangle> extract_rectangles(
    std::span<const MaskPolyline> polylines, const std::optional<std::string>& layer = {},
    double unit_scale = 1.0, double alignment_tolerance = 1.0e-9);

// The rectangles whose size matches `width` by `height` within `tolerance`,
// in the rectangles' own units. With `allow_rotated` the swapped orientation
// also matches.
[[nodiscard]] std::vector<MaskRectangle> match_rectangles(std::span<const MaskRectangle> rectangles,
                                                          double width, double height,
                                                          double tolerance = 1.0,
                                                          bool allow_rotated = true);

}  // namespace microsimulator
