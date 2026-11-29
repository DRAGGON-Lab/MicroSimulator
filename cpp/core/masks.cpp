#include "microsimulator/masks.hpp"

#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <utility>

#include "microsimulator/atomic_file.hpp"

namespace microsimulator {

namespace {

[[nodiscard]] bool is_space(char character) noexcept {
  return character == ' ' || (character >= '\t' && character <= '\r') ||
         (character >= '\x1c' && character <= '\x1f');
}

[[nodiscard]] std::string_view trimmed(std::string_view text) noexcept {
  while (!text.empty() && is_space(text.front())) {
    text.remove_prefix(1);
  }
  while (!text.empty() && is_space(text.back())) {
    text.remove_suffix(1);
  }
  return text;
}

// The lines of a drawing, each without the characters that surround its
// group code or value. A carriage return followed by a line feed ends one
// line.
[[nodiscard]] std::vector<std::string_view> lines_of(std::string_view text) {
  const auto ends_line = [](char character) {
    return character == '\n' || character == '\r' || character == '\v' || character == '\f' ||
           (character >= '\x1c' && character <= '\x1e');
  };
  std::vector<std::string_view> lines;
  std::size_t start = 0;
  for (std::size_t index = 0; index < text.size(); ++index) {
    if (!ends_line(text[index])) {
      continue;
    }
    lines.push_back(trimmed(text.substr(start, index - start)));
    if (text[index] == '\r' && index + 1 < text.size() && text[index + 1] == '\n') {
      ++index;
    }
    start = index + 1;
  }
  if (start < text.size()) {
    lines.push_back(trimmed(text.substr(start)));
  }
  return lines;
}

// A name as text: a byte outside ASCII becomes the replacement character.
[[nodiscard]] std::string name_of(std::string_view value) {
  std::string name;
  name.reserve(value.size());
  for (const char character : value) {
    if (static_cast<unsigned char>(character) < 0x80U) {
      name.push_back(character);
    } else {
      name.append("\xEF\xBF\xBD");
    }
  }
  return name;
}

template <typename Number>
[[nodiscard]] Number number_of(std::string_view value, std::string_view code) {
  if (!value.empty() && value.front() == '+') {
    value.remove_prefix(1);
  }
  Number number{};
  const auto parsed = std::from_chars(value.data(), value.data() + value.size(), number);
  const bool whole = parsed.ec == std::errc{} && parsed.ptr == value.data() + value.size();
  if (!whole || !std::isfinite(static_cast<double>(number))) {
    throw MaskError("mask contains a malformed " + std::string(code) + " group");
  }
  return number;
}

[[nodiscard]] bool near(double value, double target, double tolerance) noexcept {
  return std::abs(value - target) <= tolerance;
}

}  // namespace

std::vector<MaskPolyline> parse_mask_polylines(std::string_view text, bool include_blocks) {
  const auto lines = lines_of(text);
  if (lines.size() < 2) {
    throw MaskError("mask is not a group-coded DXF document");
  }

  std::vector<MaskPolyline> polylines;
  bool in_entities = false;
  bool in_blocks = false;
  std::optional<std::string> block_name;
  bool pending_block_name = false;
  bool collecting = false;
  MaskPolyline current;
  std::vector<double> xs;
  std::vector<double> ys;

  const auto finish = [&] {
    if (collecting && xs.size() == ys.size() && xs.size() >= 2) {
      current.vertices.resize(xs.size());
      for (std::size_t index = 0; index < xs.size(); ++index) {
        current.vertices[index] = {xs[index], ys[index]};
      }
      current.block = block_name;
      polylines.push_back(std::move(current));
    }
    collecting = false;
  };

  std::size_t index = 0;
  while (index + 1 < lines.size()) {
    const auto code = lines[index];
    const auto value = lines[index + 1];
    index += 2;
    if (code != "0") {
      if (pending_block_name && code == "2") {
        block_name = name_of(value);
        pending_block_name = false;
      } else if (collecting) {
        if (code == "8") {
          current.layer = name_of(value);
        } else if (code == "70") {
          current.closed = (number_of<std::int64_t>(value, code) & 1) != 0;
        } else if (code == "10") {
          xs.push_back(number_of<double>(value, code));
        } else if (code == "20") {
          ys.push_back(number_of<double>(value, code));
        }
      }
      continue;
    }
    finish();
    pending_block_name = false;
    if (value == "SECTION") {
      // A section names itself in the group pair that follows: code 2, then
      // the name. Anything else leaves the section unnamed.
      const bool named = index + 1 < lines.size() && lines[index] == "2";
      const auto section = named ? lines[index + 1] : std::string_view{};
      in_entities = section == "ENTITIES";
      in_blocks = section == "BLOCKS";
    } else if (value == "ENDSEC") {
      in_entities = false;
      in_blocks = false;
    } else if (value == "BLOCK") {
      pending_block_name = true;
    } else if (value == "ENDBLK") {
      block_name.reset();
    } else if (value == "LWPOLYLINE" &&
               (in_entities || (include_blocks && in_blocks && block_name.has_value()))) {
      collecting = true;
      current = MaskPolyline{};
      xs.clear();
      ys.clear();
    }
  }
  finish();
  if (polylines.empty()) {
    throw MaskError("mask contains no model-space polylines");
  }
  return polylines;
}

std::vector<MaskPolyline> load_mask_polylines(const std::filesystem::path& path,
                                              std::size_t max_bytes, bool include_blocks) {
  std::string encoded;
  try {
    encoded = read_file_prefix(path, max_bytes + 1);
  } catch (const FileError&) {
    throw MaskError("could not read mask " + path_text(path));
  }
  if (encoded.empty()) {
    throw MaskError("mask file is empty");
  }
  if (encoded.size() > max_bytes) {
    throw MaskError("mask exceeds the " + std::to_string(max_bytes) + "-byte limit");
  }
  return parse_mask_polylines(encoded, include_blocks);
}

std::vector<MaskRectangle> extract_rectangles(std::span<const MaskPolyline> polylines,
                                              const std::optional<std::string>& layer,
                                              double unit_scale, double alignment_tolerance) {
  if (!std::isfinite(unit_scale) || unit_scale <= 0.0) {
    throw MaskError("unit scale must be positive");
  }
  if (!(alignment_tolerance >= 0.0)) {
    throw MaskError("alignment tolerance must not be negative");
  }
  std::vector<MaskRectangle> rectangles;
  for (const auto& polyline : polylines) {
    if (layer.has_value() && polyline.layer != *layer) {
      continue;
    }
    const auto& vertices = polyline.vertices;
    if (!polyline.closed || vertices.size() < 4 || vertices.size() > 5) {
      continue;
    }
    const auto [low_x, high_x] =
        std::ranges::minmax(vertices, {}, [](const auto& vertex) { return vertex[0]; });
    const auto [low_y, high_y] =
        std::ranges::minmax(vertices, {}, [](const auto& vertex) { return vertex[1]; });
    const double x0 = low_x[0];
    const double x1 = high_x[0];
    const double y0 = low_y[1];
    const double y1 = high_y[1];
    if (x1 - x0 <= 0.0 || y1 - y0 <= 0.0) {
      continue;
    }
    const std::array<std::array<double, 2>, 4> corners{{{x0, y0}, {x0, y1}, {x1, y0}, {x1, y1}}};
    std::array<bool, 4> matched{};
    bool aligned = true;
    for (const auto& vertex : vertices) {
      const auto corner = std::ranges::find_if(corners, [&](const auto& candidate) {
        return near(vertex[0], candidate[0], alignment_tolerance) &&
               near(vertex[1], candidate[1], alignment_tolerance);
      });
      if (corner == corners.end()) {
        aligned = false;
        break;
      }
      matched[static_cast<std::size_t>(corner - corners.begin())] = true;
    }
    if (!aligned || !std::ranges::all_of(matched, [](bool reached) { return reached; })) {
      continue;
    }
    rectangles.push_back({.layer = polyline.layer,
                          .center = {(x0 + x1) * 0.5 * unit_scale, (y0 + y1) * 0.5 * unit_scale},
                          .width = (x1 - x0) * unit_scale,
                          .height = (y1 - y0) * unit_scale});
  }
  return rectangles;
}

std::vector<MaskRectangle> match_rectangles(std::span<const MaskRectangle> rectangles, double width,
                                            double height, double tolerance, bool allow_rotated) {
  if (!(width > 0.0) || !(height > 0.0) || !(tolerance >= 0.0)) {
    throw MaskError("match dimensions must be positive and tolerance non-negative");
  }
  std::vector<MaskRectangle> matching;
  for (const auto& rectangle : rectangles) {
    const bool direct =
        near(rectangle.width, width, tolerance) && near(rectangle.height, height, tolerance);
    const bool rotated =
        near(rectangle.width, height, tolerance) && near(rectangle.height, width, tolerance);
    if (direct || (allow_rotated && rotated)) {
      matching.push_back(rectangle);
    }
  }
  return matching;
}

}  // namespace microsimulator
