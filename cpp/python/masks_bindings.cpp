#include <nanobind/nanobind.h>
#include <nanobind/operators.h>
#include <nanobind/stl/array.h>
#include <nanobind/stl/filesystem.h>
#include <nanobind/stl/optional.h>
#include <nanobind/stl/string.h>
#include <nanobind/stl/vector.h>

#include <array>
#include <cstddef>
#include <filesystem>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "microsimulator/masks.hpp"

namespace nb = nanobind;
using namespace nb::literals;

namespace {

namespace ms = microsimulator;

[[nodiscard]] nb::tuple pair_of(const std::array<double, 2>& values) {
  return nb::make_tuple(values[0], values[1]);
}

// The values as an immutable Python sequence.
template <typename Value>
[[nodiscard]] nb::tuple tuple_of(const std::vector<Value>& values) {
  nb::list items;
  for (const auto& value : values) {
    items.append(nb::cast(value));
  }
  return nb::tuple(items);
}

}  // namespace

void bind_masks(nb::module_& module) {
  nb::exception<ms::MaskError>(module, "MaskError", PyExc_ValueError);
  module.attr("MAX_MASK_BYTES") = ms::max_mask_bytes;

  nb::class_<ms::MaskPolyline>(module, "MaskPolyline")
      .def(
          "__init__",
          [](ms::MaskPolyline* self, std::string layer, bool closed,
             std::vector<std::array<double, 2>> vertices, std::optional<std::string> block) {
            new (self) ms::MaskPolyline{.layer = std::move(layer),
                                        .closed = closed,
                                        .vertices = std::move(vertices),
                                        .block = std::move(block)};
          },
          "layer"_a, "closed"_a, "vertices"_a, "block"_a = nb::none())
      .def_ro("layer", &ms::MaskPolyline::layer)
      .def_ro("closed", &ms::MaskPolyline::closed)
      .def_prop_ro("vertices",
                   [](const ms::MaskPolyline& self) {
                     nb::list vertices;
                     for (const auto& vertex : self.vertices) {
                       vertices.append(pair_of(vertex));
                     }
                     return nb::tuple(vertices);
                   })
      .def_ro("block", &ms::MaskPolyline::block)
      .def(nb::self == nb::self);
  nb::class_<ms::MaskRectangle>(module, "MaskRectangle")
      .def(
          "__init__",
          [](ms::MaskRectangle* self, std::string layer, std::array<double, 2> center, double width,
             double height) {
            new (self) ms::MaskRectangle{
                .layer = std::move(layer), .center = center, .width = width, .height = height};
          },
          "layer"_a, "center"_a, "width"_a, "height"_a)
      .def_ro("layer", &ms::MaskRectangle::layer)
      .def_prop_ro("center", [](const ms::MaskRectangle& self) { return pair_of(self.center); })
      .def_ro("width", &ms::MaskRectangle::width)
      .def_ro("height", &ms::MaskRectangle::height)
      .def(nb::self == nb::self);

  module.def(
      "load_mask_polylines",
      [](const std::filesystem::path& path, std::size_t max_bytes, bool include_blocks) {
        std::vector<ms::MaskPolyline> polylines;
        {
          const nb::gil_scoped_release release;
          polylines = ms::load_mask_polylines(path, max_bytes, include_blocks);
        }
        return tuple_of(polylines);
      },
      "path"_a, nb::kw_only(), "max_bytes"_a = ms::max_mask_bytes, "include_blocks"_a = false);
  module.def(
      "extract_rectangles",
      [](const std::vector<ms::MaskPolyline>& polylines, const std::optional<std::string>& layer,
         double unit_scale, double alignment_tolerance) {
        return tuple_of(ms::extract_rectangles(polylines, layer, unit_scale, alignment_tolerance));
      },
      "polylines"_a, nb::kw_only(), "layer"_a = nb::none(), "unit_scale"_a = 1.0,
      "alignment_tolerance"_a = 1.0e-9);
  module.def(
      "match_rectangles",
      [](const std::vector<ms::MaskRectangle>& rectangles, double width, double height,
         double tolerance, bool allow_rotated) {
        return tuple_of(ms::match_rectangles(rectangles, width, height, tolerance, allow_rotated));
      },
      "rectangles"_a, "width"_a, "height"_a, nb::kw_only(), "tolerance"_a = 1.0,
      "allow_rotated"_a = true);
}
