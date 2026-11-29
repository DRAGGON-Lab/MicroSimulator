#include <nanobind/nanobind.h>
#include <nanobind/stl/array.h>
#include <nanobind/stl/filesystem.h>
#include <nanobind/stl/map.h>
#include <nanobind/stl/optional.h>
#include <nanobind/stl/string.h>
#include <nanobind/stl/string_view.h>

#include <array>
#include <cstddef>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "microsimulator/design.hpp"

namespace nb = nanobind;
using namespace nb::literals;

namespace {

namespace ms = microsimulator;

template <std::size_t Count>
[[nodiscard]] nb::tuple point(const std::array<double, Count>& values) {
  nb::list items;
  for (const double value : values) {
    items.append(value);
  }
  return nb::tuple(items);
}

[[nodiscard]] nb::object optional_point(const std::optional<ms::DesignPoint>& values) {
  return values.has_value() ? nb::object(point(*values)) : nb::none();
}

// The values as an immutable Python sequence.
template <typename Value, typename Encode>
[[nodiscard]] nb::tuple tuple_of(const std::vector<Value>& values, Encode&& encode) {
  nb::list items;
  for (const auto& value : values) {
    items.append(encode(value));
  }
  return nb::tuple(items);
}

template <typename Value>
[[nodiscard]] nb::tuple tuple_of(const std::vector<Value>& values) {
  return tuple_of(values, [](const Value& value) { return nb::cast(value); });
}

// A read-only property that gives a point as a tuple.
template <typename Class>
[[nodiscard]] auto point_of(ms::DesignPoint Class::* member) {
  return [member](const Class& self) { return point(self.*member); };
}

}  // namespace

void bind_design(nb::module_& module) {
  nb::exception<ms::DesignSceneError>(module, "DesignSceneError", PyExc_ValueError);
  module.attr("MAX_DESIGN_SCENE_BYTES") = ms::max_design_scene_bytes;
  module.attr("DESIGN_SCENE_VERSION") =
      nb::make_tuple(ms::design_scene_version[0], ms::design_scene_version[1]);
  module.attr("DESIGN_SCENE_MINIMUM_PATCH") = ms::design_scene_minimum_patch;

  nb::class_<ms::DesignLayer>(module, "DesignLayer")
      .def_ro("name", &ms::DesignLayer::name)
      .def_ro("height", &ms::DesignLayer::height);
  nb::class_<ms::DesignRectangle>(module, "DesignRectangle")
      .def_ro("path", &ms::DesignRectangle::path)
      .def_ro("layer", &ms::DesignRectangle::layer)
      .def_prop_ro("low", point_of(&ms::DesignRectangle::low))
      .def_prop_ro("high", point_of(&ms::DesignRectangle::high));
  nb::class_<ms::DesignRow>(module, "DesignRow")
      .def_ro("path", &ms::DesignRow::path)
      .def_ro("outline", &ms::DesignRow::outline)
      .def_prop_ro("origin", point_of(&ms::DesignRow::origin))
      .def_prop_ro("step", point_of(&ms::DesignRow::step))
      .def_ro("count", &ms::DesignRow::count)
      .def_ro("quarter_turns", &ms::DesignRow::quarter_turns);
  nb::class_<ms::DesignPort>(module, "DesignPort")
      .def_ro("path", &ms::DesignPort::path)
      .def_prop_ro("at", point_of(&ms::DesignPort::at))
      .def_ro("width", &ms::DesignPort::width)
      .def_ro("layer", &ms::DesignPort::layer)
      .def_prop_ro("facing", point_of(&ms::DesignPort::facing));
  nb::class_<ms::DesignFlow>(module, "DesignFlow")
      .def_ro("element", &ms::DesignFlow::element)
      .def_ro("start", &ms::DesignFlow::start)
      .def_ro("end", &ms::DesignFlow::end)
      .def_ro("flow_ul_min", &ms::DesignFlow::flow_ul_min)
      .def_ro("velocity_mm_s", &ms::DesignFlow::velocity_mm_s)
      .def_ro("shear_pa", &ms::DesignFlow::shear_pa)
      .def_ro("reynolds", &ms::DesignFlow::reynolds);
  nb::class_<ms::DesignInstance>(module, "DesignInstance")
      .def_ro("path", &ms::DesignInstance::path)
      .def_ro("region", &ms::DesignInstance::region)
      .def_prop_ro("low", [](const ms::DesignInstance& self) { return optional_point(self.low); })
      .def_prop_ro("high",
                   [](const ms::DesignInstance& self) { return optional_point(self.high); });
  nb::class_<ms::DesignCrossing>(module, "DesignCrossing")
      .def_ro("side", &ms::DesignCrossing::side)
      .def_ro("low", &ms::DesignCrossing::low)
      .def_ro("high", &ms::DesignCrossing::high)
      .def_ro("height", &ms::DesignCrossing::height)
      .def_ro("path", &ms::DesignCrossing::path);
  nb::class_<ms::DesignWindow>(module, "DesignWindow")
      .def_prop_ro("origin", point_of(&ms::DesignWindow::origin))
      .def_prop_ro("size", point_of(&ms::DesignWindow::size))
      .def_prop_ro("boxes",
                   [](const ms::DesignWindow& self) {
                     return tuple_of(self.boxes, [](const ms::DesignBox& box) {
                       return nb::make_tuple(point(box.low), point(box.high));
                     });
                   })
      .def_prop_ro("crossings",
                   [](const ms::DesignWindow& self) { return tuple_of(self.crossings); })
      .def(
          "local",
          [](const ms::DesignWindow& self, double x, double y) { return point(self.local(x, y)); },
          "x"_a, "y"_a);

  nb::class_<ms::DesignScene>(module, "DesignScene")
      .def_ro("version", &ms::DesignScene::version)
      .def_ro("design", &ms::DesignScene::design)
      .def_ro("passes", &ms::DesignScene::passes)
      .def_prop_ro("layers", [](const ms::DesignScene& self) { return tuple_of(self.layers); })
      .def_prop_ro("rectangles",
                   [](const ms::DesignScene& self) { return tuple_of(self.rectangles); })
      .def_prop_ro("rows", [](const ms::DesignScene& self) { return tuple_of(self.rows); })
      .def_prop_ro("outlines",
                   [](const ms::DesignScene& self) {
                     nb::dict outlines;
                     for (const auto& [name, shapes] : self.outlines) {
                       outlines[nb::str(name.data(), name.size())] = tuple_of(shapes);
                     }
                     return outlines;
                   })
      .def_prop_ro("ports", [](const ms::DesignScene& self) { return tuple_of(self.ports); })
      .def_prop_ro("flows", [](const ms::DesignScene& self) { return tuple_of(self.flows); })
      .def_ro("pressures_mbar", &ms::DesignScene::pressures_mbar)
      .def_ro("viscosity_mpa_s", &ms::DesignScene::viscosity_mpa_s)
      .def_ro("fractions", &ms::DesignScene::fractions)
      .def_prop_ro("instances",
                   [](const ms::DesignScene& self) { return tuple_of(self.instances); })
      .def(
          "instance",
          [](const ms::DesignScene& self, std::string_view path) { return self.instance(path); },
          "path"_a)
      .def(
          "flows_of",
          [](const ms::DesignScene& self, std::string_view element) {
            return tuple_of(self.flows_of(element));
          },
          "element"_a)
      .def("fraction", &ms::DesignScene::fraction, "species"_a, "vertex"_a)
      .def(
          "window",
          [](const ms::DesignScene& self, ms::DesignPoint low, ms::DesignPoint high) {
            const nb::gil_scoped_release release;
            return self.window(low, high);
          },
          "low"_a, "high"_a);

  module.def(
      "parse_design_scene",
      [](std::string_view text) {
        const nb::gil_scoped_release release;
        return ms::parse_design_scene(text);
      },
      "text"_a);
  module.def(
      "load_design_scene",
      [](const std::filesystem::path& path, std::size_t max_bytes) {
        const nb::gil_scoped_release release;
        return ms::load_design_scene(path, max_bytes);
      },
      "path"_a, nb::kw_only(), "max_bytes"_a = ms::max_design_scene_bytes);
}
