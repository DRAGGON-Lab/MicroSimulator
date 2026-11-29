#include <nanobind/nanobind.h>
#include <nanobind/stl/filesystem.h>
#include <nanobind/stl/string.h>
#include <nanobind/stl/string_view.h>

#include <filesystem>
#include <string_view>
#include <vector>

#include "microsimulator/sbml.hpp"

namespace nb = nanobind;
using namespace nb::literals;

namespace {

namespace ms = microsimulator;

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

void bind_sbml(nb::module_& module) {
  nb::exception<ms::SBMLImportError>(module, "SBMLImportError", PyExc_ValueError);

  nb::class_<ms::SBMLRateModel>(module, "SBMLRateModel")
      .def_ro("model_id", &ms::SBMLRateModel::model_id)
      .def_ro("model_name", &ms::SBMLRateModel::model_name)
      .def_prop_ro("species_ids",
                   [](const ms::SBMLRateModel& self) { return tuple_of(self.species_ids); })
      .def_prop_ro("species_names",
                   [](const ms::SBMLRateModel& self) { return tuple_of(self.species_names); })
      .def_prop_ro("initial_levels",
                   [](const ms::SBMLRateModel& self) { return tuple_of(self.initial_levels); })
      .def_ro("rate_plan", &ms::SBMLRateModel::rate_plan)
      // The importer reports no warnings: what it does not take, it refuses.
      .def_prop_ro("warnings", [](const ms::SBMLRateModel&) { return nb::tuple(); })
      .def_prop_ro("channel_metadata", &ms::SBMLRateModel::channel_metadata)
      .def_prop_ro("species_count",
                   [](const ms::SBMLRateModel& self) { return self.species_ids.size(); })
      .def_prop_ro("species",
                   [](const ms::SBMLRateModel& self) { return tuple_of(self.species()); })
      .def("rates",
           [](const ms::SBMLRateModel& self) {
             nb::dict rates;
             for (const auto& [symbol, rate] : self.rates()) {
               rates[nb::cast(symbol)] = nb::cast(rate);
             }
             return rates;
           })
      .def(
          "apply",
          [](const ms::SBMLRateModel& self, nb::handle strain) {
            self.apply(nb::cast<ms::Strain&>(strain));
            return nb::borrow(strain);
          },
          "strain"_a);

  module.def(
      "parse_sbml",
      [](std::string_view source) {
        const nb::gil_scoped_release release;
        return ms::parse_sbml(source);
      },
      "source"_a);
  module.def(
      "load_sbml",
      [](const std::filesystem::path& path) {
        const nb::gil_scoped_release release;
        return ms::load_sbml(path);
      },
      "path"_a);
}
