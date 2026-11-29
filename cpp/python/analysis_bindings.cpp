#include <nanobind/nanobind.h>
#include <nanobind/stl/filesystem.h>
#include <nanobind/stl/optional.h>
#include <nanobind/stl/string.h>
#include <nanobind/stl/vector.h>

#include <cstdint>
#include <filesystem>
#include <optional>
#include <string>
#include <vector>

#include "json_convert.hpp"
#include "microsimulator/analysis.hpp"
#include "microsimulator/json.hpp"

namespace nb = nanobind;
using namespace nb::literals;

void bind_analysis(nb::module_& module) {
  namespace ms = microsimulator;
  nb::exception<ms::AnalysisError>(module, "AnalysisError", PyExc_ValueError);
  module.attr("ANALYSIS_FORMAT") = std::string(ms::analysis_format);
  module.attr("ANALYSIS_VERSION") = ms::analysis_format_version;

  nb::class_<ms::AnalysisSummary>(module, "AnalysisSummary")
      .def_ro("output", &ms::AnalysisSummary::output)
      .def_ro("dataset_id", &ms::AnalysisSummary::dataset_id)
      .def_ro("frame_count", &ms::AnalysisSummary::frame_count)
      .def_ro("cell_rows", &ms::AnalysisSummary::cell_rows)
      .def_ro("species_rows", &ms::AnalysisSummary::species_rows)
      .def_ro("contact_rows", &ms::AnalysisSummary::contact_rows)
      .def_ro("external_contact_rows", &ms::AnalysisSummary::external_contact_rows)
      .def_ro("signal_epochs", &ms::AnalysisSummary::signal_epochs);

  module.def(
      "export_dataset",
      [](const std::vector<std::filesystem::path>& checkpoints, const std::filesystem::path& output,
         ms::BackendKind backend, std::uint32_t device_index, bool include_contacts,
         bool include_external_contacts,
         const std::optional<ms::ContactParameters>& contact_parameters,
         const std::optional<ms::ConstraintContactParameters>& constraint_parameters,
         bool path_provenance, bool replace) {
        const ms::AnalysisOptions options{
            .backend = {.kind = backend, .device_index = device_index},
            .include_contacts = include_contacts,
            .include_external_contacts = include_external_contacts,
            .contact_parameters = contact_parameters.value_or(ms::ContactParameters{}),
            .constraint_parameters =
                constraint_parameters.value_or(ms::ConstraintContactParameters{}),
            .path_provenance = path_provenance,
            .replace = replace};
        const nb::gil_scoped_release release;
        return ms::export_dataset(checkpoints, output, options);
      },
      "checkpoints"_a, "output"_a, nb::kw_only(), "backend"_a = ms::BackendKind::cpu,
      "device_index"_a = 0, "include_contacts"_a = false, "include_external_contacts"_a = false,
      "contact_parameters"_a = nb::none(), "constraint_parameters"_a = nb::none(),
      "path_provenance"_a = false, "replace"_a = false);

  // The RFC 8785 canonical JSON of a value, as UTF-8 bytes.
  module.def(
      "canonical_json",
      [](nb::handle value) {
        const auto text = ms::canonical_json(ms::python::to_json(value));
        return nb::bytes(text.data(), text.size());
      },
      "value"_a);
}
