#include <nanobind/nanobind.h>
#include <nanobind/stl/filesystem.h>
#include <nanobind/stl/string.h>
#include <nanobind/stl/vector.h>

#include <cstddef>
#include <filesystem>
#include <string>
#include <vector>

#include "microsimulator/replay.hpp"

namespace nb = nanobind;
using namespace nb::literals;

void bind_replay(nb::module_& module) {
  namespace ms = microsimulator;
  nb::exception<ms::ReplayExportError>(module, "ReplayExportError", PyExc_ValueError);
  module.attr("REPLAY_FORMAT") = std::string(ms::replay_format);
  module.attr("REPLAY_VERSION") = ms::replay_format_version;
  module.attr("MAX_REPLAY_FRAMES") = ms::ReplayLimits{}.max_frames;
  module.attr("MAX_REPLAY_MANIFEST_BYTES") = ms::ReplayLimits{}.max_manifest_bytes;

  nb::class_<ms::ReplayExportSummary>(module, "ReplayExportSummary")
      .def_ro("output", &ms::ReplayExportSummary::output)
      .def_ro("frame_count", &ms::ReplayExportSummary::frame_count);

  module.def(
      "export_replay",
      [](const std::vector<std::filesystem::path>& checkpoints, const std::filesystem::path& output,
         std::size_t max_frames, std::size_t max_manifest_bytes, std::size_t max_checkpoint_bytes) {
        const nb::gil_scoped_release release;
        return ms::export_replay(checkpoints, output,
                                 {.max_frames = max_frames,
                                  .max_manifest_bytes = max_manifest_bytes,
                                  .max_checkpoint_bytes = max_checkpoint_bytes});
      },
      "checkpoints"_a, "output"_a, nb::kw_only(), "max_frames"_a = ms::ReplayLimits{}.max_frames,
      "max_manifest_bytes"_a = ms::ReplayLimits{}.max_manifest_bytes,
      "max_checkpoint_bytes"_a = ms::ReplayLimits{}.max_checkpoint_bytes);
}
