#include <nanobind/nanobind.h>
#include <nanobind/stl/filesystem.h>
#include <nanobind/stl/optional.h>
#include <nanobind/stl/string.h>

#include <cstdint>
#include <filesystem>
#include <optional>
#include <utility>

#include "json_convert.hpp"
#include "microsimulator/model.hpp"
#include "microsimulator/session.hpp"
#include "native_call.hpp"

namespace nb = nanobind;
using namespace nb::literals;

namespace {

namespace ms = microsimulator;
using ms::python::BusyObjects;
using ms::python::ReleasedCall;

[[nodiscard]] ms::SessionOptions options_of(const std::optional<ms::Backend>& backend,
                                            float time_step) {
  return {.backend = backend, .time_step = time_step};
}

template <typename Member>
[[nodiscard]] auto state_of(Member member) {
  return [member](const ms::Session& session) {
    BusyObjects::require_idle(&session);
    return session.state().*member;
  };
}

}  // namespace

void bind_session(nb::module_& module) {
  nb::exception<ms::SessionError>(module, "SessionError", PyExc_RuntimeError);

  nb::class_<ms::Session>(module, "Session")
      .def(
          "__init__",
          [](ms::Session* self, nb::handle document, const std::optional<ms::Backend>& backend,
             float time_step) {
            auto run = ms::resolve_document(ms::python::to_json(document));
            const nb::gil_scoped_release release;
            new (self) ms::Session(std::move(run), options_of(backend, time_step));
          },
          "document"_a, nb::kw_only(), "backend"_a = nb::none(), "time_step"_a = 0.0F)
      .def_static(
          "load",
          [](const std::filesystem::path& path, const std::optional<ms::Backend>& backend,
             float time_step) {
            const nb::gil_scoped_release release;
            return ms::Session::load(path, options_of(backend, time_step));
          },
          "path"_a, nb::kw_only(), "backend"_a = nb::none(), "time_step"_a = 0.0F)
      .def(
          "step",
          [](ms::Session& session, std::uint64_t steps) {
            const ReleasedCall call(&session);
            return session.step(steps);
          },
          "steps"_a = 1)
      // Callable while another thread is inside `step`.
      .def("interrupt", &ms::Session::interrupt)
      .def("reset",
           [](ms::Session& session) {
             const ReleasedCall call(&session);
             session.reset();
           })
      .def(
          "frame",
          [](const ms::Session& session, bool playing, bool checkpoint_enabled, bool velocity,
             bool growth) {
            ms::SessionFrame frame;
            {
              const ReleasedCall call(&session);
              frame = session.frame({.playing = playing,
                                     .checkpoint_enabled = checkpoint_enabled,
                                     .velocity = velocity,
                                     .growth = growth});
            }
            nb::object levels = nb::none();
            if (!frame.levels.empty()) {
              levels = nb::bytes(frame.levels.data(), frame.levels.size());
            }
            return nb::make_tuple(nb::str(frame.header.data(), frame.header.size()), levels);
          },
          nb::kw_only(), "playing"_a = false, "checkpoint_enabled"_a = false, "velocity"_a = false,
          "growth"_a = false)
      .def(
          "save",
          [](const ms::Session& session, const std::filesystem::path& path, bool overwrite,
             nb::handle provenance) {
            const auto recorded =
                provenance.is_none() ? ms::JsonValue::object({}) : ms::python::to_json(provenance);
            const ReleasedCall call(&session);
            session.save(path, overwrite, recorded);
          },
          "path"_a, nb::kw_only(), "overwrite"_a = false, "provenance"_a = nb::none())
      .def_prop_ro("completed_steps", state_of(&ms::SessionState::completed_steps))
      .def_prop_ro("revision", state_of(&ms::SessionState::revision))
      .def_prop_ro("cell_count", state_of(&ms::SessionState::cell_count))
      .def_prop_ro("time", state_of(&ms::SessionState::time))
      .def_prop_ro("stop_reached", state_of(&ms::SessionState::stop_reached))
      .def_prop_ro("time_step", &ms::Session::time_step)
      .def_prop_ro("run_definition", [](const ms::Session& session) {
        BusyObjects::require_idle(&session);
        return ms::python::from_json(ms::run_definition_to_json(session.run_definition()));
      });
}
