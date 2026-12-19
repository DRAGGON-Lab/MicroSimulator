#include <nanobind/nanobind.h>
#include <nanobind/stl/array.h>
#include <nanobind/stl/filesystem.h>
#include <nanobind/stl/optional.h>
#include <nanobind/stl/pair.h>
#include <nanobind/stl/string.h>
#include <nanobind/stl/vector.h>

#include <cstddef>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "core/model_access.hpp"
#include "core/simulation_io.hpp"
#include "json_convert.hpp"
#include "microsimulator/channels.hpp"
#include "microsimulator/checkpoint_file.hpp"
#include "microsimulator/json.hpp"
#include "microsimulator/model.hpp"
#include "microsimulator/names.hpp"
#include "microsimulator/scene.hpp"
#include "native_call.hpp"

namespace nb = nanobind;
using namespace nb::literals;

namespace {

using microsimulator::ChannelMetadata;
using microsimulator::ChannelMetadataError;
using microsimulator::CheckpointDocument;
using microsimulator::CheckpointError;
using microsimulator::JsonError;
using microsimulator::JsonValue;
using microsimulator::SceneError;
using microsimulator::Simulation;

constexpr std::size_t max_json_depth = 256;

// Converts Python data made of None, bool, int, float, str, list, tuple, and
// dict with string keys. An int of any magnitude keeps its exact value.
[[nodiscard]] JsonValue json_from_python(nb::handle value, std::size_t depth = 0) {
  if (depth > max_json_depth) {
    throw JsonError("nesting is too deep");
  }
  if (value.is_none()) {
    return JsonValue{};
  }
  if (PyBool_Check(value.ptr())) {
    return JsonValue::boolean(value.ptr() == Py_True);
  }
  if (PyLong_Check(value.ptr())) {
    const auto digits = nb::steal<nb::object>(PyNumber_ToBase(value.ptr(), 10));
    if (!digits.is_valid()) {
      PyErr_Clear();
      throw JsonError("integer cannot be written in decimal");
    }
    return JsonValue::integer_token(nb::cast<std::string>(digits));
  }
  if (PyFloat_Check(value.ptr())) {
    return JsonValue::number(PyFloat_AsDouble(value.ptr()));
  }
  if (PyUnicode_Check(value.ptr())) {
    Py_ssize_t size = 0;
    const char* text = PyUnicode_AsUTF8AndSize(value.ptr(), &size);
    if (text == nullptr) {
      PyErr_Clear();
      throw JsonError("string is not valid Unicode text");
    }
    return JsonValue::string(std::string(text, static_cast<std::size_t>(size)));
  }
  if (PyList_Check(value.ptr()) || PyTuple_Check(value.ptr())) {
    JsonValue::Array items;
    items.reserve(nb::len(value));
    for (const auto item : value) {
      items.push_back(json_from_python(item, depth + 1));
    }
    return JsonValue::array(std::move(items));
  }
  if (PyDict_Check(value.ptr())) {
    JsonValue::Object members;
    for (const auto [key, item] : nb::borrow<nb::dict>(value)) {
      if (!PyUnicode_Check(key.ptr())) {
        throw JsonError("object keys must be strings");
      }
      members.push_back(
          {json_from_python(key, depth + 1).as_string(), json_from_python(item, depth + 1)});
    }
    return JsonValue::object(std::move(members));
  }
  throw JsonError("value of type " +
                  nb::cast<std::string>(nb::handle(value).type().attr("__name__")) +
                  " is not JSON data");
}

[[nodiscard]] nb::object json_to_python(const JsonValue& value) {
  if (value.is_null()) {
    return nb::none();
  }
  if (value.is_boolean()) {
    return nb::bool_(value.as_boolean());
  }
  if (value.is_integer()) {
    return nb::steal<nb::object>(PyLong_FromString(value.as_integer_token().c_str(), nullptr, 10));
  }
  if (value.is_number()) {
    return nb::float_(value.as_number());
  }
  if (value.is_string()) {
    return nb::str(value.as_string().data(), value.as_string().size());
  }
  if (value.is_array()) {
    nb::list items;
    for (const auto& item : value.as_array()) {
      items.append(json_to_python(item));
    }
    return items;
  }
  nb::dict members;
  for (const auto& member : value.as_object()) {
    members[nb::str(member.key.data(), member.key.size())] = json_to_python(member.value);
  }
  return members;
}

[[nodiscard]] JsonValue checkpoint_json(nb::handle value, std::string_view role) {
  try {
    return json_from_python(value);
  } catch (const JsonError& error) {
    throw CheckpointError("checkpoint " + std::string(role) +
                          " cannot be stored as JSON: " + error.what());
  }
}

[[nodiscard]] nb::object labels_to_python(const std::optional<ChannelMetadata::Labels>& labels) {
  if (!labels.has_value()) {
    return nb::none();
  }
  nb::list items;
  for (const auto& label : *labels) {
    if (label.has_value()) {
      items.append(nb::str(label->data(), label->size()));
    } else {
      items.append(nb::none());
    }
  }
  return nb::tuple(items);
}

[[nodiscard]] std::optional<ChannelMetadata::Labels> labels_from_python(nb::handle value,
                                                                        std::string_view kind) {
  const auto path = "channel_metadata." + std::string(kind);
  if (value.is_none()) {
    return std::nullopt;
  }
  if (!PyTuple_Check(value.ptr())) {
    throw ChannelMetadataError(path + ": expected a tuple or None");
  }
  ChannelMetadata::Labels labels;
  std::size_t index = 0;
  for (const auto item : value) {
    const auto item_path = path + "[" + std::to_string(index) + "]";
    if (item.is_none()) {
      labels.emplace_back();
    } else if (PyUnicode_Check(item.ptr())) {
      Py_ssize_t size = 0;
      const char* text = PyUnicode_AsUTF8AndSize(item.ptr(), &size);
      if (text == nullptr) {
        PyErr_Clear();
        throw ChannelMetadataError(item_path + ": invalid Unicode scalar value");
      }
      labels.emplace_back(std::string(text, static_cast<std::size_t>(size)));
    } else {
      throw ChannelMetadataError(item_path + ": expected a string or None");
    }
    ++index;
  }
  return labels;
}

void bind_channels(nb::module_& module) {
  auto metadata = nb::class_<ChannelMetadata>(module, "ChannelMetadata");
  metadata
      .def(
          "__init__",
          [](ChannelMetadata* self, nb::handle species, nb::handle signals) {
            new (self) ChannelMetadata{
                .species = labels_from_python(species, "species"),
                .signals = labels_from_python(signals, "signals"),
            };
          },
          "species"_a = nb::none(), "signals"_a = nb::none())
      .def_prop_ro("species",
                   [](const ChannelMetadata& self) { return labels_to_python(self.species); })
      .def_prop_ro("signals",
                   [](const ChannelMetadata& self) { return labels_to_python(self.signals); })
      .def("resolved", &ChannelMetadata::resolved, "species_count"_a, "signal_count"_a)
      .def(
          "to_json",
          [](const ChannelMetadata& self, std::size_t species_count, std::size_t signal_count) {
            return json_to_python(
                microsimulator::channel_metadata_to_json(self, species_count, signal_count));
          },
          "species_count"_a, "signal_count"_a)
      .def_static(
          "from_json",
          [](nb::handle value, std::size_t species_count, std::size_t signal_count) {
            JsonValue document;
            try {
              document = json_from_python(value);
            } catch (const JsonError& error) {
              throw ChannelMetadataError(std::string("channel_metadata: ") + error.what());
            }
            return microsimulator::channel_metadata_from_json(document, species_count,
                                                              signal_count);
          },
          "value"_a, "species_count"_a, "signal_count"_a)
      .def("__eq__",
           [](const ChannelMetadata& self, nb::handle other) {
             return nb::isinstance<ChannelMetadata>(other) &&
                    self == nb::cast<const ChannelMetadata&>(other);
           })
      .def("__repr__", [](nb::handle self) {
        return "ChannelMetadata(species=" + std::string(nb::repr(self.attr("species")).c_str()) +
               ", signals=" + nb::repr(self.attr("signals")).c_str() + ")";
      });
  // Compared by value, so identity must not hash it.
  metadata.attr("__hash__") = nb::none();
}

void bind_checkpoint_files(nb::module_& module) {
  module.attr("CHECKPOINT_FORMAT") = std::string(microsimulator::checkpoint_format);
  module.attr("CHECKPOINT_VERSION") = microsimulator::checkpoint_format_version;
  module.attr("MAX_CHECKPOINT_BYTES") = microsimulator::max_checkpoint_bytes;

  nb::class_<CheckpointDocument>(module, "CheckpointDocument")
      .def(
          "simulation",
          [](const CheckpointDocument& self, microsimulator::BackendKind backend,
             std::uint32_t device_index) {
            return Simulation(self.simulation, {.kind = backend, .device_index = device_index});
          },
          nb::kw_only(), "backend"_a = microsimulator::BackendKind::cpu, "device_index"_a = 0)
      .def_prop_ro("model",
                   [](const CheckpointDocument& self) { return json_to_python(self.model); })
      .def_prop_ro("provenance",
                   [](const CheckpointDocument& self) { return json_to_python(self.provenance); })
      .def_ro("source_backend", &CheckpointDocument::source_backend)
      .def_prop_ro("channel_metadata", [](const CheckpointDocument& self) {
        return microsimulator::detail::channel_metadata(self);
      });

  module.def(
      "save_checkpoint",
      [](const Simulation& simulation, const std::filesystem::path& path, nb::handle model,
         nb::handle provenance) {
        microsimulator::python::BusyObjects::require_idle(&simulation);
        const CheckpointDocument document{
            .simulation = simulation.checkpoint(),
            .model = checkpoint_json(model, "model"),
            .provenance = checkpoint_json(provenance, "provenance"),
            .source_backend = simulation.backend_info(),
        };
        const nb::gil_scoped_release release;
        microsimulator::save_checkpoint(path, document);
      },
      "simulation"_a, "path"_a, "model"_a, "provenance"_a);
  module.def("load_checkpoint", &microsimulator::load_checkpoint, "path"_a,
             nb::call_guard<nb::gil_scoped_release>());
}

void bind_scenes(nb::module_& module) {
  module.attr("SCENE_FORMAT") = std::string(microsimulator::scene_format);
  module.attr("SCENE_VERSION") = microsimulator::scene_format_version;
  module.attr("MAX_SCENE_CHANNELS") = microsimulator::max_scene_channels;

  module.def(
      "dumps_scene",
      [](const microsimulator::Model& model) {
        const microsimulator::python::ReleasedCall call(&model);
        return microsimulator::encode_scene(microsimulator::capture_scene(model));
      },
      "model"_a);
  module.def(
      "save_scene",
      [](const microsimulator::Model& model, const std::filesystem::path& path) {
        const microsimulator::python::ReleasedCall call(&model);
        microsimulator::save_scene(path, microsimulator::capture_scene(model));
      },
      "model"_a, "path"_a);
  module.def(
      "dumps_simulation_scene",
      [](Simulation& simulation, const ChannelMetadata& channel_metadata) {
        const microsimulator::python::ReleasedCall call(&simulation);
        return microsimulator::encode_scene(
            microsimulator::capture_scene(simulation, channel_metadata));
      },
      "simulation"_a, nb::kw_only(), "channel_metadata"_a = ChannelMetadata{});
}

}  // namespace

namespace microsimulator::python {

JsonValue to_json(nb::handle value) {
  return json_from_python(value);
}

nb::object from_json(const JsonValue& value) {
  return json_to_python(value);
}

}  // namespace microsimulator::python

void bind_serialization(nb::module_& module) {
  nb::exception<ChannelMetadataError>(module, "ChannelMetadataError", PyExc_ValueError);
  nb::exception<CheckpointError>(module, "CheckpointError", PyExc_ValueError);
  nb::exception<SceneError>(module, "SceneError", PyExc_ValueError);
  bind_channels(module);
  bind_checkpoint_files(module);
  bind_scenes(module);
}
