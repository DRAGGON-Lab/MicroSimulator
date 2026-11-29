#include <bit>
#include <cmath>
#include <cstdlib>
#include <cstring>
#include <exception>
#include <filesystem>
#include <memory>
#include <new>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "json_reader.hpp"
#include "microsimulator/atomic_file.hpp"
#include "microsimulator/backend.hpp"
#include "microsimulator/checkpoint_file.hpp"
#include "microsimulator/json.hpp"
#include "microsimulator/model.hpp"
#include "microsimulator/names.hpp"
#include "microsimulator/scene.hpp"
#include "microsimulator/session.h"
#include "microsimulator/sha256.hpp"

// One model being run, and the run it is built from.
struct ms_session {
  microsimulator::RunDefinition run;
  microsimulator::Backend backend;
  float time_step{0.0F};
  std::unique_ptr<microsimulator::Model> model;
  std::uint64_t revision{0};
};

namespace {

namespace ms = microsimulator;
using ms::JsonValue;
using ms::detail::floats_to_json;
using ms::detail::name_json;

// The bytes a frame carries are the engine's own binary32 values.
static_assert(std::endian::native == std::endian::little);

// A failure with the status the caller receives for it.
struct Failure {
  ms_status status;
  std::string message;
};

void clear(ms_bytes* bytes) noexcept {
  if (bytes != nullptr) {
    *bytes = {.data = nullptr, .size = 0};
  }
}

// Hands a copy of the bytes to the caller, followed by a zero byte.
void give(ms_bytes* target, std::span<const std::uint8_t> bytes) {
  auto* data = static_cast<std::uint8_t*>(std::malloc(bytes.size() + 1));
  if (data == nullptr) {
    throw std::bad_alloc();
  }
  if (!bytes.empty()) {
    std::memcpy(data, bytes.data(), bytes.size());
  }
  data[bytes.size()] = 0;
  *target = {.data = data, .size = bytes.size()};
}

void give(ms_bytes* target, std::string_view text) {
  give(target, std::span(reinterpret_cast<const std::uint8_t*>(text.data()), text.size()));
}

void require(bool held, const char* what) {
  if (!held) {
    throw Failure{.status = MS_INVALID_ARGUMENT, .message = what};
  }
}

// Runs the body and turns whatever it throws into a status and a message.
template <typename Body>
ms_status guarded(ms_bytes* error, Body&& body) noexcept {
  clear(error);
  ms_status status = MS_INTERNAL_ERROR;
  std::string message;
  try {
    body();
    return MS_OK;
  } catch (const Failure& failure) {
    status = failure.status;
    message = failure.message;
  } catch (const ms::JsonError& failure) {
    status = MS_INVALID_DOCUMENT;
    message = failure.what();
  } catch (const ms::ModelError& failure) {
    status = MS_MODEL_ERROR;
    message = failure.path().empty() ? std::string(failure.what())
                                     : "model spec" + failure.path() + ": " + failure.what();
  } catch (const ms::CheckpointError& failure) {
    status = MS_IO_ERROR;
    message = failure.what();
  } catch (const ms::FileError& failure) {
    status = MS_IO_ERROR;
    message = failure.what();
  } catch (const std::filesystem::filesystem_error& failure) {
    status = MS_IO_ERROR;
    message = failure.what();
  } catch (const std::invalid_argument& failure) {
    status = MS_MODEL_ERROR;
    message = failure.what();
  } catch (const std::exception& failure) {
    message = failure.what();
  } catch (...) {
    message = "an unknown failure";
  }
  if (error != nullptr) {
    try {
      give(error, message);
    } catch (...) {
      clear(error);
    }
  }
  return status;
}

[[nodiscard]] std::optional<ms::BackendKind> kind_of(ms_backend backend) noexcept {
  switch (backend) {
    case MS_BACKEND_CPU:
      return ms::BackendKind::cpu;
    case MS_BACKEND_METAL:
      return ms::BackendKind::metal;
    case MS_BACKEND_CUDA:
      return ms::BackendKind::cuda;
    case MS_BACKEND_FROM_RUN:
      break;
  }
  return std::nullopt;
}

// The backend a session of a run uses: the one the options name, or the
// run's. Never another one in its place.
[[nodiscard]] ms::Backend backend_for(const ms::RunDefinition& run,
                                      const ms_session_options& options) {
  ms::Backend backend = run.backend;
  if (options.backend != MS_BACKEND_FROM_RUN) {
    const auto kind = kind_of(options.backend);
    require(kind.has_value(), "unknown backend");
    backend = {.kind = *kind, .device_index = options.device_index};
  }
  if (!ms::backend_available(backend.kind, backend.device_index)) {
    throw Failure{.status = MS_BACKEND_UNAVAILABLE,
                  .message = "backend '" + std::string(ms::backend_kind_name(backend.kind)) +
                             "' device " + std::to_string(backend.device_index) +
                             " is not available on this machine"};
  }
  return backend;
}

// The time step a session of a run steps by, which the run then states.
[[nodiscard]] float time_step_for(ms::RunDefinition& run, const ms_session_options& options) {
  require(std::isfinite(options.time_step) && options.time_step >= 0.0F,
          "a time step must be finite and not negative");
  if (options.time_step > 0.0F) {
    run.time_step = options.time_step;
  }
  const auto step = run.time_step.has_value() ? run.time_step : run.model->time_step;
  if (!step.has_value()) {
    throw Failure{.status = MS_INVALID_DOCUMENT,
                  .message = "neither the run nor its model states a time step; give one"};
  }
  return *step;
}

[[nodiscard]] ms::ChannelMetadata channel_metadata(const ms::Model& model) {
  const auto labels = [](const std::vector<std::string>& names) {
    return ms::ChannelMetadata::Labels(names.begin(), names.end());
  };
  return {.species = labels(model.symbols().species), .signals = labels(model.symbols().signals)};
}

[[nodiscard]] std::string_view bytes_of(const std::vector<float>& values) noexcept {
  return {reinterpret_cast<const char*>(values.data()), values.size() * sizeof(float)};
}

// What a frame header says of bytes that follow it.
[[nodiscard]] JsonValue announced(std::string_view bytes) {
  return JsonValue::object({
      {"encoding", name_json("float32-le")},
      {"byte_length", JsonValue::integer(std::uint64_t{bytes.size()})},
      {"sha256", JsonValue::string(ms::sha256_hex(bytes))},
  });
}

[[nodiscard]] JsonValue boundary_json(const ms::SceneGridBoundary& boundary) {
  return JsonValue::object({
      {"kind", name_json(ms::grid_boundary_kind_name(boundary.kind))},
      {"values", floats_to_json(boundary.values)},
  });
}

template <typename Values, typename Encode>
[[nodiscard]] JsonValue array_json(const Values& values, Encode&& encode) {
  JsonValue::Array items;
  for (const auto& value : values) {
    items.push_back(encode(value));
  }
  return JsonValue::array(std::move(items));
}

// The header of a frame and the bytes that follow it, as live viewer
// protocol v2 gives them.
void write_frame(const ms_session& session, const ms_frame_options& options, ms_bytes* header,
                 ms_bytes* levels) {
  const auto& model = *session.model;
  std::optional<ms::SignalGridVelocityField> velocity;
  auto frame = ms::capture_scene(model.simulation(), channel_metadata(model),
                                 options.velocity ? &velocity : nullptr);

  JsonValue described;
  std::string payload;
  if (frame.signal_grid.has_value()) {
    const auto& grid = *frame.signal_grid;
    const auto real = [](float value) { return JsonValue::number(static_cast<double>(value)); };
    const auto level_bytes = bytes_of(grid.levels);
    payload.assign(level_bytes);
    JsonValue::Object members{
        {"signal_count", JsonValue::integer(std::uint64_t{grid.signal_count})},
        {"shape",
         array_json(grid.shape,
                    [](std::uint32_t sites) { return JsonValue::integer(std::uint64_t{sites}); })},
        {"origin", array_json(grid.origin, real)},
        {"spacing", array_json(grid.spacing, real)},
        {"boundaries", JsonValue::object({
                           {"x_lower", boundary_json(grid.x_lower)},
                           {"x_upper", boundary_json(grid.x_upper)},
                           {"y_lower", boundary_json(grid.y_lower)},
                           {"y_upper", boundary_json(grid.y_upper)},
                           {"z_lower", boundary_json(grid.z_lower)},
                           {"z_upper", boundary_json(grid.z_upper)},
                       })},
        {"labels",
         array_json(frame.channel_metadata.signals.value_or(ms::ChannelMetadata::Labels{}),
                    [](const std::optional<std::string>& label) {
                      return label.has_value() ? JsonValue::string(*label) : JsonValue();
                    })},
        {"levels", announced(level_bytes)},
    };
    if (velocity.has_value()) {
      std::string faces;
      for (const auto* values : {&velocity->x_faces, &velocity->y_faces, &velocity->z_faces}) {
        faces.append(bytes_of(*values));
      }
      members.push_back({"velocity_faces", announced(faces)});
      payload.append(faces);
    }
    described = JsonValue::object(std::move(members));
    // The scene of a frame holds no grid: its levels follow as bytes.
    frame.signal_grid.reset();
    frame.channel_metadata.signals.reset();
  }

  std::string text = R"({"type":"frame","revision":)" + std::to_string(session.revision) +
                     R"(,"completed_steps":)" + std::to_string(model.completed_steps()) +
                     R"(,"playing":)" + (options.playing ? "true" : "false") +
                     R"(,"checkpoint_enabled":)" + (options.checkpoint_enabled ? "true" : "false") +
                     R"(,"scene":)" + ms::canonical_json(ms::scene_document(frame)) +
                     R"(,"signal_grid":)" + ms::canonical_json(described) + "}";
  give(header, text);
  if (!payload.empty()) {
    try {
      give(levels, payload);
    } catch (...) {
      ms_bytes_free(header);
      throw;
    }
  }
}

// Builds the model of a session's run at step zero.
void build(ms_session& session) {
  session.model = std::make_unique<ms::Model>(session.run, session.backend);
}

[[nodiscard]] const ms_session_options& options_or_default(const ms_session_options* options) {
  static const ms_session_options none{};
  return options == nullptr ? none : *options;
}

}  // namespace

extern "C" {

const char* ms_version(void) {
  return MICROSIMULATOR_VERSION;
}

bool ms_backend_available(ms_backend backend, uint32_t device_index) {
  const auto kind = kind_of(backend);
  return kind.has_value() && ms::backend_available(*kind, device_index);
}

size_t ms_backend_device_count(ms_backend backend) {
  const auto kind = kind_of(backend);
  return kind.has_value() ? ms::backend_device_count(*kind) : 0;
}

void ms_bytes_free(ms_bytes* bytes) {
  if (bytes != nullptr) {
    std::free(bytes->data);
    clear(bytes);
  }
}

ms_status ms_validate_document(const char* json, size_t size, ms_bytes* issues_json,
                               ms_bytes* error) {
  clear(issues_json);
  return guarded(error, [&] {
    require(json != nullptr && issues_json != nullptr, "a null argument");
    const auto issues = ms::validate_document(ms::parse_json(std::string_view(json, size)));
    give(issues_json, ms::canonical_json(array_json(issues, [](const ms::DocumentIssue& issue) {
           return JsonValue::object({
               {"path", JsonValue::string(issue.path)},
               {"message", JsonValue::string(issue.message)},
           });
         })));
  });
}

ms_status ms_session_create(const char* json, size_t size, const ms_session_options* options,
                            ms_session** session, ms_bytes* error) {
  if (session != nullptr) {
    *session = nullptr;
  }
  return guarded(error, [&] {
    require(json != nullptr && session != nullptr, "a null argument");
    const auto& chosen = options_or_default(options);
    auto made = std::make_unique<ms_session>();
    made->run = ms::resolve_document(ms::parse_json(std::string_view(json, size)));
    made->backend = backend_for(made->run, chosen);
    made->time_step = time_step_for(made->run, chosen);
    build(*made);
    *session = made.release();
  });
}

ms_status ms_session_load(const char* checkpoint_path, const ms_session_options* options,
                          ms_session** session, ms_bytes* error) {
  if (session != nullptr) {
    *session = nullptr;
  }
  return guarded(error, [&] {
    require(checkpoint_path != nullptr && session != nullptr, "a null argument");
    const auto& chosen = options_or_default(options);
    const std::filesystem::path path(
        std::u8string(reinterpret_cast<const char8_t*>(checkpoint_path)));
    auto made = std::make_unique<ms_session>();
    {
      // The run a checkpoint holds names the backend, which decides how the
      // model is read.
      const auto document = ms::load_checkpoint(path);
      const auto* definition =
          document.controller.is_object() ? document.controller.find("definition") : nullptr;
      if (definition == nullptr) {
        throw ms::CheckpointError("checkpoint does not hold a model");
      }
      made->run = ms::resolve_document(*definition);
    }
    made->backend = backend_for(made->run, chosen);
    made->time_step = time_step_for(made->run, chosen);
    made->model = std::make_unique<ms::Model>(ms::Model::load(path, made->backend));
    *session = made.release();
  });
}

void ms_session_destroy(ms_session* session) {
  delete session;
}

ms_status ms_session_step(ms_session* session, uint64_t steps, ms_bytes* error) {
  return guarded(error, [&] {
    require(session != nullptr, "a null session");
    std::uint64_t taken = 0;
    try {
      for (; taken < steps; ++taken) {
        session->model->step(session->time_step);
      }
    } catch (...) {
      session->revision += taken > 0 ? 1 : 0;
      throw;
    }
    session->revision += taken > 0 ? 1 : 0;
  });
}

ms_status ms_session_reset(ms_session* session, ms_bytes* error) {
  return guarded(error, [&] {
    require(session != nullptr, "a null session");
    build(*session);
    ++session->revision;
  });
}

ms_status ms_session_get_state(const ms_session* session, ms_session_state* state) {
  if (session == nullptr || state == nullptr) {
    return MS_INVALID_ARGUMENT;
  }
  const auto& model = *session->model;
  const auto& stop = session->run.stop;
  *state = {
      .completed_steps = model.completed_steps(),
      .revision = session->revision,
      .cell_count = model.cell_count(),
      .time = model.time(),
      .time_step = session->time_step,
      .stop_reached = (stop.steps.has_value() && model.completed_steps() >= *stop.steps) ||
                      (stop.cell_count.has_value() && model.cell_count() >= *stop.cell_count),
  };
  return MS_OK;
}

ms_status ms_session_frame(const ms_session* session, const ms_frame_options* options,
                           ms_bytes* header_json, ms_bytes* levels, ms_bytes* error) {
  clear(header_json);
  clear(levels);
  return guarded(error, [&] {
    require(session != nullptr && header_json != nullptr && levels != nullptr, "a null argument");
    static const ms_frame_options none{};
    write_frame(*session, options == nullptr ? none : *options, header_json, levels);
  });
}

ms_status ms_session_save(const ms_session* session, const char* path, bool overwrite,
                          ms_bytes* error) {
  return guarded(error, [&] {
    require(session != nullptr && path != nullptr, "a null argument");
    const std::filesystem::path destination(std::u8string(reinterpret_cast<const char8_t*>(path)));
    if (!overwrite && std::filesystem::exists(destination)) {
      throw Failure{.status = MS_IO_ERROR,
                    .message = "checkpoint output already exists: " + destination.string()};
    }
    session->model->save(destination);
  });
}

ms_status ms_session_run_document(const ms_session* session, ms_bytes* json, ms_bytes* error) {
  clear(json);
  return guarded(error, [&] {
    require(session != nullptr && json != nullptr, "a null argument");
    auto run = session->model->run_definition();
    run.time_step = session->time_step;
    give(json, ms::pretty_json(ms::run_definition_to_json(run)));
  });
}

}  // extern "C"
