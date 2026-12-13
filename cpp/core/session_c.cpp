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

#include "microsimulator/atomic_file.hpp"
#include "microsimulator/backend.hpp"
#include "microsimulator/checkpoint_file.hpp"
#include "microsimulator/json.hpp"
#include "microsimulator/model.hpp"
#include "microsimulator/names.hpp"
#include "microsimulator/session.h"
#include "microsimulator/session.hpp"

// One model being run.
struct ms_session {
  microsimulator::Session session;
};

namespace {

namespace ms = microsimulator;
using ms::JsonValue;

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

[[nodiscard]] ms_status status_of(ms::SessionError::Kind kind) noexcept {
  switch (kind) {
    case ms::SessionError::Kind::invalid_argument:
      return MS_INVALID_ARGUMENT;
    case ms::SessionError::Kind::missing_time_step:
    case ms::SessionError::Kind::missing_stop:
      return MS_INVALID_DOCUMENT;
    case ms::SessionError::Kind::backend_unavailable:
      return MS_BACKEND_UNAVAILABLE;
    case ms::SessionError::Kind::output_exists:
      return MS_IO_ERROR;
  }
  return MS_INTERNAL_ERROR;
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
  } catch (const ms::SessionError& failure) {
    status = status_of(failure.kind());
    message = failure.what();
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

// What the options ask of a session.
[[nodiscard]] ms::SessionOptions session_options(const ms_session_options* options) {
  if (options == nullptr) {
    return {};
  }
  ms::SessionOptions chosen{.backend = std::nullopt, .time_step = options->time_step};
  if (options->backend != MS_BACKEND_FROM_RUN) {
    const auto kind = kind_of(options->backend);
    require(kind.has_value(), "unknown backend");
    chosen.backend = ms::Backend{.kind = *kind, .device_index = options->device_index};
  }
  return chosen;
}

template <typename Values, typename Encode>
[[nodiscard]] JsonValue array_json(const Values& values, Encode&& encode) {
  JsonValue::Array items;
  for (const auto& value : values) {
    items.push_back(encode(value));
  }
  return JsonValue::array(std::move(items));
}

[[nodiscard]] const char* stop_reason_name(ms::StopReason reason) noexcept {
  switch (reason) {
    case ms::StopReason::step_limit:
      return "step_limit";
    case ms::StopReason::cell_count:
      return "cell_count";
    case ms::StopReason::interrupted:
      return "interrupted";
  }
  return "step_limit";
}

[[nodiscard]] JsonValue path_json(const std::filesystem::path& path) {
  return JsonValue::string(ms::path_text(path));
}

[[nodiscard]] std::filesystem::path path_of(const char* text) {
  return {std::u8string(reinterpret_cast<const char8_t*>(text))};
}

ms_status read_frame(bool growth, const ms_session* session, const ms_frame_options* options,
                     ms_bytes* header_json, ms_bytes* levels, ms_bytes* error) {
  clear(header_json);
  clear(levels);
  return guarded(error, [&] {
    require(session != nullptr && header_json != nullptr && levels != nullptr, "a null argument");
    const auto frame = session->session.frame(
        options == nullptr ? ms::FrameOptions{.growth = growth}
                           : ms::FrameOptions{.playing = options->playing,
                                              .checkpoint_enabled = options->checkpoint_enabled,
                                              .velocity = options->velocity,
                                              .growth = growth});
    give(header_json, frame.header);
    if (!frame.levels.empty()) {
      try {
        give(levels, frame.levels);
      } catch (...) {
        ms_bytes_free(header_json);
        throw;
      }
    }
  });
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

ms_status ms_normalize_document(const char* json, size_t size, ms_bytes* normalized_json,
                                ms_bytes* error) {
  clear(normalized_json);
  return guarded(error, [&] {
    require(json != nullptr && normalized_json != nullptr, "a null argument");
    give(normalized_json,
         ms::canonical_json(ms::normalize_document(ms::parse_json(std::string_view(json, size)))));
  });
}

ms_status ms_session_create(const char* json, size_t size, const ms_session_options* options,
                            ms_session** session, ms_bytes* error) {
  if (session != nullptr) {
    *session = nullptr;
  }
  return guarded(error, [&] {
    require(json != nullptr && session != nullptr, "a null argument");
    const auto chosen = session_options(options);
    *session = new ms_session{
        ms::Session(ms::resolve_document(ms::parse_json(std::string_view(json, size))), chosen)};
  });
}

ms_status ms_session_load(const char* checkpoint_path, const ms_session_options* options,
                          ms_session** session, ms_bytes* error) {
  if (session != nullptr) {
    *session = nullptr;
  }
  return guarded(error, [&] {
    require(checkpoint_path != nullptr && session != nullptr, "a null argument");
    const auto chosen = session_options(options);
    *session = new ms_session{ms::Session::load(path_of(checkpoint_path), chosen)};
  });
}

void ms_session_destroy(ms_session* session) {
  delete session;
}

ms_status ms_session_step(ms_session* session, uint64_t steps, ms_bytes* error) {
  return guarded(error, [&] {
    require(session != nullptr, "a null session");
    session->session.step(steps);
  });
}

ms_status ms_session_run(ms_session* session, bool overwrite, ms_bytes* report_json,
                         ms_bytes* error) {
  clear(report_json);
  return guarded(error, [&] {
    require(session != nullptr && report_json != nullptr, "a null argument");
    const auto report = session->session.run(overwrite);
    give(report_json,
         ms::canonical_json(JsonValue::object({
             {"completed_steps", JsonValue::integer(report.completed_steps)},
             {"stop_reason", JsonValue::string(stop_reason_name(report.stop_reason))},
             {"time", JsonValue::number(report.time)},
             {"cell_count", JsonValue::integer(std::uint64_t{report.cell_count})},
             {"output", report.output.empty() ? JsonValue{} : path_json(report.output)},
             {"periodic_checkpoints", array_json(report.periodic_checkpoints, path_json)},
         })));
  });
}

void ms_session_interrupt(ms_session* session) {
  if (session != nullptr) {
    session->session.interrupt();
  }
}

ms_status ms_session_reset(ms_session* session, ms_bytes* error) {
  return guarded(error, [&] {
    require(session != nullptr, "a null session");
    session->session.reset();
  });
}

ms_status ms_session_get_state(const ms_session* session, ms_session_state* state) {
  if (session == nullptr || state == nullptr) {
    return MS_INVALID_ARGUMENT;
  }
  const auto held = session->session.state();
  *state = {
      .completed_steps = held.completed_steps,
      .revision = held.revision,
      .cell_count = held.cell_count,
      .time = held.time,
      .time_step = held.time_step,
      .stop_reached = held.stop_reached,
  };
  return MS_OK;
}

ms_status ms_session_frame(const ms_session* session, const ms_frame_options* options,
                           ms_bytes* header_json, ms_bytes* levels, ms_bytes* error) {
  return read_frame(false, session, options, header_json, levels, error);
}

ms_status ms_session_frame_with_growth(const ms_session* session, const ms_frame_options* options,
                                       ms_bytes* header_json, ms_bytes* levels, ms_bytes* error) {
  return read_frame(true, session, options, header_json, levels, error);
}

ms_status ms_session_save(const ms_session* session, const char* path, bool overwrite,
                          ms_bytes* error) {
  return guarded(error, [&] {
    require(session != nullptr && path != nullptr, "a null argument");
    session->session.save(path_of(path), overwrite);
  });
}

ms_status ms_session_run_document(const ms_session* session, ms_bytes* json, ms_bytes* error) {
  clear(json);
  return guarded(error, [&] {
    require(session != nullptr && json != nullptr, "a null argument");
    give(json, ms::pretty_json(ms::run_definition_to_json(session->session.run_definition())));
  });
}

}  // extern "C"
