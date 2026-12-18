#include "microsimulator/replay.hpp"

#include <cstdio>
#include <exception>
#include <format>
#include <fstream>
#include <optional>
#include <random>
#include <string>
#include <system_error>
#include <utility>

#include "core/model_access.hpp"
#include "core/simulation_io.hpp"
#include "microsimulator/atomic_file.hpp"
#include "microsimulator/json.hpp"
#include "microsimulator/names.hpp"
#include "microsimulator/scene.hpp"
#include "microsimulator/sha256.hpp"

namespace microsimulator {

namespace {

namespace fs = std::filesystem;

[[nodiscard]] bool present(const fs::path& path) {
  std::error_code ignored;
  return fs::exists(fs::symlink_status(path, ignored));
}

// A folder beside the destination that is removed unless it is moved into
// place.
class Stage {
 public:
  explicit Stage(const fs::path& destination) {
    std::random_device entropy;
    const auto suffix = std::format("{:08x}{:08x}", entropy(), entropy());
    path_ = destination.parent_path() / ("." + destination.filename().string() + "." + suffix);
    fs::create_directory(path_);
  }
  Stage(const Stage&) = delete;
  Stage& operator=(const Stage&) = delete;
  ~Stage() {
    if (!path_.empty()) {
      std::error_code ignored;
      fs::remove_all(path_, ignored);
    }
  }

  [[nodiscard]] const fs::path& path() const noexcept {
    return path_;
  }

  void publish(const fs::path& destination) {
    fs::rename(path_, destination);
    path_.clear();
  }

 private:
  fs::path path_;
};

void write_bytes(const fs::path& path, std::string_view bytes) {
  std::ofstream file(path, std::ios::binary | std::ios::trunc);
  file.write(bytes.data(), static_cast<std::streamsize>(bytes.size()));
  file.flush();
  if (!file) {
    throw FileError("could not write " + path_text(path));
  }
}

[[nodiscard]] JsonValue backend_json(BackendKind kind, const std::string& name,
                                     const std::string& device, std::uint32_t device_index,
                                     bool native) {
  return JsonValue::object({
      {"kind", JsonValue::string(std::string(backend_kind_name(kind)))},
      {"name", JsonValue::string(name)},
      {"device", JsonValue::string(device)},
      {"device_index", JsonValue::integer(std::uint64_t{device_index})},
      {"native", JsonValue::boolean(native)},
  });
}

// One frame of the recording: its scene written to the stage, and its entry
// in the manifest.
[[nodiscard]] JsonValue export_frame(const fs::path& checkpoint, std::size_t ordinal,
                                     const fs::path& stage, const ReplayLimits& limits,
                                     std::optional<double>& previous_time,
                                     JsonValue& export_backend) {
  // The scene is captured from exactly the bytes whose digest is recorded,
  // even if a running producer replaces the checkpoint meanwhile.
  const auto encoded_checkpoint = read_file_prefix(checkpoint, limits.max_checkpoint_bytes + 1);
  if (encoded_checkpoint.size() > limits.max_checkpoint_bytes) {
    throw ReplayExportError("checkpoint exceeds its byte limit");
  }
  const auto document = parse_checkpoint(encoded_checkpoint);
  const Simulation simulation(document.simulation, Backend{});
  auto frame = capture_scene(simulation, detail::channel_metadata(document));
  if (previous_time.has_value() && frame.time < *previous_time) {
    throw ReplayExportError(
        std::format("time {} precedes previous frame time {}", frame.time, *previous_time));
  }
  previous_time = frame.time;
  if (export_backend.is_null()) {
    export_backend = backend_json(frame.backend.kind, frame.backend.name, frame.backend.device,
                                  frame.backend.device_index, frame.backend.native);
  }
  // The scene describes the run that wrote its checkpoint, not the CPU used
  // to read portable state during the export.
  const auto& source = document.source_backend;
  frame.backend = {.kind = source.kind,
                   .name = source.name,
                   .device = source.device,
                   .device_index = source.device_index,
                   .native = source.native};
  const auto encoded_scene = encode_scene(frame);
  if (encoded_scene.size() > max_scene_bytes) {
    throw ReplayExportError("scene exceeds its byte limit");
  }
  const auto relative = std::format("frames/{:08}.scene.json", ordinal);
  write_bytes(stage / relative, encoded_scene);
  return JsonValue::object({
      {"ordinal", JsonValue::integer(std::uint64_t{ordinal})},
      {"time", JsonValue::number(frame.time)},
      {"file", JsonValue::string(relative)},
      {"bytes", JsonValue::integer(std::uint64_t{encoded_scene.size()})},
      {"sha256", JsonValue::string(sha256_hex(encoded_scene))},
      {"checkpoint_sha256", JsonValue::string(sha256_hex(encoded_checkpoint))},
      {"source_backend",
       backend_json(source.kind, source.name, source.device, source.device_index, source.native)},
  });
}

}  // namespace

ReplayExportSummary export_replay(std::span<const fs::path> checkpoints, const fs::path& output,
                                  const ReplayLimits& limits) {
  if (checkpoints.empty() || checkpoints.size() > limits.max_frames) {
    throw ReplayExportError("expected 1 to " + std::to_string(limits.max_frames) +
                            " ordered checkpoints");
  }
  const auto destination = fs::absolute(output).lexically_normal();
  const auto exists = [&destination] {
    if (present(destination)) {
      throw ReplayExportError("output already exists: " + path_text(destination));
    }
  };
  exists();
  {
    std::error_code failure;
    fs::create_directories(destination.parent_path(), failure);
    if (failure) {
      throw ReplayExportError("could not prepare replay destination " + path_text(destination) +
                              ": " + failure.message());
    }
  }

  try {
    Stage stage(destination);
    fs::create_directory(stage.path() / "frames");
    JsonValue::Array entries;
    std::optional<double> previous_time;
    JsonValue export_backend;
    for (std::size_t ordinal = 0; ordinal < checkpoints.size(); ++ordinal) {
      try {
        entries.push_back(export_frame(checkpoints[ordinal], ordinal, stage.path(), limits,
                                       previous_time, export_backend));
      } catch (const std::exception& error) {
        throw ReplayExportError("frame " + std::to_string(ordinal) + " (" +
                                path_text(checkpoints[ordinal]) + "): " + error.what());
      }
    }
    const auto recording = JsonValue::object({
        {"export_backend", std::move(export_backend)},
        {"frames", JsonValue::array(std::move(entries))},
    });
    const auto manifest = pretty_json(JsonValue::object({
        {"format", JsonValue::string(std::string(replay_format))},
        {"version", JsonValue::integer(std::uint64_t{replay_format_version})},
        {"integrity", JsonValue::object({
                          {"algorithm", JsonValue::string("sha256")},
                          {"recording", JsonValue::string(sha256_hex(canonical_json(recording)))},
                      })},
        {"recording", recording},
    }));
    if (manifest.size() > limits.max_manifest_bytes) {
      throw ReplayExportError("replay manifest exceeds the " +
                              std::to_string(limits.max_manifest_bytes) + "-byte limit");
    }
    write_bytes(stage.path() / "manifest.json", manifest);
    exists();
    stage.publish(destination);
  } catch (const ReplayExportError&) {
    throw;
  } catch (const std::exception& error) {
    throw ReplayExportError("could not export replay to " + path_text(destination) + ": " +
                            error.what());
  }
  return {.output = destination, .frame_count = checkpoints.size()};
}

}  // namespace microsimulator
