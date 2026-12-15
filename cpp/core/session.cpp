#include "microsimulator/session.hpp"

#include <bit>
#include <cmath>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

#include "json_reader.hpp"
#include "microsimulator/atomic_file.hpp"
#include "microsimulator/backend.hpp"
#include "microsimulator/names.hpp"
#include "microsimulator/scene.hpp"
#include "microsimulator/sha256.hpp"
#include "microsimulator/species.hpp"

namespace microsimulator {

namespace {

using detail::floats_to_json;
using detail::name_json;

// The bytes a frame carries are the engine's own binary32 values.
static_assert(std::endian::native == std::endian::little);

[[nodiscard]] ChannelMetadata channel_metadata(const Model& model) {
  const auto labels = [](const std::vector<std::string>& names) {
    return ChannelMetadata::Labels(names.begin(), names.end());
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
      {"sha256", JsonValue::string(sha256_hex(bytes))},
  });
}

[[nodiscard]] JsonValue boundary_json(const SceneGridBoundary& boundary) {
  return JsonValue::object({
      {"kind", name_json(grid_boundary_kind_name(boundary.kind))},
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

// The run a checkpoint's model is one of.
[[nodiscard]] RunDefinition run_of_checkpoint(const CheckpointDocument& document) {
  const auto* definition =
      document.controller.is_object() ? document.controller.find("definition") : nullptr;
  if (definition == nullptr) {
    throw CheckpointError("checkpoint does not hold a model");
  }
  return resolve_document(*definition);
}

}  // namespace

Session::Session(RunDefinition run, const SessionOptions& options) : run_(std::move(run)) {
  configure(options);
  model_ = std::make_unique<Model>(run_, backend_);
}

Session Session::load(const std::filesystem::path& checkpoint, const SessionOptions& options) {
  Session session;
  session.origin_ = load_checkpoint(checkpoint);
  // The run a checkpoint holds names the backend, which decides how the
  // model is read.
  session.run_ = run_of_checkpoint(*session.origin_);
  session.configure(options);
  session.model_ = std::make_unique<Model>(Model::restore(*session.origin_, session.backend_));
  return session;
}

Session::Session(Session&&) noexcept = default;
Session& Session::operator=(Session&&) noexcept = default;
Session::~Session() = default;

void Session::configure(const SessionOptions& options) {
  backend_ = options.backend.value_or(run_.backend);
  if (!backend_available(backend_.kind, backend_.device_index)) {
    throw SessionError(SessionError::Kind::backend_unavailable,
                       "backend '" + std::string(backend_kind_name(backend_.kind)) + "' device " +
                           std::to_string(backend_.device_index) +
                           " is not available on this machine");
  }
  if (!std::isfinite(options.time_step) || options.time_step < 0.0F) {
    throw SessionError(SessionError::Kind::invalid_argument,
                       "a time step must be finite and not negative");
  }
  if (options.time_step > 0.0F) {
    run_.time_step = options.time_step;
  }
  const auto step = run_.time_step.has_value() ? run_.time_step : run_.model->time_step;
  if (!step.has_value()) {
    throw SessionError(SessionError::Kind::missing_time_step,
                       "neither the run nor its model states a time step; give one");
  }
  time_step_ = *step;
}

std::uint64_t Session::step(std::uint64_t steps) {
  std::uint64_t taken = 0;
  try {
    for (; taken < steps && !interrupted_->load(std::memory_order_relaxed); ++taken) {
      model_->step(time_step_);
    }
  } catch (...) {
    interrupted_->store(false, std::memory_order_relaxed);
    revision_ += taken > 0 ? 1 : 0;
    throw;
  }
  interrupted_->store(false, std::memory_order_relaxed);
  revision_ += taken > 0 ? 1 : 0;
  return taken;
}

RunReport Session::run(bool overwrite, const JsonValue& provenance) {
  if (!run_.stop.steps.has_value()) {
    throw SessionError(SessionError::Kind::missing_stop,
                       "the run states no stop.steps to be run to");
  }
  const auto started = model_->completed_steps();
  const RunOptions options{
      .steps = *run_.stop.steps > started ? *run_.stop.steps - started : 0,
      .dt = time_step_,
      .output = std::filesystem::path(std::u8string(run_.output.begin(), run_.output.end())),
      .checkpoint_every = run_.checkpoint_every,
      .until_cells = run_.stop.cell_count,
      .overwrite = overwrite,
      .provenance = provenance,
      .interrupt = interrupted_.get(),
  };
  const auto finish = [&] {
    interrupted_->store(false, std::memory_order_relaxed);
    revision_ += model_->completed_steps() != started ? 1 : 0;
  };
  try {
    auto report = model_->run(options);
    finish();
    return report;
  } catch (...) {
    finish();
    throw;
  }
}

void Session::interrupt() noexcept {
  interrupted_->store(true, std::memory_order_relaxed);
}

void Session::reset() {
  model_ = origin_.has_value() ? std::make_unique<Model>(Model::restore(*origin_, backend_))
                               : std::make_unique<Model>(run_, backend_);
  ++revision_;
}

SessionState Session::state() const noexcept {
  const auto& stop = run_.stop;
  return {
      .completed_steps = model_->completed_steps(),
      .revision = revision_,
      .cell_count = model_->cell_count(),
      .time = model_->time(),
      .time_step = time_step_,
      .stop_reached = (stop.steps.has_value() && model_->completed_steps() >= *stop.steps) ||
                      (stop.cell_count.has_value() && model_->cell_count() >= *stop.cell_count),
  };
}

SessionFrame Session::frame(const FrameOptions& options) const {
  std::optional<SignalGridVelocityField> velocity;
  auto frame = capture_scene(model_->simulation(), channel_metadata(*model_),
                             options.velocity ? &velocity : nullptr);

  JsonValue described;
  SessionFrame result;
  if (frame.signal_grid.has_value()) {
    const auto& grid = *frame.signal_grid;
    const auto real = [](float value) { return JsonValue::number(static_cast<double>(value)); };
    const auto level_bytes = bytes_of(grid.levels);
    result.levels.assign(level_bytes);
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
        {"labels", array_json(frame.channel_metadata.signals.value_or(ChannelMetadata::Labels{}),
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
      result.levels.append(faces);
    }
    described = JsonValue::object(std::move(members));
    // The scene of a frame holds no grid: its levels follow as bytes.
    frame.signal_grid.reset();
    frame.channel_metadata.signals.reset();
  }

  std::string growth;
  if (options.growth) {
    // The scene shows the compressed length. Biomass follows the length at rest.
    const auto compression = model_->simulation().world().compressions();
    double biomass = 0.0;
    for (const auto& cell : frame.cells) {
      biomass += effective_cell_volume(cell.length + compression[cell.slot], cell.radius);
    }
    growth = R"(,"biomass":)" + canonical_json(JsonValue::number(biomass));
    const auto& last = model_->last_step();
    if (!last.axial_loads.empty()) {
      growth += R"(,"growth":)" + canonical_json(JsonValue::object({
                                      {"axial_loads", floats_to_json(last.axial_loads)},
                                      {"loaded_rates", floats_to_json(last.loaded_growth_rates)},
                                  }));
    }
  }
  result.header = R"({"type":"frame","revision":)" + std::to_string(revision_) +
                  R"(,"completed_steps":)" + std::to_string(model_->completed_steps()) +
                  R"(,"playing":)" + (options.playing ? "true" : "false") +
                  R"(,"checkpoint_enabled":)" + (options.checkpoint_enabled ? "true" : "false") +
                  growth + R"(,"scene":)" + canonical_json(scene_document(frame)) +
                  R"(,"signal_grid":)" + canonical_json(described) + "}";
  return result;
}

void Session::save(const std::filesystem::path& path, bool overwrite,
                   const JsonValue& provenance) const {
  if (!overwrite && std::filesystem::exists(path)) {
    throw SessionError(SessionError::Kind::output_exists,
                       "checkpoint output already exists: " + path_text(path));
  }
  if (path.has_parent_path()) {
    std::error_code failure;
    std::filesystem::create_directories(path.parent_path(), failure);
    if (failure) {
      throw FileError("could not create " + path_text(path.parent_path()) + ": " +
                      failure.message());
    }
  }
  model_->save(path, provenance);
}

RunDefinition Session::run_definition() const {
  auto run = model_->run_definition();
  run.time_step = time_step_;
  return run;
}

}  // namespace microsimulator
