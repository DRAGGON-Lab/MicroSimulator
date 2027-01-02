#include "microsimulator/session.hpp"

#include <bit>
#include <cmath>
#include <cstdlib>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

#include "core/model_access.hpp"
#include "core/simulation_io.hpp"
#include "json_reader.hpp"
#include "microsimulator/atomic_file.hpp"
#include "microsimulator/backend.hpp"
#include "microsimulator/names.hpp"
#include "microsimulator/rate_plan.hpp"
#include "microsimulator/scene.hpp"

namespace microsimulator {

namespace {

using detail::floats_to_json;

// The bytes a frame carries are the engine's own binary32 values.
static_assert(std::endian::native == std::endian::little);

[[nodiscard]] std::string_view bytes_of(const std::vector<float>& values) noexcept {
  return {reinterpret_cast<const char*>(values.data()), values.size() * sizeof(float)};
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
  session.run_ = detail::checkpoint_run(*session.origin_);
  session.configure(options);
  session.model_ = std::make_unique<Model>(Model::restore(*session.origin_, session.backend_));
  return session;
}

Session::Session(Session&&) noexcept = default;
Session& Session::operator=(Session&&) noexcept = default;
Session::~Session() = default;

void Session::configure(const SessionOptions& options) {
  backend_ = options.backend.value_or(run_.backend);
  // Local opt-in for session hosts such as the desktop app. Neither a Run
  // nor a checkpoint can grant it, and validate_document stays strict.
  if (backend_.kind == BackendKind::cpu) {
    // NOLINTNEXTLINE(concurrency-mt-unsafe): launch setting, read only.
    const auto* opt_in = std::getenv("MICROSIMULATOR_EXPERIMENTAL_CELL_ADHESION");
    if (opt_in && std::string_view(opt_in) == "1") backend_.experimental_cell_adhesion = true;
    // NOLINTNEXTLINE(concurrency-mt-unsafe): launch setting, read only.
    const auto* eps = std::getenv("MICROSIMULATOR_EXPERIMENTAL_EPS");
    if (eps && std::string_view(eps) == "1") backend_.experimental_eps = true;
  }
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
  const auto step = run_.time_step.has_value() ? run_.time_step : run_.model.time_step;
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

SessionFrame Session::frame(bool with_velocity) const {
  const auto& simulation = detail::ModelAccess::simulation(*model_);
  std::optional<SignalGridVelocityField> velocity;
  const auto scene =
      capture_scene(simulation, detail::channel_metadata(*model_),
                    with_velocity ? &velocity : nullptr, &detail::ModelAccess::matrix(*model_));

  // The scene shows the compressed length. Biomass follows the length at rest.
  const auto compression = simulation.world().compressions();
  double biomass = 0.0;
  for (const auto& cell : scene.cells) {
    biomass += effective_cell_volume(cell.length + compression[cell.slot], cell.radius);
  }
  const auto& last = model_->last_step();
  SessionFrame result{
      .header = canonical_json(JsonValue::object({
          {"revision", JsonValue::integer(revision_)},
          {"completed_steps", JsonValue::integer(model_->completed_steps())},
          {"biomass", JsonValue::number(biomass)},
          {"growth", last.axial_loads.empty()
                         ? JsonValue()
                         : JsonValue::object({
                               {"axial_loads", floats_to_json(last.axial_loads)},
                               {"loaded_rates", floats_to_json(last.loaded_growth_rates)},
                           })},
          {"scene", scene_without_levels(scene)},
          {"velocity", JsonValue::boolean(velocity.has_value())},
      })),
      .levels = {},
  };
  if (scene.signal_grid.has_value()) {
    result.levels.append(bytes_of(scene.signal_grid->levels));
  }
  if (velocity.has_value()) {
    for (const auto* faces : {&velocity->x_faces, &velocity->y_faces, &velocity->z_faces}) {
      result.levels.append(bytes_of(*faces));
    }
  }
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
