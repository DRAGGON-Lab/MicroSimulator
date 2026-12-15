#pragma once

#include <atomic>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>

#include "microsimulator/checkpoint_file.hpp"
#include "microsimulator/json.hpp"
#include "microsimulator/model.hpp"
#include "microsimulator/types.hpp"

namespace microsimulator {

// Raised when a session cannot be made or used as asked.
class SessionError : public std::runtime_error {
 public:
  enum class Kind : std::uint8_t {
    // A value outside its range.
    invalid_argument,
    // Neither the options, the run, nor its model states a time step.
    missing_time_step,
    // The run states no step count to be run to.
    missing_stop,
    // The backend or device asked for is not on this machine.
    backend_unavailable,
    // A file `save` was not told to replace.
    output_exists,
  };

  SessionError(Kind kind, const std::string& message) : std::runtime_error(message), kind_(kind) {
  }

  [[nodiscard]] Kind kind() const noexcept {
    return kind_;
  }

 private:
  Kind kind_;
};

// How a session is made. The default takes everything from the run.
struct SessionOptions {
  // The backend the session runs on, in place of the run's. A session never
  // runs on another backend than the one asked for.
  std::optional<Backend> backend;
  // The time step of every step, when positive. Zero takes the run's, and
  // the model's when the run states none.
  float time_step{0.0F};
};

struct SessionState {
  std::uint64_t completed_steps{0};
  // Changes whenever the model does: once for a batch of steps, and once for
  // a reset.
  std::uint64_t revision{0};
  std::uint64_t cell_count{0};
  // The model time reached.
  double time{0.0};
  float time_step{0.0F};
  // Whether the run's stop rule holds. Stepping does not enforce it.
  bool stop_reached{false};
};

// What a frame says beside the model's state. The default is a paused frame
// with no checkpoint command and no velocity field.
struct FrameOptions {
  bool playing{false};
  bool checkpoint_enabled{false};
  // Also give the staggered velocity field, when the model has one.
  bool velocity{false};
  // Include total biomass and, when available, the last substep's per-cell growth and load.
  bool growth{false};
};

// The model's state as a frame: a header and the bytes it announces.
struct SessionFrame {
  // The frame header as canonical JSON: `type`, `revision`,
  // `completed_steps`, `playing`, `checkpoint_enabled`, a `scene` document
  // without its signal grid, and `signal_grid`, which describes the grid or
  // is null when the model has none. Optional `biomass` holds the total volume
  // at rest, and `growth` holds two arrays by slot after a mechanical step.
  std::string header;
  // What the header's `signal_grid` announces: the grid's levels as
  // little-endian binary32, followed by the x, y, and z velocity faces when
  // they were asked for and exist. Empty when the model has no grid.
  std::string levels;
};

// One model being run: made from a run or a checkpoint, advanced by steps,
// read as frames a viewer shows, and saved as a checkpoint.
//
// A session is used from one thread at a time, except `interrupt`, which any
// thread may call.
class Session {
 public:
  // A session of a run, at step zero. The run holds its model inline, as
  // `resolve_document` returns it.
  explicit Session(RunDefinition run, const SessionOptions& options = {});
  // A session that continues the model a checkpoint file holds.
  [[nodiscard]] static Session load(const std::filesystem::path& checkpoint,
                                    const SessionOptions& options = {});

  Session(Session&&) noexcept;
  Session& operator=(Session&&) noexcept;
  ~Session();

  // Advances the model by up to `steps` steps of the session's time step and
  // returns how many it took: fewer when `interrupt` ends the batch. When a
  // step throws, the steps before it stay taken.
  std::uint64_t step(std::uint64_t steps = 1);
  // Runs the model to the end of the session's run: until its stop rule
  // holds, or `interrupt` ends it. Writes the checkpoints the run states,
  // the last one for an interrupted run too, at the run's output path as
  // written, and none when the run states no output. `provenance` is kept in
  // each as `save` keeps it. The report counts the steps this call took.
  // Throws SessionError when the run states no `stop.steps`, and FileError
  // for a checkpoint that exists unless `overwrite` is true.
  RunReport run(bool overwrite = false, const JsonValue& provenance = JsonValue::object({}));
  // Ends the batch of steps or the run in progress, or the next one when
  // none is, after the step it is taking.
  void interrupt() noexcept;
  // Returns the model to where the session started: step zero of its run, or
  // the checkpoint it was loaded from.
  void reset();

  [[nodiscard]] SessionState state() const noexcept;
  [[nodiscard]] SessionFrame frame(const FrameOptions& options = {}) const;
  // Writes the model to a checkpoint file, from which `load` continues it,
  // creating the folders above it. Throws SessionError for an existing file
  // unless `overwrite` is true. `provenance` is an object describing how the
  // run was made, and is kept as given.
  void save(const std::filesystem::path& path, bool overwrite = false,
            const JsonValue& provenance = JsonValue::object({})) const;
  // The session's run, with its model inline, the backend the session uses,
  // and its time step.
  [[nodiscard]] RunDefinition run_definition() const;

  [[nodiscard]] float time_step() const noexcept {
    return time_step_;
  }
  [[nodiscard]] Model& model() noexcept {
    return *model_;
  }
  [[nodiscard]] const Model& model() const noexcept {
    return *model_;
  }

 private:
  Session() = default;
  void configure(const SessionOptions& options);

  RunDefinition run_;
  Backend backend_{};
  float time_step_{0.0F};
  // The checkpoint a loaded session returns to on reset.
  std::optional<CheckpointDocument> origin_;
  std::unique_ptr<Model> model_;
  std::uint64_t revision_{0};
  std::unique_ptr<std::atomic<bool>> interrupted_{std::make_unique<std::atomic<bool>>(false)};
};

}  // namespace microsimulator
