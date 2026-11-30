// A session steps a run, shows it as frames, saves it, and returns to where
// it started: step zero of the run, or the checkpoint it was loaded from.

#include <cassert>
#include <filesystem>
#include <optional>
#include <string>
#include <thread>

#include "microsimulator/microsimulator.hpp"

namespace {

namespace ms = microsimulator;
namespace fs = std::filesystem;

[[nodiscard]] fs::path scratch(const std::string& name) {
  const auto directory = fs::temp_directory_path() / "microsimulator_session_test";
  fs::create_directories(directory);
  return directory / name;
}

// A growing, dividing colony with no time step of its own.
[[nodiscard]] ms::RunDefinition colony() {
  auto cell = ms::Strain{"cell"}.grows(0.5F).divides_at(ms::uniform(3.2F, 3.8F));
  const auto model = ms::Model::builder("colony").inoculate(cell, {{.length = 2.0F}}).build();
  return model.run_definition();
}

[[nodiscard]] std::optional<ms::SessionError::Kind> failure(const auto& body) {
  try {
    body();
  } catch (const ms::SessionError& error) {
    return error.kind();
  }
  return std::nullopt;
}

void test_a_session_steps_shows_and_resets() {
  ms::Session session(colony(), {.time_step = 0.25F});
  assert(session.state().completed_steps == 0 && session.state().revision == 0);
  const auto initial = session.frame();
  assert(initial.header.starts_with(R"({"type":"frame","revision":0,"completed_steps":0,)"));
  assert(initial.levels.empty());

  assert(session.step(4) == 4);
  const auto state = session.state();
  assert(state.completed_steps == 4 && state.revision == 1);
  assert(state.time == 1.0 && state.time_step == 0.25F && !state.stop_reached);
  assert(session.frame({.playing = true, .checkpoint_enabled = true})
             .header.starts_with(R"({"type":"frame","revision":1,"completed_steps":4,)"
                                 R"("playing":true,"checkpoint_enabled":true,)"));
  // A batch of no steps changes nothing.
  assert(session.step(0) == 0 && session.state().revision == 1);

  session.reset();
  assert(session.state().completed_steps == 0 && session.state().revision == 2);
  assert(session.frame().header.substr(initial.header.find("\"scene\"")) ==
         initial.header.substr(initial.header.find("\"scene\"")));
  // The run a session states holds the time step it steps by.
  assert(session.run_definition().time_step == 0.25F);
}

void test_an_interrupt_ends_one_batch() {
  ms::Session session(colony(), {.time_step = 0.25F});
  // With no batch in progress, an interrupt ends the next one.
  session.interrupt();
  assert(session.step(8) == 0 && session.state().revision == 0);
  assert(session.step(2) == 2);

  // From another thread, it ends the batch being taken.
  std::thread stop([&session] { session.interrupt(); });
  const auto taken = session.step(std::uint64_t{1} << 40U);
  stop.join();
  assert(taken < (std::uint64_t{1} << 40U));
  assert(session.state().completed_steps == 2 + taken);
}

void test_a_session_runs_to_the_end_of_its_run() {
  const auto directory = scratch("run");
  fs::remove_all(directory);
  auto run = colony();
  run.stop = {.steps = 8, .cell_count = std::nullopt};
  run.checkpoint_every = 4;
  run.output = (directory / "colony.json").string();

  ms::Session session(run, {.time_step = 0.25F});
  session.step(2);
  // The run's step count is of the whole run, so six steps remain.
  const auto report = session.run();
  assert(report.completed_steps == 6 && report.stop_reason == ms::StopReason::step_limit);
  assert(report.time == 2.0 && report.cell_count == session.state().cell_count);
  assert(report.output == directory / "colony.json" && report.periodic_checkpoints.size() == 1);
  assert(session.state().completed_steps == 8 && session.state().stop_reached);
  assert(session.state().revision == 2);
  assert(ms::Session::load(report.output).state().completed_steps == 8);

  // A run at its end takes no steps, and its checkpoint is not replaced
  // unless that is asked for.
  bool refused = false;
  try {
    session.run();
  } catch (const ms::FileError&) {
    refused = true;
  }
  assert(refused);
  assert(session.run(true).completed_steps == 0 && session.state().revision == 2);

  // An interrupt ends the run, which still writes where it arrived.
  session.reset();
  session.interrupt();
  const auto ended = session.run(true);
  assert(ended.completed_steps == 0 && ended.stop_reason == ms::StopReason::interrupted);
  assert(ms::Session::load(ended.output).state().completed_steps == 0);
  assert(session.run(true).completed_steps == 8);

  // The cell count ends a run before its step count does.
  run.stop.cell_count = 2;
  run.checkpoint_every = 0;
  run.output.clear();
  run.stop.steps = 1000;
  ms::Session counted(run, {.time_step = 0.25F});
  const auto reached = counted.run();
  assert(reached.stop_reason == ms::StopReason::cell_count && reached.completed_steps < 1000);
  assert(reached.cell_count >= 2 && reached.output.empty());

  // A run with no step count is not run to an end.
  assert(failure([] {
           ms::Session open(colony(), {.time_step = 0.25F});
           open.run();
         }) == ms::SessionError::Kind::missing_stop);
}

void test_a_loaded_session_resets_to_its_checkpoint() {
  const auto path = scratch("nested") / "held.json";
  fs::remove_all(path.parent_path());
  ms::Session session(colony(), {.time_step = 0.25F});
  session.step(6);
  const auto provenance = ms::JsonValue::object({{"made_by", ms::JsonValue::string("a test")}});
  // Saving makes the folders above the file and keeps the provenance.
  session.save(path, false, provenance);
  assert(ms::load_checkpoint(path).provenance == provenance);
  assert(failure([&] { session.save(path); }) == ms::SessionError::Kind::output_exists);
  session.save(path, true);

  auto loaded = ms::Session::load(path);
  assert(loaded.state().completed_steps == 6 && loaded.time_step() == 0.25F);
  const auto held = loaded.frame().header;
  assert(held.substr(held.find("\"scene\"")) ==
         session.frame().header.substr(session.frame().header.find("\"scene\"")));
  loaded.step(3);
  // The checkpoint file is not read again: the session holds what it loaded.
  fs::remove(path);
  loaded.reset();
  assert(loaded.state().completed_steps == 6 && loaded.state().revision == 2);
  assert(loaded.frame().header.substr(loaded.frame().header.find("\"scene\"")) ==
         held.substr(held.find("\"scene\"")));
}

void test_a_session_refuses_what_it_cannot_run() {
  using Kind = ms::SessionError::Kind;
  assert(failure([] { ms::Session session(colony()); }) == Kind::missing_time_step);
  assert(failure([] { ms::Session session(colony(), {.time_step = -1.0F}); }) ==
         Kind::invalid_argument);
  assert(failure([] {
           ms::Session session(colony(),
                               {.backend = ms::Backend{.kind = ms::BackendKind::cpu,
                                                       .device_index = 7},
                                .time_step = 0.25F});
         }) == Kind::backend_unavailable);
}

}  // namespace

int main() {
  test_a_session_steps_shows_and_resets();
  test_an_interrupt_ends_one_batch();
  test_a_session_runs_to_the_end_of_its_run();
  test_a_loaded_session_resets_to_its_checkpoint();
  test_a_session_refuses_what_it_cannot_run();
  return 0;
}
