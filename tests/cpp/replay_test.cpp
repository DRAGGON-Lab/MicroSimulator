// An ordered sequence of checkpoints is exported as a replay bundle: one
// scene per checkpoint and a manifest that records each by digest.

#include <cassert>
#include <filesystem>
#include <string>
#include <string_view>
#include <vector>

#include "microsimulator/atomic_file.hpp"
#include "microsimulator/microsimulator.hpp"
#include "microsimulator/sha256.hpp"

namespace {

namespace ms = microsimulator;
namespace fs = std::filesystem;

template <typename Body>
void assert_refused(Body&& body, std::string_view fragment) {
  bool refused = false;
  try {
    body();
  } catch (const ms::ReplayExportError& error) {
    refused = std::string_view(error.what()).find(fragment) != std::string_view::npos;
  }
  assert(refused);
}

[[nodiscard]] std::size_t entries_in(const fs::path& directory) {
  std::size_t count = 0;
  for ([[maybe_unused]] const auto& entry : fs::directory_iterator(directory)) {
    ++count;
  }
  return count;
}

}  // namespace

int main() {
  const auto directory = fs::temp_directory_path() / "microsimulator-replay-test";
  fs::remove_all(directory);
  fs::create_directories(directory);

  // Three checkpoints of a growing cell, the last two at the same time.
  auto model = ms::Model::builder("replay")
                   .inoculate(ms::Strain{"cell"}.grows(0.5F), {{.length = 2.0F}})
                   .build();
  std::vector<fs::path> checkpoints;
  for (const auto* name : {"a.json", "b.json", "c.json"}) {
    checkpoints.push_back(directory / name);
    model.save(checkpoints.back());
    if (checkpoints.size() == 1) {
      model.step(0.25F);
    }
  }

  const auto summary = ms::export_replay(checkpoints, directory / "nested" / "bundle");
  assert(summary.frame_count == 3 && summary.output == directory / "nested" / "bundle");
  assert(entries_in(directory / "nested") == 1);
  const auto manifest =
      ms::parse_json(ms::read_file_prefix(summary.output / "manifest.json", 1U << 20U));
  assert(manifest.find("format")->as_string() == ms::replay_format);
  assert(manifest.find("version")->as_integer_token() == "1");
  const auto& recording = *manifest.find("recording");
  assert(manifest.find("integrity")->find("recording")->as_string() ==
         ms::sha256_hex(ms::canonical_json(recording)));
  assert(recording.find("export_backend")->find("kind")->as_string() == "cpu");
  const auto& frames = recording.find("frames")->as_array();
  assert(frames.size() == 3);
  for (std::size_t ordinal = 0; ordinal < frames.size(); ++ordinal) {
    const auto& entry = frames[ordinal];
    assert(entry.find("ordinal")->as_integer_token() == std::to_string(ordinal));
    assert(entry.find("file")->as_string() ==
           "frames/0000000" + std::to_string(ordinal) + ".scene.json");
    const auto scene = ms::read_file_prefix(summary.output / entry.find("file")->as_string(),
                                            ms::max_scene_bytes);
    assert(entry.find("sha256")->as_string() == ms::sha256_hex(scene));
    assert(entry.find("bytes")->as_integer_token() == std::to_string(scene.size()));
    assert(entry.find("checkpoint_sha256")->as_string() ==
           ms::sha256_hex(ms::read_file_prefix(checkpoints[ordinal], ms::max_checkpoint_bytes)));
    assert(entry.find("time")->as_number() == ms::parse_json(scene).find("frame")->find("time")->as_number());
  }
  assert(frames[0].find("time")->as_number() == 0.0);
  assert(frames[1].find("time")->as_number() == frames[2].find("time")->as_number());

  // A refused export leaves nothing where the bundle would be, or beside it.
  const auto refused = directory / "refused";
  fs::create_directories(refused);
  const std::vector<fs::path> backwards{checkpoints[1], checkpoints[0]};
  assert_refused([&] { (void)ms::export_replay(backwards, refused / "bundle"); },
                 "frame 1 (");
  assert_refused([&] { (void)ms::export_replay(backwards, refused / "bundle"); },
                 "precedes previous frame time");
  const std::vector<fs::path> absent{directory / "absent.json"};
  assert_refused([&] { (void)ms::export_replay(absent, refused / "bundle"); }, "frame 0 (");
  assert_refused([&] { (void)ms::export_replay({}, refused / "bundle"); },
                 "expected 1 to 100000 ordered checkpoints");
  assert_refused(
      [&] { (void)ms::export_replay(checkpoints, refused / "bundle", {.max_frames = 2}); },
      "expected 1 to 2 ordered checkpoints");
  assert_refused(
      [&] { (void)ms::export_replay(checkpoints, refused / "bundle", {.max_manifest_bytes = 10}); },
      "replay manifest exceeds the 10-byte limit");
  assert_refused(
      [&] {
        (void)ms::export_replay(checkpoints, refused / "bundle", {.max_checkpoint_bytes = 10});
      },
      "checkpoint exceeds its byte limit");
  assert(entries_in(refused) == 0);
  assert_refused([&] { (void)ms::export_replay(checkpoints, summary.output); },
                 "output already exists");
  assert_refused([&] { (void)ms::export_replay(checkpoints, checkpoints[0] / "bundle"); },
                 "could not prepare replay destination");
  return 0;
}
