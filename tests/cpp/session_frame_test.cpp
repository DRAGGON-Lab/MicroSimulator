// In a session's frame the header's scene is a scene document, and the bytes
// that follow are the model's own signal levels, of the length and digest the
// header announces. The frame of one fixed model is also the fixture the
// desktop app's tests read; given `--write` this program writes that fixture,
// and otherwise checks that it is current.

#include <cassert>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include "microsimulator/microsimulator.hpp"
#include "microsimulator/session.h"
#include "microsimulator/sha256.hpp"

namespace {

namespace ms = microsimulator;
namespace fs = std::filesystem;

struct Frame {
  std::string header;
  std::string levels;
};

[[nodiscard]] std::string read_text(const fs::path& path) {
  // Existing Windows checkouts may still have CRLF line endings.
  std::ifstream file(path);
  assert(file.good());
  std::ostringstream text;
  text << file.rdbuf();
  return text.str();
}

[[nodiscard]] std::string taken(ms_bytes& bytes) {
  std::string held(reinterpret_cast<const char*>(bytes.data), bytes.size);
  ms_bytes_free(&bytes);
  return held;
}

[[nodiscard]] ms_session* session_of(const fs::path& document, float time_step) {
  const auto text = read_text(document);
  const ms_session_options options{
      .backend = MS_BACKEND_CPU, .device_index = 0, .time_step = time_step};
  ms_session* session = nullptr;
  ms_bytes error{};
  const auto status = ms_session_create(text.data(), text.size(), &options, &session, &error);
  if (status != MS_OK) {
    std::fprintf(stderr, "%s: %s\n", document.string().c_str(), taken(error).c_str());
    assert(false);
  }
  return session;
}

[[nodiscard]] Frame frame_of(ms_session* session, bool velocity) {
  const ms_frame_options options{.playing = false, .checkpoint_enabled = false, .velocity = velocity};
  ms_bytes header{};
  ms_bytes levels{};
  ms_bytes error{};
  const auto status = ms_session_frame(session, &options, &header, &levels, &error);
  assert(status == MS_OK);
  return {.header = taken(header), .levels = taken(levels)};
}

[[nodiscard]] std::string_view bytes_of(const std::vector<float>& values) {
  return {reinterpret_cast<const char*>(values.data()), values.size() * sizeof(float)};
}

// Checks a frame against the model it shows, and returns its header.
ms::JsonValue check_frame(const Frame& frame, const ms::Model& model) {
  const auto header = ms::parse_json(frame.header);
  assert(header.find("type")->as_string() == "frame");
  assert(header.find("completed_steps")->as_integer_token() ==
         std::to_string(model.completed_steps()));

  // The scene is a scene document: its digest holds and its frame validates.
  const auto scene = ms::parse_scene(ms::pretty_json(*header.find("scene")));
  const auto captured = ms::capture_scene(model.simulation());
  assert(!scene.signal_grid.has_value());
  assert(scene.cells == captured.cells);
  assert(scene.constraints == captured.constraints);
  assert(scene.time == captured.time);

  const auto& grid = *header.find("signal_grid");
  if (!captured.signal_grid.has_value()) {
    assert(grid.is_null() && frame.levels.empty());
    return header;
  }
  const auto expected = bytes_of(captured.signal_grid->levels);
  const auto& levels = *grid.find("levels");
  assert(levels.find("encoding")->as_string() == "float32-le");
  assert(levels.find("byte_length")->as_integer_token() == std::to_string(expected.size()));
  assert(levels.find("sha256")->as_string() == ms::sha256_hex(expected));
  assert(std::string_view(frame.levels).substr(0, expected.size()) == expected);
  assert(grid.find("signal_count")->as_integer_token() ==
         std::to_string(captured.signal_grid->signal_count));
  assert(grid.find("labels")->as_array().size() == captured.signal_grid->signal_count);
  return header;
}

// The model a session of a document steps, built apart from it.
[[nodiscard]] ms::Model model_of(const fs::path& document, float time_step, int steps) {
  auto run = ms::resolve_document(ms::read_document(document));
  run.time_step = time_step;
  ms::Model model(run, ms::Backend::cpu());
  for (int step = 0; step < steps; ++step) {
    model.step(time_step);
  }
  return model;
}

void test_frames(const fs::path& examples) {
  // Two signals on a lattice, with no flow.
  {
    const auto document = examples / "example-named-channels.model.json";
    auto* session = session_of(document, 0.1F);
    ms_bytes error{};
    assert(ms_session_step(session, 3, &error) == MS_OK);
    const auto frame = frame_of(session, true);
    const auto header = check_frame(frame, model_of(document, 0.1F, 3));
    assert(header.find("signal_grid")->find("velocity_faces") == nullptr);
    assert(frame.levels.size() == 2 * 4 * 4 * 1 * sizeof(float));
    ms_session_destroy(session);
  }
  // A trap with a solved flow: the velocity faces follow the levels.
  {
    const auto document = examples / "example-microfluidic-trap.model.json";
    auto* session = session_of(document, 0.02F);
    ms_bytes error{};
    assert(ms_session_step(session, 2, &error) == MS_OK);
    const auto model = model_of(document, 0.02F, 2);
    const auto plain = frame_of(session, false);
    const auto plain_header = check_frame(plain, model);
    assert(plain_header.find("signal_grid")->find("velocity_faces") == nullptr);

    const auto frame = frame_of(session, true);
    const auto header = check_frame(frame, model);
    const auto* faces = header.find("signal_grid")->find("velocity_faces");
    assert(faces != nullptr);
    const auto announced = std::stoull(faces->find("byte_length")->as_integer_token());
    assert(announced > 0 && frame.levels.size() == plain.levels.size() + announced);
    assert(faces->find("sha256")->as_string() ==
           ms::sha256_hex(std::string_view(frame.levels).substr(plain.levels.size())));
    ms_session_destroy(session);
  }
  // A colony with no signals: nothing follows the header.
  {
    const auto document = examples / "colony.model.json";
    auto* session = session_of(document, 0.0F);
    const auto frame = frame_of(session, true);
    static_cast<void>(check_frame(frame, model_of(document, 0.05F, 0)));
    ms_session_destroy(session);
  }
}

// The fixture the desktop app's tests read: the header of a frame on one line, and
// its levels in hexadecimal on the next.
[[nodiscard]] std::string fixture_text(const fs::path& examples) {
  auto* session = session_of(examples / "example-named-channels.model.json", 0.1F);
  const auto frame = frame_of(session, false);
  ms_session_destroy(session);
  std::string text = frame.header + "\n";
  constexpr std::string_view digits = "0123456789abcdef";
  for (const char held : frame.levels) {
    const auto byte = static_cast<unsigned char>(held);
    text += digits[byte >> 4U];
    text += digits[byte & 0x0FU];
  }
  return text + "\n";
}

}  // namespace

int main(int argument_count, char** arguments) {
  assert(argument_count == 3 || argument_count == 4);
  const fs::path examples = fs::path(arguments[1]) / "examples";
  const fs::path fixture = arguments[2];
  test_frames(examples);

  const auto text = fixture_text(examples);
  if (argument_count == 4 && std::strcmp(arguments[3], "--write") == 0) {
    std::ofstream(fixture, std::ios::binary) << text;
    return 0;
  }
  if (read_text(fixture) != text) {
    std::fprintf(stderr, "%s is stale; run this test with --write\n", fixture.string().c_str());
    return 1;
  }
  return 0;
}
