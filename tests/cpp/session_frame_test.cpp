// In a session's frame the header's scene is the model's captured frame, and the bytes
// that follow are the model's own signal levels. The frame of one fixed model is also the fixture the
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
  ms_bytes header{};
  ms_bytes levels{};
  ms_bytes error{};
  const auto status = ms_session_frame(session, velocity, &header, &levels, &error);
  assert(status == MS_OK);
  return {.header = taken(header), .levels = taken(levels)};
}

[[nodiscard]] std::string_view bytes_of(const std::vector<float>& values) {
  return {reinterpret_cast<const char*>(values.data()), values.size() * sizeof(float)};
}

// Checks a frame against the model it shows, and returns its header.
ms::JsonValue check_frame(const Frame& frame, const ms::Model& model) {
  const auto header = ms::parse_json(frame.header);
  assert(header.find("completed_steps")->as_integer_token() ==
         std::to_string(model.completed_steps()));

  // The scene is what a scene document holds, apart from the grid's levels.
  const auto captured = ms::capture_scene(model);
  const auto whole = ms::parse_json(ms::encode_scene(captured));
  const auto& scene = *header.find("scene");
  for (const auto& [name, value] : whole.find("frame")->as_object()) {
    if (name != "signal_grid") {
      assert(ms::canonical_json(*scene.find(name)) == ms::canonical_json(value));
    }
  }

  const auto& grid = *scene.find("signal_grid");
  if (!captured.signal_grid.has_value()) {
    assert(grid.is_null() && frame.levels.empty());
    return header;
  }
  for (const auto& [name, value] : whole.find("frame")->find("signal_grid")->as_object()) {
    const auto* held = grid.find(name);
    assert(name == "levels" ? held == nullptr
                            : ms::canonical_json(*held) == ms::canonical_json(value));
  }
  const auto expected = bytes_of(captured.signal_grid->levels);
  assert(std::string_view(frame.levels).substr(0, expected.size()) == expected);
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
    assert(!header.find("velocity")->as_boolean());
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
    assert(!plain_header.find("velocity")->as_boolean());

    const auto frame = frame_of(session, true);
    const auto header = check_frame(frame, model);
    assert(header.find("velocity")->as_boolean());
    const auto& shape = ms::capture_scene(model).signal_grid->shape;
    const auto faces = std::size_t{shape[0] + 1} * shape[1] * shape[2] +
                       std::size_t{shape[0]} * (shape[1] + 1) * shape[2] +
                       std::size_t{shape[0]} * shape[1] * (shape[2] + 1);
    assert(frame.levels.size() == plain.levels.size() + faces * sizeof(float));
    assert(frame.levels.starts_with(plain.levels));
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
