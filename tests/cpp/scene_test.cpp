#include "microsimulator/scene.hpp"

#include <cassert>
#include <cstdint>
#include <filesystem>
#include <limits>
#include <string>
#include <string_view>
#include <vector>

#include "core/simulation_io.hpp"
#include "microsimulator/atomic_file.hpp"
#include "microsimulator/json.hpp"
#include "microsimulator/sha256.hpp"

namespace {

using microsimulator::ChannelMetadata;
using microsimulator::ChannelMetadataError;
using microsimulator::JsonValue;
using microsimulator::SceneError;
using microsimulator::SceneFrame;

template <typename Exception, typename Function>
void assert_throws(Function&& function, std::string_view fragment) {
  bool rejected = false;
  try {
    function();
  } catch (const Exception& error) {
    rejected = std::string_view(error.what()).find(fragment) != std::string_view::npos;
  }
  assert(rejected);
}

void assert_invalid(const SceneFrame& frame, std::string_view fragment) {
  assert_throws<SceneError>([&] { frame.validate(); }, fragment);
  assert_throws<SceneError>([&] { static_cast<void>(microsimulator::encode_scene(frame)); },
                            fragment);
}

[[nodiscard]] microsimulator::Simulation make_simulation() {
  microsimulator::Simulation simulation(
      {.backend = microsimulator::Backend::cpu(), .reserved_capacity = 8, .species_count = 2});
  microsimulator::SignalGridSpec spec;
  spec.signal_count = 2;
  spec.shape = {2, 2, 1};
  spec.spacing = {1.0F, 1.0F, 1.0F};
  spec.diffusion = {0.0F, 0.0F};
  spec.x_lower = {.kind = microsimulator::GridBoundaryKind::fixed, .values = {1.0F, 0.5F}};
  simulation.configure_signal_grid(spec, {0.0F, 0.1F, 0.2F, 0.3F, 0.4F, 0.5F, 0.6F, 0.7F});

  microsimulator::CellInit cell;
  cell.position = {0.5F, 0.5F, 0.0F};
  cell.length = 4.5F;
  cell.radius = 0.4F;
  cell.growth_rate = 0.2F;
  cell.cell_type = -3;
  cell.species = {3.0F, 1.5F};
  const auto parent = simulation.add_cell(cell);
  simulation.add_plane_constraint({.point = {0.0F, -3.0F, 0.0F}});
  simulation.add_sphere_constraint({.center = {1.0F, 2.0F, 3.0F},
                                    .radius = 8.0F,
                                    .allowed_region = microsimulator::ConstraintRegion::inside});
  simulation.add_box_constraint({.center = {9.0F, 9.0F, 9.0F}, .half_extents = {1.0F, 2.0F, 3.0F}});
  simulation.add_cylinder_constraint({.center = {-9.0F, 0.0F, 0.0F}, .radius = 1.5F});
  simulation.step(0.125F);
  static_cast<void>(simulation.divide(parent));
  return simulation;
}

// A document's digest is that of its canonical frame.
void assert_digest(const JsonValue& root) {
  const auto canonical = microsimulator::canonical_json(*root.find("frame"));
  assert(root.find("integrity")->find("frame")->as_string() ==
         microsimulator::sha256_hex(canonical));
}

void test_capture_and_encoding() {
  const auto simulation = make_simulation();
  ChannelMetadata labels;
  labels.species = ChannelMetadata::Labels{std::string("<b>α 🧪</b>"), std::nullopt};
  const auto frame = microsimulator::capture_scene(simulation, labels);
  assert(frame.species_count == 2);
  assert(frame.cells.size() == 2);
  assert(frame.cells[0].parent_id == microsimulator::CellId{1});
  assert(frame.cells[0].slot == 0 && frame.cells[1].slot == 1);
  assert(frame.constraints.planes.size() == 1 && frame.constraints.cylinders.size() == 1);
  assert(frame.signal_grid.has_value() && frame.signal_grid->levels.size() == 8);
  assert(frame.signal_grid->x_lower.kind == microsimulator::GridBoundaryKind::fixed);
  assert(frame.channel_metadata == labels.resolved(2, 2));
  assert(frame.backend.kind == microsimulator::BackendKind::cpu && !frame.backend.name.empty());

  const auto text = microsimulator::encode_scene(frame);
  assert(text == microsimulator::encode_scene(frame));
  assert(text.find("\"id\": \"2\"") != std::string::npos);
  const auto root = microsimulator::parse_json(text);
  assert(root.find("format")->as_string() == microsimulator::scene_format);
  assert_digest(root);

  // Identifiers span the full unsigned 64-bit range.
  auto wide = frame;
  wide.cells[1].id = std::numeric_limits<std::uint64_t>::max();
  wide.cells[1].parent_id = std::numeric_limits<std::uint64_t>::max() - 1;
  const auto wide_text = microsimulator::encode_scene(wide);
  assert(wide_text.find("\"18446744073709551615\"") != std::string::npos);

  assert_throws<ChannelMetadataError>(
      [&] {
        ChannelMetadata wrong;
        wrong.species = ChannelMetadata::Labels{std::nullopt};
        static_cast<void>(microsimulator::capture_scene(simulation, wrong));
      },
      "channel_metadata.species: expected 2 labels, got 1");

  const auto directory = std::filesystem::temp_directory_path() / "microsimulator-scene-test";
  std::filesystem::remove_all(directory);
  std::filesystem::create_directories(directory);
  const auto path = directory / "frame.scene.json";
  microsimulator::save_scene(path, frame);
  microsimulator::save_scene(path, frame);
  std::size_t entries = 0;
  for (const auto& entry : std::filesystem::directory_iterator(directory)) {
    static_cast<void>(entry);
    ++entries;
  }
  assert(entries == 1);
  assert(microsimulator::read_file_prefix(path, microsimulator::max_scene_bytes) == text);
  std::filesystem::remove_all(directory);
}

void test_frame_validation() {
  const auto frame = microsimulator::capture_scene(make_simulation());
  frame.validate();

  auto bad = frame;
  bad.cells[0].direction = {2.0F, 0.0F, 0.0F};
  assert_invalid(bad, "$.frame.cells[0].direction: must be normalized");
  bad = frame;
  bad.cells[1].slot = 5;
  assert_invalid(bad, "$.frame.cells[1].slot: cells must be compact and ordered by slot");
  bad = frame;
  bad.cells[1].id = bad.cells[0].id;
  assert_invalid(bad, "$.frame.cells[1].id: duplicate cell identifier");
  bad = frame;
  bad.cells[0].parent_id = bad.cells[0].id;
  assert_invalid(bad, "$.frame.cells[0].parent_id: must precede the child identifier");
  bad = frame;
  bad.cells[0].radius = 0.0F;
  assert_invalid(bad, "$.frame.cells[0].radius: must be positive");
  bad = frame;
  bad.cells[0].length = std::numeric_limits<float>::infinity();
  assert_invalid(bad, "$.frame.cells[0].length: number must be finite");
  bad = frame;
  bad.cells[0].species.pop_back();
  assert_invalid(bad, "$.frame.cells[0].species: expected 2 values");
  bad = frame;
  bad.time = -1.0;
  assert_invalid(bad, "$.frame.time: must be non-negative");
  bad = frame;
  bad.backend.device.clear();
  assert_invalid(bad, "$.frame.backend: name and device must not be empty");
  bad = frame;
  bad.constraints.spheres[0].id = bad.constraints.planes[0].id;
  assert_invalid(bad, "$.frame.constraints.spheres[0].id: duplicate constraint identifier");
  bad = frame;
  bad.constraints.planes[0].inward_normal = {0.0F, 2.0F, 0.0F};
  assert_invalid(bad, "$.frame.constraints.planes[0].inward_normal: must be normalized");
  bad = frame;
  bad.constraints.boxes[0].half_extents[1] = 0.0F;
  assert_invalid(bad, "$.frame.constraints.boxes[0].half_extents: values must be positive");
  bad = frame;
  bad.constraints.cylinders[0].half_height = -1.0F;
  assert_invalid(bad, "$.frame.constraints.cylinders[0].half_height: must be positive");
  bad = frame;
  bad.signal_grid->levels = {1.0F};
  assert_invalid(bad, "$.frame.signal_grid.levels: expected 8 values");
  bad = frame;
  bad.signal_grid->spacing[2] = 0.0F;
  assert_invalid(bad, "$.frame.signal_grid.spacing[2]: must be positive");
  bad = frame;
  bad.signal_grid->x_lower.values.pop_back();
  assert_invalid(bad, "$.frame.signal_grid.boundaries.x_lower.values: expected 2 values for fixed");
  bad = frame;
  bad.signal_grid->y_upper.values = {1.0F};
  assert_invalid(bad,
                 "$.frame.signal_grid.boundaries.y_upper.values: expected 0 values for no_flux");
  bad = frame;
  bad.channel_metadata.signals = ChannelMetadata::Labels{std::nullopt};
  assert_invalid(bad, "channel_metadata.signals: expected 2 labels, got 1");
  bad = frame;
  bad.species_count = microsimulator::max_scene_channels + 1;
  assert_invalid(bad, "$.frame.species_count: exceeds scene presentation channel budget");
  bad = frame;
  bad.signal_grid->signal_count = microsimulator::max_scene_channels + 1;
  assert_invalid(bad,
                 "$.frame.signal_grid.signal_count: exceeds scene presentation channel budget");
}

void test_shared_fixture(const std::filesystem::path& path) {
  // A document shared with the desktop app's tests: both implementations
  // must compute the same canonical digest for it.
  assert_digest(microsimulator::parse_json(
      microsimulator::read_file_prefix(path, microsimulator::max_scene_bytes)));
}

}  // namespace

int main(int argument_count, char** arguments) {
  assert(argument_count == 2);
  test_capture_and_encoding();
  test_frame_validation();
  test_shared_fixture(arguments[1]);
  return 0;
}
