// A photomask drawing is read as polylines, and its closed axis-aligned
// rectangles are found among them and matched by size.

#include <cassert>
#include <cmath>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <set>
#include <string>
#include <string_view>
#include <vector>

#include "microsimulator/masks.hpp"

namespace {

namespace ms = microsimulator;

// A block that holds one closed square and a model space that holds another.
const std::string drawing =
    "  0\nSECTION\n  2\nBLOCKS\n"
    "  0\nBLOCK\n  2\nFEATURE\n"
    "  0\nLWPOLYLINE\n  8\nBLOCK-LAYER\n 70\n1\n"
    " 10\n10\n 20\n20\n 10\n11\n 20\n20\n"
    " 10\n11\n 20\n21\n 10\n10\n 20\n21\n"
    "  0\nENDBLK\n  0\nENDSEC\n"
    "  0\nSECTION\n  2\nENTITIES\n"
    "  0\nLWPOLYLINE\n  8\nMODEL-LAYER\n 70\n1\n"
    " 10\n0\n 20\n0\n 10\n+1.0E0\n 20\n0\n"
    " 10\n1\n 20\n1\n 10\n0\n 20\n1\n"
    "  0\nCIRCLE\n 10\n5\n 20\n5\n"
    "  0\nENDSEC\n  0\nEOF\n";

[[nodiscard]] std::string with(std::string text, std::string_view from, std::string_view to) {
  const auto at = text.find(from);
  assert(at != std::string::npos);
  return text.replace(at, from.size(), to);
}

template <typename Body>
void assert_refused(Body&& body, std::string_view fragment) {
  bool refused = false;
  try {
    body();
  } catch (const ms::MaskError& error) {
    refused = std::string_view(error.what()).find(fragment) != std::string_view::npos;
  }
  assert(refused);
}

void test_polylines_are_read_from_model_space_and_blocks_on_request() {
  const auto model_space = ms::parse_mask_polylines(drawing);
  assert(model_space.size() == 1);
  assert(model_space[0].layer == "MODEL-LAYER" && model_space[0].closed);
  assert(!model_space[0].block.has_value());
  assert((model_space[0].vertices ==
          std::vector<std::array<double, 2>>{{0.0, 0.0}, {1.0, 0.0}, {1.0, 1.0}, {0.0, 1.0}}));

  const auto with_blocks = ms::parse_mask_polylines(drawing, true);
  assert(with_blocks.size() == 2);
  assert(with_blocks[0].block == "FEATURE" && with_blocks[0].layer == "BLOCK-LAYER");
  assert((with_blocks[0].vertices[0] == std::array<double, 2>{10.0, 20.0}));

  // Lines may end with a carriage return and a line feed.
  std::string carriage;
  for (const char character : drawing) {
    carriage += character == '\n' ? std::string("\r\n") : std::string(1, character);
  }
  assert(ms::parse_mask_polylines(carriage, true) == with_blocks);
}

void test_unusable_drawings_are_refused() {
  assert_refused([] { (void)ms::parse_mask_polylines("0"); }, "not a group-coded DXF document");
  assert_refused(
      [] { (void)ms::parse_mask_polylines("  0\nSECTION\n  2\nHEADER\n  0\nENDSEC\n  0\nEOF\n"); },
      "no model-space polylines");
  for (const std::string_view bad : {"nan", "inf", "1_0", "1.0x", ""}) {
    assert_refused(
        [&] {
          (void)ms::parse_mask_polylines(with(drawing, "+1.0E0", bad));
        },
        "malformed 10 group");
  }
  assert_refused([] { (void)ms::parse_mask_polylines(with(drawing, " 70\n1\n 10\n0", " 70\nx\n 10\n0")); },
                 "malformed 70 group");

  const auto directory = std::filesystem::temp_directory_path() / "microsimulator-masks-test";
  std::filesystem::create_directories(directory);
  const auto empty = directory / "empty.dxf";
  std::ofstream(empty, std::ios::binary).flush();
  assert_refused([&] { (void)ms::load_mask_polylines(empty); }, "mask file is empty");
  const auto held = directory / "held.dxf";
  std::ofstream(held, std::ios::binary) << drawing;
  assert(ms::load_mask_polylines(held).size() == 1);
  assert_refused([&] { (void)ms::load_mask_polylines(held, 8); }, "exceeds the 8-byte limit");
  assert_refused([&] { (void)ms::load_mask_polylines(directory / "absent.dxf"); },
                 "could not read mask");
}

void test_rectangles_are_found_and_matched() {
  const std::vector<ms::MaskPolyline> polylines{
      {.layer = "A", .closed = true, .vertices = {{0, 0}, {2, 0}, {2, 1}, {0, 1}}, .block = {}},
      {.layer = "A", .closed = false, .vertices = {{0, 0}, {2, 0}, {2, 1}, {0, 1}}, .block = {}},
      {.layer = "A", .closed = true, .vertices = {{0, 0}, {2, 0.5}, {2, 1}, {0, 1}}, .block = {}},
      {.layer = "B",
       .closed = true,
       .vertices = {{0, 0}, {1, 0}, {1, 2}, {0, 2}, {0, 0}},
       .block = {}},
  };
  const auto rectangles = ms::extract_rectangles(polylines, std::nullopt, 10.0);
  assert(rectangles.size() == 2);
  assert((rectangles[0] ==
          ms::MaskRectangle{.layer = "A", .center = {10.0, 5.0}, .width = 20.0, .height = 10.0}));
  assert(ms::extract_rectangles(polylines, "B").size() == 1);

  assert(ms::match_rectangles(rectangles, 10.0, 20.0).size() == 2);
  assert(ms::match_rectangles(rectangles, 10.0, 20.0, 1.0, false).size() == 1);
  assert_refused([&] { (void)ms::extract_rectangles(polylines, std::nullopt, 0.0); },
                 "unit scale must be positive");
  assert_refused([&] { (void)ms::extract_rectangles(polylines, std::nullopt, std::nan("")); },
                 "unit scale must be positive");
  assert_refused([&] { (void)ms::match_rectangles(rectangles, 0.0, 1.0); },
                 "match dimensions must be positive");
  assert_refused([&] { (void)ms::match_rectangles(rectangles, 1.0, 1.0, std::nan("")); },
                 "match dimensions must be positive");
}

void test_the_prindle_mask_yields_its_trap_array(const std::filesystem::path& file) {
  const auto polylines = ms::load_mask_polylines(file);
  const auto rectangles = ms::extract_rectangles(polylines, "Layer-2", 1000.0);
  const auto traps = ms::match_rectangles(rectangles, 110.0, 100.0, 1.0);
  assert(traps.size() == 496);
  std::set<long> columns;
  std::set<long> rows;
  for (const auto& trap : traps) {
    columns.insert(std::lround(trap.center[0] * 10.0));
    rows.insert(std::lround(trap.center[1] * 10.0));
  }
  assert(columns.size() == 16 && rows.size() == 31);
  // Columns lie 135, 160, or 172.5 apart over 2400, and rows 125 apart, in
  // tenths of a micrometer.
  std::set<long> pitches;
  for (auto at = columns.begin(); std::next(at) != columns.end(); ++at) {
    pitches.insert(*std::next(at) - *at);
  }
  assert((pitches == std::set<long>{1350, 1600, 1725}));
  assert(std::abs(*columns.rbegin() - *columns.begin() - 24000) <= 10);
  assert(std::abs(*rows.rbegin() - *rows.begin() - 37500) <= 10);
  // Blocks hold more polylines, each named for its definition.
  const auto all = ms::load_mask_polylines(file, ms::max_mask_bytes, true);
  assert(all.size() > polylines.size());
}

}  // namespace

int main(int argument_count, char** arguments) {
  assert(argument_count == 2);
  test_polylines_are_read_from_model_space_and_blocks_on_request();
  test_unusable_drawings_are_refused();
  test_rectangles_are_found_and_matched();
  test_the_prindle_mask_yields_its_trap_array(arguments[1]);
  return 0;
}
