// A chip design's scene is read as data, and a window cut from it holds the
// fluid of one part of the chip with the places channels cross its sides.

#include <algorithm>
#include <cassert>
#include <cmath>
#include <filesystem>
#include <string>
#include <string_view>
#include <vector>

#include "microsimulator/design.hpp"

namespace {

namespace ms = microsimulator;

// One channel along y with a row of four trenches off its right side.
const std::string comb = R"({
  "version": "0.6.2", "design": "comb", "passes": true,
  "layers": [{"name": "trench", "height_um": 1.0, "gds": 1},
             {"name": "flow", "height_um": 20.0}],
  "outlines": {"tooth": [{"path": "tooth", "layer": "trench", "rect": [0, 0, 25, 2]}]},
  "shapes": [{"path": "lane.channel", "layer": "flow", "rect": [1000, 500, 1100, 900]}],
  "translates": [{"path": "lane.right", "outline": "tooth", "origin": [1100, 600],
                  "step": [0, 10], "count": 4, "quarter_turns": 0}],
  "ports": [{"path": "lane.inlet", "at": [1050, 500], "width_um": 100, "layer": "flow",
             "facing": [0, -1]}],
  "flows": [{"element": "lane", "start": "a", "end": "b", "flow_ul_min": 1.2,
             "velocity_mm_s": 10.0, "shear_pa": 0.5, "reynolds": 0.1}],
  "pressures_mbar": {"a": 10.0, "b": 0},
  "viscosity_mpa_s": 0.7,
  "fractions": {"inducer": {"a": 1.0, "b": 0.25}},
  "instances": [{"path": "lane", "region": "trench_lane", "rect": [1000, 500, 1125, 900]},
                {"path": "label", "region": "text", "rect": null}],
  "a_member_of_a_later_patch": {"anything": [1, 2, 3]}
})";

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
  } catch (const ms::DesignSceneError& error) {
    refused = std::string_view(error.what()).find(fragment) != std::string_view::npos;
  }
  assert(refused);
}

[[nodiscard]] bool holds(const ms::DesignWindow& window, const ms::DesignBox& box) {
  return std::ranges::find(window.boxes, box) != window.boxes.end();
}

void test_a_scene_is_read_as_data() {
  const auto scene = ms::parse_design_scene(comb);
  assert(scene.version == "0.6.2" && scene.design == "comb" && scene.passes);
  assert(scene.layers.size() == 2 && scene.layers[1].height == 20.0);
  assert(scene.rectangles.size() == 1 && scene.rows.size() == 1 && scene.rows[0].count == 4);
  assert(scene.outlines.at("tooth").size() == 1);
  assert(scene.ports[0].facing == (ms::DesignPoint{0.0, -1.0}));
  assert(scene.pressures_mbar.at("a") == 10.0 && scene.pressures_mbar.at("b") == 0.0);
  assert(scene.viscosity_mpa_s == 0.7);
  assert(scene.fraction("inducer", "b") == 0.25);
  assert(scene.flows_of("lane").size() == 1 && scene.flows_of("elsewhere").empty());
  assert(scene.instance("lane").high == (ms::DesignPoint{1125.0, 900.0}));
  assert(!scene.instance("label").low.has_value());
  assert_refused([&] { (void)scene.instance("absent"); }, "places no region at 'absent'");
  assert_refused([&] { (void)scene.fraction("dye", "a"); }, "feeds no species 'dye'");
  assert_refused([&] { (void)scene.fraction("inducer", "c"); }, "no vertex 'c'");
}

void test_a_malformed_scene_is_refused() {
  const auto refused = [](const std::string& text, std::string_view fragment) {
    assert_refused([&] { (void)ms::parse_design_scene(text); }, fragment);
  };
  refused("{", "not valid JSON");
  refused("[]", "the scene must be a JSON object");
  for (const std::string_view taken : {"\"0.6.0\"", "\"0.6.12\""}) {
    assert(ms::parse_design_scene(with(comb, "\"0.6.2\"", taken)).passes);
  }
  for (const std::string_view other :
       {"\"0.5.0\"", "\"0.7.0\"", "\"1.6.0\"", "\"0.6\"", "\"0.6.0-rc1\"", "\"v0.6.0\"", "null"}) {
    refused(with(comb, "\"0.6.2\"", other), "this reader takes 0.6.0 and later patches");
  }
  refused(with(comb, "\"0.6.2\"", "\"0.06.2\""), "is not a semantic version");
  refused(with(comb, "\"0.6.2\"", "6"), "states no semantic version");
  refused(with(comb, "\"passes\": true", "\"passes\": 1"), "passes must be true or false");
  refused(with(comb, "[0, 0, 25, 2]", "[0, 0, 25]"), "four numbers");
  refused(with(comb, "[0, 0, 25, 2]", "[30, 0, 25, 2]"), "low corner");
  refused(with(comb, "\"height_um\": 1.0", "\"height_um\": 0"), "height_um must be positive");
  refused(with(comb, "\"count\": 4", "\"count\": 4.0"), "non-negative whole number");
  refused(with(comb, "\"count\": 4", "\"count\": -1"), "non-negative whole number");
  refused(with(comb, "\"b\": 0}", "\"b\": true}"), "pressures_mbar['b'] must be a number");
  refused(with(comb, "\"flows\"", "\"streams\""), "has no 'flows'");
  refused(with(comb, "\"viscosity_mpa_s\": 0.7", "\"viscosity_mpa_s\": 0.7, \"design\": \"x\""),
          "not valid JSON");
}

void test_a_window_holds_clipped_fluid_in_its_own_coordinates() {
  const auto scene = ms::parse_design_scene(comb);
  // Trenches stand at y = 600, 610, 620, and 630, each 2 high. The window
  // takes the second whole, half of the third, and 15 of their 25 length.
  const auto window = scene.window({1090.0, 605.0}, {1115.0, 621.0});
  assert(window.origin == (ms::DesignPoint{1090.0, 605.0}));
  assert(window.size == (ms::DesignPoint{25.0, 16.0}));
  assert(window.local(1100.0, 610.0) == (ms::DesignPoint{10.0, 5.0}));
  assert(window.boxes.size() == 3);
  assert(holds(window, {.low = {0.0, 0.0, 0.0}, .high = {10.0, 16.0, 20.0}}));
  assert(holds(window, {.low = {10.0, 5.0, 0.0}, .high = {25.0, 7.0, 1.0}}));
  assert(holds(window, {.low = {10.0, 15.0, 0.0}, .high = {25.0, 16.0, 1.0}}));
  const auto fluid = window.fluid_boxes();
  assert(fluid.size() == 3 && fluid[0].high.z == 20.0F);

  assert(scene.window({0.0, 0.0}, {10.0, 10.0}).boxes.empty());
  assert_refused([&] { (void)scene.window({10.0, 10.0}, {10.0, 20.0}); },
                 "beyond its low corner");
}

void test_a_row_is_turned_then_stepped_and_placed_only_where_it_reaches() {
  // The tooth (0,0)-(25,2) after each number of quarter turns about its origin.
  struct Turn {
    std::string_view count;
    ms::DesignPoint low;
    ms::DesignPoint high;
  };
  for (const auto& turn : {Turn{"0", {0.0, 0.0}, {25.0, 2.0}}, Turn{"1", {-2.0, 0.0}, {0.0, 25.0}},
                           Turn{"2", {-25.0, -2.0}, {0.0, 0.0}},
                           Turn{"3", {0.0, -25.0}, {2.0, 0.0}}}) {
    auto turned =
        with(comb, "\"quarter_turns\": 0", "\"quarter_turns\": " + std::string(turn.count));
    turned = with(turned, "\"origin\": [1100, 600]", "\"origin\": [500, 500]");
    turned = with(turned, "\"step\": [0, 10]", "\"step\": [-40, 30]");
    const auto window = ms::parse_design_scene(turned).window({0.0, 0.0}, {1000.0, 1000.0});
    for (int at = 0; at < 4; ++at) {
      const double x = 500.0 - 40.0 * at;
      const double y = 500.0 + 30.0 * at;
      assert(holds(window, {.low = {x + turn.low[0], y + turn.low[1], 0.0},
                            .high = {x + turn.high[0], y + turn.high[1], 1.0}}));
    }
  }

  // A row of a million million teeth costs what the window holds of it.
  const auto many = with(comb, "\"count\": 4", "\"count\": 1000000000000");
  const auto held = ms::parse_design_scene(many).window({1090.0, 100600.0}, {1115.0, 100625.0});
  assert(held.boxes.size() == 3);

  assert_refused(
      [] {
        (void)ms::parse_design_scene(with(comb, "\"outline\": \"tooth\"", "\"outline\": \"x\""))
            .window({0.0, 0.0}, {1.0, 1.0});
      },
      "row 'lane.right' places unknown outline 'x'");
  assert_refused(
      [] {
        (void)ms::parse_design_scene(with(comb, "\"layer\": \"flow\", \"rect\"",
                                          "\"layer\": \"metal\", \"rect\""))
            .window({0.0, 0.0}, {1.0, 1.0});
      },
      "unknown layer");
}

void test_a_window_reports_where_channels_cross_its_sides() {
  // Teeth 2 wide at a pitch of 10 stand to the right of the window, which
  // ends where they begin; the channel inside runs the window's height.
  const auto window = ms::parse_design_scene(comb).window({1000.0, 595.0}, {1100.0, 625.0});
  std::vector<ms::DesignCrossing> teeth;
  std::size_t ends = 0;
  for (const auto& crossing : window.crossings) {
    if (crossing.side == ms::GridFace::x_upper) {
      teeth.push_back(crossing);
    } else {
      assert(crossing.side == ms::GridFace::y_lower || crossing.side == ms::GridFace::y_upper);
      assert(crossing.low == 0.0 && crossing.high == 100.0 && crossing.path == "lane.channel");
      ++ends;
    }
  }
  assert(ends == 2 && teeth.size() == 3);
  for (std::size_t index = 0; index < teeth.size(); ++index) {
    assert(teeth[index].low == 5.0 + 10.0 * static_cast<double>(index));
    assert(teeth[index].high == 7.0 + 10.0 * static_cast<double>(index));
    assert(teeth[index].height == 20.0 && teeth[index].path == "lane.channel");
  }

  // Of a chip with these rectangles and no row, the crossings of a window.
  const auto crossings = [](std::string_view shapes) {
    auto text = with(comb, R"({"path": "lane.channel", "layer": "flow", "rect": [1000, 500, 1100, 900]})",
                     shapes);
    text = with(text, "\"count\": 4", "\"count\": 0");
    return ms::parse_design_scene(text).window({0.0, 300.0}, {400.0, 800.0}).crossings;
  };
  const auto crosses = [](const std::vector<ms::DesignCrossing>& held, ms::GridFace side,
                          std::string_view path, double low, double high) {
    return std::ranges::any_of(held, [&](const ms::DesignCrossing& crossing) {
      return crossing.side == side && crossing.path == path && crossing.low == low &&
             crossing.high == high && crossing.height == 20.0;
    });
  };
  // A channel runs up the page, a side channel joins it from the right, and a
  // shallow chamber touches the window's right side with only wall beyond.
  const auto joined = crossings(R"({"path": "main", "layer": "flow", "rect": [100, 0, 200, 1000]},
      {"path": "side", "layer": "flow", "rect": [200, 400, 900, 450]},
      {"path": "chamber", "layer": "trench", "rect": [200, 600, 400, 700]},
      {"path": "beyond", "layer": "flow", "rect": [400, 100, 500, 200]})");
  assert(joined.size() == 3);
  assert(crosses(joined, ms::GridFace::y_lower, "main", 100.0, 200.0));
  assert(crosses(joined, ms::GridFace::y_upper, "main", 100.0, 200.0));
  assert(crosses(joined, ms::GridFace::x_upper, "side", 100.0, 150.0));
  // Two rectangles that meet end to end at a side cross it as one does.
  const auto met = crossings(R"({"path": "inside", "layer": "flow", "rect": [100, 300, 200, 800]},
      {"path": "outside", "layer": "trench", "rect": [120, 100, 260, 300]})");
  assert(met.size() == 1 && crosses(met, ms::GridFace::y_lower, "inside", 120.0, 200.0));
}

void test_the_design_tool_scene_gives_the_trap_chamber_window(const std::filesystem::path& file) {
  const auto scene = ms::load_design_scene(file);
  assert(scene.version == "0.6.0" && scene.design == "trap_chamber_chip");
  const auto& trap = scene.instance("trap");
  assert(trap.region == "trap_chamber" && trap.low.has_value() && trap.high.has_value());
  const auto window = scene.window(*trap.low, *trap.high);
  assert(window.size == (ms::DesignPoint{185.0, 300.0}));
  assert(window.boxes.size() == 2);
  assert(holds(window, {.low = {0.0, 0.0, 0.0}, .high = {100.0, 300.0, 10.0}}));
  assert(holds(window, {.low = {100.0, 100.0, 0.0}, .high = {185.0, 200.0, 1.65}}));
  assert(window.crossings.size() == 2);
  assert(window.crossings[0].side == ms::GridFace::y_lower && window.crossings[0].high == 100.0);
  assert(window.crossings[1].side == ms::GridFace::y_upper && window.crossings[1].high == 100.0);

  // What the design says of how the chip is run comes with the geometry:
  // 0.01 uL/min through the 100 by 10 um channel.
  const auto through = scene.flows_of("trap");
  assert(through.size() == 1 && std::abs(through[0].flow_ul_min - 0.01) < 1.0e-12);
  assert(std::abs(through[0].velocity_mm_s - 0.01e-9 / 60.0 / (100e-6 * 10e-6) * 1e3) < 1.0e-9);
  assert(std::abs(scene.fraction("nutrient", through[0].start) - 1.0) < 1.0e-9);

  assert_refused([&] { (void)ms::load_design_scene(file, 64); }, "exceeds the 64-byte limit");
  assert_refused([&] { (void)ms::load_design_scene(file.parent_path() / "absent.json"); },
                 "could not read design scene");
}

}  // namespace

int main(int argument_count, char** arguments) {
  assert(argument_count == 2);
  test_a_scene_is_read_as_data();
  test_a_malformed_scene_is_refused();
  test_a_window_holds_clipped_fluid_in_its_own_coordinates();
  test_a_row_is_turned_then_stepped_and_placed_only_where_it_reaches();
  test_a_window_reports_where_channels_cross_its_sides();
  test_the_design_tool_scene_gives_the_trap_chamber_window(arguments[1]);
  return 0;
}
