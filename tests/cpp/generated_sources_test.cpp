// The programs of tests/source, which the model API for TypeScript writes
// from models. Each C++ program is compiled into this test and run, and the
// model it builds is held to the model it was written from. Takes the
// repository's root.

#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <microsimulator/microsimulator.hpp>
#include <string>
#include <utility>
#include <vector>

// Each program states its function `build` in a namespace of its own.
// NOLINTBEGIN
namespace biopixel {
#include "../source/biopixel.cpp"
}  // namespace biopixel

namespace cell_adhesion {
#include "../source/cell_adhesion.cpp"
}  // namespace cell_adhesion
namespace chamber {
#include "../source/chamber.cpp"
}  // namespace chamber
namespace colony {
#include "../source/colony.cpp"
}  // namespace colony
namespace everything {
#include "../source/everything.cpp"
}  // namespace everything
namespace example_microfluidic_trap {
#include "../source/example_microfluidic_trap.cpp"
}  // namespace example_microfluidic_trap
namespace layout {
#include "../source/layout.cpp"
}  // namespace layout
namespace tutorial_conjugation {
#include "../source/tutorial_conjugation.cpp"
}  // namespace tutorial_conjugation
namespace tutorial_danino_clock {
#include "../source/tutorial_danino_clock.cpp"
}  // namespace tutorial_danino_clock
namespace tutorial_pillar_channel {
#include "../source/tutorial_pillar_channel.cpp"
}  // namespace tutorial_pillar_channel
namespace tutorial_plasmid_segregation {
#include "../source/tutorial_plasmid_segregation.cpp"
}  // namespace tutorial_plasmid_segregation
namespace tutorial_signaling {
#include "../source/tutorial_signaling.cpp"
}  // namespace tutorial_signaling
// NOLINTEND

namespace {

namespace ms = microsimulator;
namespace fs = std::filesystem;

[[nodiscard]] std::string read(const fs::path& path) {
  std::ifstream file(path, std::ios::binary);
  return {std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>()};
}

// The model a document holds, as the engine holds it: every number in single
// precision, and nothing a builder does not state.
[[nodiscard]] ms::ModelDefinition held(const ms::JsonValue& document) {
  auto definition = ms::model_definition_from_json(ms::normalize_document(document));
  definition.extensions = ms::JsonValue::object({});
  definition.extensions_required.clear();
  return definition;
}

}  // namespace

int main(int argument_count, char** arguments) {
  if (argument_count != 2) {
    std::fprintf(stderr, "usage: %s REPOSITORY\n", arguments[0]);
    return 2;
  }
  const fs::path root = arguments[1];
  const std::vector<std::pair<std::string, ms::ModelBuilder (*)()>> programs{
      {"biopixel", biopixel::build},
      {"cell_adhesion", cell_adhesion::build},
      {"chamber", chamber::build},
      {"colony", colony::build},
      {"everything", everything::build},
      {"example_microfluidic_trap", example_microfluidic_trap::build},
      {"layout", layout::build},
      {"tutorial_conjugation", tutorial_conjugation::build},
      {"tutorial_danino_clock", tutorial_danino_clock::build},
      {"tutorial_pillar_channel", tutorial_pillar_channel::build},
      {"tutorial_plasmid_segregation", tutorial_plasmid_segregation::build},
      {"tutorial_signaling", tutorial_signaling::build},
  };
  int failures = 0;
  for (const auto& [name, build] : programs) {
    auto own = root / "tests" / "source" / (name + ".model.json");
    auto fixture = name;
    for (auto& letter : fixture) {
      letter = letter == '_' ? '-' : letter;
    }
    const auto path =
        fs::exists(own) ? own : root / "spec" / "v1alpha1" / "examples" / (fixture + ".model.json");
    const auto expected = held(ms::parse_json(read(path)));
    auto builder = build();
    if (name == "cell_adhesion") builder.on(ms::Backend::experimental_cpu());
    const auto built = held(ms::model_definition_to_json(builder.build().definition()));
    if (ms::canonical_json(ms::model_definition_to_json(built)) !=
        ms::canonical_json(ms::model_definition_to_json(expected))) {
      std::fprintf(stderr, "%s does not build the model it was written from\n", name.c_str());
      ++failures;
    }
  }
  return failures == 0 ? 0 : 1;
}
