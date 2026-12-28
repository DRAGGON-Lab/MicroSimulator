// Conformance of the engine's check to the one that Lean proves sufficient:
// where the library in lean/ refuses a model, validation refuses it for the
// same reasons in the same words, and where it proves a model well posed,
// validation accepts it.

#include <cassert>
#include <cstdint>
#include <cstdio>
#include <exception>
#include <filesystem>
#include <fstream>
#include <string>
#include <string_view>
#include <vector>

#include "core/rational.hpp"
#include "microsimulator/microsimulator.hpp"

namespace {

namespace ms = microsimulator;
namespace fs = std::filesystem;
using ms::detail::Rational;

void check(bool held, const std::string& file, std::string_view what) {
  if (!held) {
    std::fprintf(stderr, "%s: %.*s\n", file.c_str(), static_cast<int>(what.size()), what.data());
    assert(false);
  }
}

struct Verdict {
  std::string file;
  bool unsupported;
  std::vector<std::string> reasons;
};

// The answers of `lake exe check_model`: a line for each file, and an indented
// line for each reason against it.
[[nodiscard]] std::vector<Verdict> read_verdicts(const fs::path& path) {
  constexpr std::string_view uncovered = "not covered: ";
  std::ifstream input(path);
  std::vector<Verdict> verdicts;
  for (std::string line; std::getline(input, line);) {
    if (line.starts_with("  ")) {
      auto reason = line.substr(2);
      if (reason.starts_with(uncovered)) {
        reason.erase(0, uncovered.size());
      }
      verdicts.back().reasons.push_back(std::move(reason));
    } else {
      verdicts.push_back({.file = line.substr(0, line.find(": ")),
                          .unsupported = line.ends_with(": unsupported"),
                          .reasons = {}});
    }
  }
  return verdicts;
}

void test_verdicts(const fs::path& verdicts, const std::vector<fs::path>& directories) {
  std::size_t accepted = 0;
  std::size_t compared = 0;
  for (const auto& [name, unsupported, reasons] : read_verdicts(verdicts)) {
    fs::path file;
    for (const auto& directory : directories) {
      if (fs::exists(directory / name)) {
        file = directory / name;
      }
    }
    check(!file.empty(), name, "the verdicts name a model that is not there");
    const auto document = ms::read_document(file);
    const auto issues = ms::validate_document(document);
    // An unsupported feature has a location, but no Lean judgment. The engine
    // must still accept the example without counting it as a proved model.
    if (unsupported) {
      check(issues.empty(), name, "the engine rejected an example outside the formal model");
      continue;
    }
    check(issues.empty() == reasons.empty(), name,
          issues.empty() ? "accepted, and Lean refuses it" : issues.front().message);
    if (issues.empty()) {
      ++accepted;
      continue;
    }
    for (const auto& issue : issues) {
      check(issue.path.starts_with("$.spec"), name, "an issue has no place in the document");
    }
    // The solver of the flow refuses some devices before the check is reached.
    try {
      static_cast<void>(ms::Model(ms::model_definition_from_json(document), {}));
    } catch (const ms::IllPosedModelError& error) {
      std::vector<std::string> found;
      for (const auto& issue : error.issues()) {
        found.push_back(issue.message);
      }
      check(found == reasons, name, "refused for other reasons: " + found.front());
      ++compared;
    } catch (const std::exception&) {
    }
  }
  assert(accepted > 0 && compared > 0);
}

void test_rationals_are_the_numbers_of_a_document() {
  assert(Rational::decimal(0.1F) == Rational(1) / Rational(10));
  assert(Rational::decimal(-2.5F) == Rational(-5) / Rational(2));
  assert(Rational::decimal(0.0F) == Rational(0));
  assert(Rational(1) / Rational(3) + Rational(1) / Rational(6) == Rational(1) / Rational(2));
  assert(Rational(1) / Rational(3) < Rational::decimal(0.33333334F));
}

// A rule whose bounds are too large to work out is refused, not accepted.
void test_a_check_that_gives_up_refuses() {
  const ms::Species level{"A"};
  ms::Expr rule = level;
  for (int doubling = 0; doubling < 12; ++doubling) {
    rule = rule * rule + 1.0F;
  }
  bool refused = false;
  try {
    static_cast<void>(ms::Model::builder("tower")
                          .inoculate(ms::Strain{"cell"}.expresses(level, rule), {{}})
                          .build());
  } catch (const ms::IllPosedModelError& error) {
    refused = !error.issues().empty();
  }
  assert(refused);
}

}  // namespace

int main(int argument_count, char** arguments) {
  assert(argument_count == 2);
  const fs::path root = arguments[1];
  test_rationals_are_the_numbers_of_a_document();
  test_a_check_that_gives_up_refuses();
  test_verdicts(root / "lean" / "MicroSimulatorTest" / "verdicts.txt",
                {root / "spec" / "v1alpha1" / "examples", root / "tests" / "well_posedness"});
  return 0;
}
