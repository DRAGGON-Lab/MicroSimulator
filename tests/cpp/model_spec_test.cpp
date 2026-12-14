// Conformance of the engine to the model and run specification: every valid
// document under spec/<version>/examples normalizes to its expected form and
// builds, and every document under spec/<version>/invalid is rejected where
// its index says. Given a directory of checkpoints the C++ examples wrote, the
// model each holds is the fixture of that example.

#include <algorithm>
#include <cassert>
#include <cstdio>
#include <filesystem>
#include <string>
#include <string_view>
#include <vector>

#include "microsimulator/microsimulator.hpp"

namespace {

namespace ms = microsimulator;
namespace fs = std::filesystem;

[[nodiscard]] bool ends_with(const fs::path& path, std::string_view suffix) {
  return path.filename().string().ends_with(suffix);
}

// The files of a directory in name order.
[[nodiscard]] std::vector<fs::path> files_of(const fs::path& directory) {
  std::vector<fs::path> files;
  for (const auto& entry : fs::directory_iterator(directory)) {
    files.push_back(entry.path());
  }
  std::ranges::sort(files);
  return files;
}

// The sibling that holds a document's expected form, such as
// colony.model.normalized.json beside colony.model.json.
[[nodiscard]] fs::path sibling(const fs::path& document, std::string_view form) {
  auto name = document.filename().string();
  name.replace(name.size() - std::string_view(".json").size(), std::string::npos,
               "." + std::string(form) + ".json");
  return document.parent_path() / name;
}

void check(bool held, const fs::path& file, std::string_view what) {
  if (!held) {
    std::fprintf(stderr, "%s: %.*s\n", file.string().c_str(), static_cast<int>(what.size()),
                 what.data());
    assert(false);
  }
}

std::size_t test_valid_documents(const fs::path& examples) {
  std::size_t checked = 0;
  for (const auto& file : files_of(examples)) {
    const bool list = ends_with(file, ".list.json");
    if (!list && !ends_with(file, ".model.json") && !ends_with(file, ".run.json")) {
      continue;
    }
    const auto document = ms::read_document(file);
    const auto normalized = ms::normalize_document(document);
    const auto expected_file = sibling(file, "normalized");
    const auto compact = ms::compact_document(normalized);
    if (fs::exists(expected_file)) {
      check(ms::canonical_json(normalized) == ms::canonical_json(ms::read_document(expected_file)),
            file, "the normalized form differs from the expected one");
    } else {
      check(ms::canonical_json(compact) == ms::canonical_json(document), file,
            "the generated model differs from the compact form");
    }
    check(ms::normalize_document(compact) == normalized, file, "compact form changes the model");
    check(ms::normalize_document(normalized) == normalized, file,
          "normalizing the normalized form changes it");
    const auto issues = ms::validate_document(document);
    check(issues.empty(), file, issues.empty() ? "" : issues.front().message);

    const auto resolved_file = sibling(file, "resolved");
    if (list) {
      check(fs::exists(resolved_file), file, "a list has no expected resolved form");
    }
    if (fs::exists(resolved_file)) {
      const auto resolved = ms::run_definition_to_json(ms::resolve_document(document));
      check(ms::canonical_json(resolved) == ms::canonical_json(ms::read_document(resolved_file)),
            file, "the resolved run differs from the expected one");
    }
    ++checked;
  }
  return checked;
}

std::size_t test_invalid_documents(const fs::path& invalid) {
  const auto index = ms::read_document(invalid / "index.json");
  std::vector<std::string> indexed;
  for (const auto& entry : index.as_array()) {
    const auto file = invalid / entry.find("file")->as_string();
    indexed.push_back(file.filename().string());
    const auto& expected_path = *entry.find("path");

    std::vector<ms::DocumentIssue> issues;
    bool parsed = true;
    try {
      issues = ms::validate_document(ms::read_document(file));
    } catch (const ms::JsonError&) {
      parsed = false;
    }
    if (expected_path.is_null()) {
      check(!parsed, file, "text that is not JSON was read");
      continue;
    }
    check(parsed, file, "the document is not JSON");
    check(!issues.empty(), file, "the document was accepted");
    check(issues.front().path == expected_path.as_string(), file,
          "rejected at " + issues.front().path + ": " + issues.front().message);
  }

  // The index lists every document in the directory, and nothing else.
  std::vector<std::string> present;
  for (const auto& file : files_of(invalid)) {
    if (file.filename() != "index.json") {
      present.push_back(file.filename().string());
    }
  }
  std::ranges::sort(indexed);
  assert(indexed == present);
  return indexed.size();
}

// A C++ example's checkpoint, cpp-<example>.json, holds the model the example
// declares, and that model's document is the fixture of the same name.
std::size_t test_example_models(const fs::path& checkpoints, const fs::path& examples) {
  std::size_t checked = 0;
  for (const auto& file : files_of(checkpoints)) {
    const auto name = file.filename().string();
    if (!name.starts_with("cpp-") || !name.ends_with(".json")) {
      continue;
    }
    const auto run = ms::Model::load(file).run_definition();
    const auto fixture = examples / (file.stem().string() + ".model.json");
    check(fs::exists(fixture), fixture, "the example's model has no fixture");
    check(ms::canonical_json(ms::compact_document(ms::model_definition_to_json(*run.model))) ==
              ms::canonical_json(ms::read_document(fixture)),
          fixture, "the example declares a different model");
    ++checked;
  }
  return checked;
}

}  // namespace

int main(int argument_count, char** arguments) {
  assert(argument_count == 2 || argument_count == 3);
  const fs::path spec = arguments[1];
  const auto valid = test_valid_documents(spec / "examples");
  const auto invalid = test_invalid_documents(spec / "invalid");
  assert(valid > 0 && invalid > 0);
  if (argument_count == 3) {
    assert(test_example_models(arguments[2], spec / "examples") > 0);
  }
  return 0;
}
