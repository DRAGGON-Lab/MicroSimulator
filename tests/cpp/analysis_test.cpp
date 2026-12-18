// An ordered sequence of checkpoints is exported as an analysis dataset:
// Parquet tables and a Zarr signal store under a manifest that carries their
// digests and the dataset's identity.

#include <algorithm>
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

constexpr std::size_t whole = std::size_t{1} << 30U;

template <typename Body>
void assert_refused(Body&& body, std::string_view fragment) {
  bool refused = false;
  try {
    body();
  } catch (const ms::AnalysisError& error) {
    refused = std::string_view(error.what()).find(fragment) != std::string_view::npos;
  }
  assert(refused);
}

[[nodiscard]] ms::JsonValue manifest_of(const fs::path& dataset) {
  return ms::parse_json(ms::read_file_prefix(dataset / "manifest.json", whole));
}

// The digest of a folder's tree, read back from disk: for each file in order
// of its path's elements, the length of its relative path as eight big-endian
// bytes, the path, and the SHA-256 of its contents.
[[nodiscard]] std::string tree_digest(const fs::path& root) {
  std::vector<fs::path> files;
  for (const auto& entry : fs::recursive_directory_iterator(root)) {
    if (entry.is_regular_file()) {
      files.push_back(entry.path().lexically_relative(root));
    }
  }
  std::ranges::sort(files);
  std::string message;
  for (const auto& file : files) {
    const auto name = file.generic_string();
    for (int shift = 56; shift >= 0; shift -= 8) {
      message.push_back(static_cast<char>((name.size() >> static_cast<unsigned>(shift)) & 0xFFU));
    }
    message += name;
    const auto digest = ms::sha256_hex(ms::read_file_prefix(root / file, whole));
    for (std::size_t index = 0; index < digest.size(); index += 2) {
      message.push_back(static_cast<char>(std::stoi(digest.substr(index, 2), nullptr, 16)));
    }
  }
  return ms::sha256_hex(message);
}

}  // namespace

int main() {
  const auto directory = fs::temp_directory_path() / "microsimulator-analysis-test";
  fs::remove_all(directory);
  fs::create_directories(directory);

  // Two checkpoints of cells in a trap that carries one signal.
  const ms::Signal nutrient{"nutrient"};
  auto cell = ms::Strain{"cell"}.grows(0.5F).divides_at(ms::uniform(3.2F, 3.8F));
  auto chip = ms::Layout{.boxes = {{.low = {0, 0, 0}, .high = {20, 120, 1.5F}},
                                   {.low = {20, 50, 0}, .high = {60, 70, 1.5F}}},
                         .size = {60, 120},
                         .ports = {{.side = ms::GridFace::y_lower, .speed = 20.0F},
                                   {.side = ms::GridFace::y_upper}}}
                  .carrying(nutrient, {.diffusion = 40, .inlet = 10, .initial = 10});
  auto model = ms::Model::builder("analysis")
                   .inside(chip)
                   .inoculate(cell, {{.position = {55, 60, 0.75F}, .length = 3.0F},
                                     {.position = {56, 60.9F, 0.75F}, .length = 3.0F}})
                   .build();
  const std::vector<fs::path> checkpoints{directory / "frame-0.json", directory / "frame-1.json"};
  model.save(checkpoints[0]);
  for (int step = 0; step < 10; ++step) {
    model.step(0.02F);
  }
  model.save(checkpoints[1]);

  const ms::AnalysisOptions options{.include_contacts = true, .include_external_contacts = true};
  const auto output = directory / "nested" / "run.dataset";
  const auto summary = ms::export_dataset(checkpoints, output, options);
  assert(summary.output == output && summary.frame_count == 2 && summary.signal_epochs == 1);
  assert(summary.cell_rows == 2 * model.cell_count() && summary.species_rows == 0);

  const auto manifest = manifest_of(output);
  assert(manifest.find("format")->as_string() == ms::analysis_format);
  assert(manifest.find("version")->as_integer_token() == "5");
  // The identity is the digest of everything else the manifest states.
  ms::JsonValue::Object stated;
  for (const auto& member : manifest.as_object()) {
    if (member.key != "dataset_id") {
      stated.push_back(member);
    }
  }
  assert(manifest.find("dataset_id")->as_string() == summary.dataset_id);
  assert(summary.dataset_id == ms::sha256_hex(ms::canonical_json(ms::JsonValue::object(stated))));

  // Each table is a Parquet file whose digest and rows the manifest states.
  const auto& tables = manifest.find("tables")->as_object();
  assert(tables.size() == 5);
  for (const auto& table : tables) {
    const auto bytes = ms::read_file_prefix(output / table.key, whole);
    assert(bytes.starts_with("PAR1") && bytes.ends_with("PAR1"));
    assert(table.value.find("sha256")->as_string() == ms::sha256_hex(bytes));
  }
  const auto& cells = *manifest.find("tables")->find("cells.parquet");
  assert(cells.find("rows")->as_integer_token() == std::to_string(summary.cell_rows));
  const auto& parent = cells.find("schema")->as_array()[2];
  assert(parent.find("name")->as_string() == "parent_id");
  assert(parent.find("type")->as_string() == "uint64" && parent.find("nullable")->as_boolean());
  assert(manifest.find("options")->find("contact_conformance")->as_string() == "cpu_reference");

  // The signal store is Zarr format 3, and its tree digest is the manifest's.
  const auto& signals = *manifest.find("signals");
  assert(signals.find("path")->as_string() == "signals.zarr");
  assert(signals.find("sha256_tree")->as_string() == tree_digest(output / "signals.zarr"));
  const auto& epoch = signals.find("epochs")->as_array()[0];
  assert(epoch.find("name")->as_string() == "epoch-0000");
  assert(epoch.find("frame_indices")->as_array().size() == 2);
  const auto levels = ms::parse_json(
      ms::read_file_prefix(output / "signals.zarr" / "epoch-0000" / "levels" / "zarr.json", whole));
  assert(levels.find("zarr_format")->as_integer_token() == "3");
  assert(levels.find("data_type")->as_string() == "float32");
  assert(levels.find("shape")->as_array().size() == 5);
  assert(fs::exists(output / "signals.zarr" / "epoch-0000" / "levels" / "c" / "1" / "0" / "0" /
                    "0" / "0"));

  // Equal checkpoints and options give an equal dataset.
  const auto again = ms::export_dataset(checkpoints, directory / "again.dataset", options);
  assert(again.dataset_id == summary.dataset_id);
  assert(ms::read_file_prefix(directory / "again.dataset" / "cells.parquet", whole) ==
         ms::read_file_prefix(output / "cells.parquet", whole));

  // A refused export leaves the destination as it was and nothing beside it.
  const std::vector<fs::path> backwards{checkpoints[1], checkpoints[0]};
  assert_refused([&] { (void)ms::export_dataset(backwards, directory / "backwards.dataset"); },
                 "before prior time");
  assert(!fs::exists(directory / "backwards.dataset"));
  assert_refused([&] { (void)ms::export_dataset({}, directory / "empty.dataset"); },
                 "at least one checkpoint is required");
  assert_refused([&] { (void)ms::export_dataset(checkpoints, output); }, "output already exists");
  assert(manifest_of(output) == manifest);
  std::size_t beside = 0;
  for ([[maybe_unused]] const auto& entry : fs::directory_iterator(directory)) {
    ++beside;
  }
  assert(beside == 4);

  // With `replace`, a dataset takes the place of what is there.
  const std::vector<fs::path> first{checkpoints[0]};
  const auto replaced = ms::export_dataset(first, output, {.replace = true});
  assert(replaced.frame_count == 1 && replaced.dataset_id != summary.dataset_id);
  assert(manifest_of(output).find("tables")->as_object().size() == 3);
  return 0;
}
