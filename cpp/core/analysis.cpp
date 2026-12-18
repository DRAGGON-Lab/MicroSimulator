#include "microsimulator/analysis.hpp"

#include <algorithm>
#include <array>
#include <format>
#include <fstream>
#include <optional>
#include <random>
#include <system_error>
#include <utility>
#include <vector>

#include "core/simulation_io.hpp"
#include "microsimulator/atomic_file.hpp"
#include "microsimulator/checkpoint_file.hpp"
#include "microsimulator/json.hpp"
#include "microsimulator/names.hpp"
#include "microsimulator/scene.hpp"
#include "microsimulator/sha256.hpp"
#include "parquet_writer.hpp"
#include "zarr_writer.hpp"

namespace microsimulator {

namespace {

namespace fs = std::filesystem;
using detail::ParquetColumn;
using detail::ParquetType;

// The columns of a table, in order, with the rows written so far.
class Table {
 public:
  Table(std::string file, std::vector<ParquetColumn> columns)
      : file_(std::move(file)), columns_(std::move(columns)) {
  }

  [[nodiscard]] const std::string& file() const noexcept {
    return file_;
  }
  [[nodiscard]] const std::vector<ParquetColumn>& columns() const noexcept {
    return columns_;
  }
  [[nodiscard]] std::size_t rows() const noexcept {
    return columns_.front().rows();
  }

  // Appends one row: a value for each column, in the columns' order.
  template <typename... Values>
  void append(const Values&... values) {
    std::size_t column = 0;
    (push(columns_[column++], values), ...);
  }

 private:
  template <typename Value>
  static void push(ParquetColumn& column, const Value& value) {
    column.push(value);
  }
  // A value that may be absent, for a nullable column.
  static void push(ParquetColumn& column, const std::optional<std::uint64_t>& value) {
    column.push(value.value_or(0));
    column.valid.push_back(value.has_value() ? 1 : 0);
  }

  std::string file_;
  std::vector<ParquetColumn> columns_;
};

[[nodiscard]] ParquetColumn column(std::string name, ParquetType type, bool nullable = false) {
  return {.name = std::move(name), .type = type, .nullable = nullable};
}

[[nodiscard]] Table frames_table() {
  using enum ParquetType;
  std::vector<ParquetColumn> columns{
      column("frame_index", uint32),
      column("time", float64),
      column("source", string),
      column("source_sha256", string),
      column("checkpoint_version", uint32),
  };
  for (const auto* role : {"source", "reconstruction"}) {
    const std::string prefix = std::string(role) + "_backend_";
    columns.push_back(column(prefix + "kind", string));
    columns.push_back(column(prefix + "name", string));
    columns.push_back(column(prefix + "device", string));
    columns.push_back(column(prefix + "device_index", uint32));
    columns.push_back(column(prefix + "native", boolean));
  }
  columns.push_back(column("cell_count", uint64));
  columns.push_back(column("species_count", uint32));
  columns.push_back(column("signal_count", uint32));
  columns.push_back(column("contact_count", uint64));
  columns.push_back(column("external_contact_count", uint64));
  return {"frames.parquet", std::move(columns)};
}

[[nodiscard]] Table cells_table() {
  using enum ParquetType;
  return {"cells.parquet",
          {
              column("frame_index", uint32),
              column("id", uint64),
              column("parent_id", uint64, true),
              column("slot", uint32),
              column("position_x", float32),
              column("position_y", float32),
              column("position_z", float32),
              column("direction_x", float32),
              column("direction_y", float32),
              column("direction_z", float32),
              column("cylinder_length", float32),
              column("radius", float32),
              column("capsule_length", float32),
              column("growth_rate", float32),
              column("cell_type", int32),
              column("fixed", boolean),
          }};
}

[[nodiscard]] Table species_table() {
  using enum ParquetType;
  return {"species.parquet",
          {column("frame_index", uint32), column("cell_id", uint64), column("channel", uint32),
           column("level", float32)}};
}

// The columns that close both contact tables: where a contact is and how deep.
void append_contact_geometry(std::vector<ParquetColumn>& columns) {
  for (const auto* name : {"point_x", "point_y", "point_z", "normal_x", "normal_y", "normal_z",
                           "signed_separation", "overlap", "weight"}) {
    columns.push_back(column(name, ParquetType::float32));
  }
}

[[nodiscard]] Table contacts_table() {
  using enum ParquetType;
  std::vector<ParquetColumn> columns{
      column("frame_index", uint32), column("first_id", uint64),    column("second_id", uint64),
      column("first_slot", uint32),  column("second_slot", uint32), column("ordinal", uint8),
  };
  append_contact_geometry(columns);
  return {"contacts.parquet", std::move(columns)};
}

[[nodiscard]] Table external_contacts_table() {
  using enum ParquetType;
  std::vector<ParquetColumn> columns{
      column("frame_index", uint32),     column("cell_id", uint64),
      column("cell_slot", uint32),       column("constraint_id", uint64),
      column("constraint_kind", string), column("location", string),
  };
  append_contact_geometry(columns);
  return {"external_contacts.parquet", std::move(columns)};
}

[[nodiscard]] std::string_view constraint_name(ExternalConstraintKind kind) noexcept {
  switch (kind) {
    case ExternalConstraintKind::plane:
      return "plane";
    case ExternalConstraintKind::sphere:
      return "sphere";
    case ExternalConstraintKind::box:
      return "box";
    case ExternalConstraintKind::cylinder:
      return "cylinder";
  }
  return "";
}

[[nodiscard]] std::string_view location_name(RodContactLocation location) noexcept {
  switch (location) {
    case RodContactLocation::negative:
      return "negative";
    case RodContactLocation::positive:
      return "positive";
    case RodContactLocation::interior:
      return "interior";
  }
  return "";
}

[[nodiscard]] JsonValue real(float value) {
  return JsonValue::number(static_cast<double>(value));
}

[[nodiscard]] JsonValue count(std::size_t value) {
  return JsonValue::integer(std::uint64_t{value});
}

template <typename Values, typename Encode>
[[nodiscard]] JsonValue array_json(const Values& values, Encode&& encode) {
  JsonValue::Array items;
  for (const auto& value : values) {
    items.push_back(encode(value));
  }
  return JsonValue::array(std::move(items));
}

[[nodiscard]] JsonValue boundary_json(const SceneGridBoundary& boundary) {
  return JsonValue::object({
      {"kind", JsonValue::string(std::string(grid_boundary_kind_name(boundary.kind)))},
      {"values", array_json(boundary.values, real)},
  });
}

[[nodiscard]] JsonValue boundaries_json(const SceneSignalGrid& grid) {
  return JsonValue::object({
      {"x_lower", boundary_json(grid.x_lower)},
      {"x_upper", boundary_json(grid.x_upper)},
      {"y_lower", boundary_json(grid.y_lower)},
      {"y_upper", boundary_json(grid.y_upper)},
      {"z_lower", boundary_json(grid.z_lower)},
      {"z_upper", boundary_json(grid.z_upper)},
  });
}

// Whether two grids share everything but their levels.
[[nodiscard]] bool same_geometry(const SceneSignalGrid& left, const SceneSignalGrid& right) {
  return left.signal_count == right.signal_count && left.shape == right.shape &&
         left.origin == right.origin && left.spacing == right.spacing &&
         left.x_lower == right.x_lower && left.x_upper == right.x_upper &&
         left.y_lower == right.y_lower && left.y_upper == right.y_upper &&
         left.z_lower == right.z_lower && left.z_upper == right.z_upper;
}

// A run of frames that share a signal grid.
struct Epoch {
  SceneSignalGrid grid;
  std::vector<std::uint32_t> frames;
  std::vector<double> times;
  // The levels of every frame, one after another.
  std::vector<float> levels;
};

template <typename Value>
[[nodiscard]] std::string_view bytes_of(const std::vector<Value>& values) noexcept {
  return {reinterpret_cast<const char*>(values.data()), values.size() * sizeof(Value)};
}

// Writes an epoch's arrays to the store and returns its record in the
// manifest.
[[nodiscard]] JsonValue write_epoch(detail::ZarrStore& store, std::size_t index,
                                    const Epoch& epoch) {
  const auto& grid = epoch.grid;
  const auto name = std::format("epoch-{:04}", index);
  const auto origin = array_json(grid.origin, real);
  const auto spacing = array_json(grid.spacing, real);
  const auto boundaries = boundaries_json(grid);
  store.add_group(name, JsonValue::object({
                            {"origin", origin},
                            {"spacing", spacing},
                            {"boundaries", boundaries},
                        }));
  const std::vector<std::size_t> shape{epoch.frames.size(), grid.signal_count, grid.shape[0],
                                       grid.shape[1], grid.shape[2]};
  const std::vector<std::size_t> chunks{1, 1, std::min<std::size_t>(grid.shape[0], 64),
                                        std::min<std::size_t>(grid.shape[1], 64),
                                        std::min<std::size_t>(grid.shape[2], 16)};
  const std::vector<std::string> order{"frame", "channel", "x", "y", "z"};
  store.add_array(name + "/levels", "float32", sizeof(float), shape, chunks, order,
                  bytes_of(epoch.levels));
  const std::vector<std::size_t> frames{epoch.frames.size()};
  const std::vector<std::size_t> frame_chunks{std::min<std::size_t>(epoch.frames.size(), 4096)};
  store.add_array(name + "/frame_index", "uint32", sizeof(std::uint32_t), frames, frame_chunks,
                  {"frame"}, bytes_of(epoch.frames));
  store.add_array(name + "/time", "float64", sizeof(double), frames, frame_chunks, {"frame"},
                  bytes_of(epoch.times));
  return JsonValue::object({
      {"name", JsonValue::string(name)},
      {"frame_indices", array_json(epoch.frames, [](std::uint32_t frame) { return count(frame); })},
      {"signal_count", count(grid.signal_count)},
      {"shape", array_json(grid.shape, [](std::uint32_t sites) { return count(sites); })},
      {"origin", origin},
      {"spacing", spacing},
      {"boundaries", boundaries},
      {"dimension_order",
       array_json(order, [](const std::string& axis) { return JsonValue::string(axis); })},
      {"chunks", array_json(chunks, count)},
      {"dtype", JsonValue::string("float32")},
      {"compression", JsonValue::object({
                          {"codec", JsonValue::string("zstd")},
                          {"level", count(7)},
                          {"checksum", JsonValue::boolean(true)},
                      })},
  });
}

void write_bytes(const fs::path& path, std::string_view bytes) {
  std::ofstream file(path, std::ios::binary | std::ios::trunc);
  file.write(bytes.data(), static_cast<std::streamsize>(bytes.size()));
  file.flush();
  if (!file) {
    throw FileError("could not write " + path_text(path));
  }
}

// A folder beside the destination that is removed unless it is moved into
// place.
class Stage {
 public:
  Stage(const fs::path& destination, std::string_view role) {
    std::random_device entropy;
    path_ = sibling(destination, role, entropy);
    fs::create_directory(path_);
  }
  Stage(const Stage&) = delete;
  Stage& operator=(const Stage&) = delete;
  ~Stage() {
    if (!path_.empty()) {
      std::error_code ignored;
      fs::remove_all(path_, ignored);
    }
  }

  [[nodiscard]] const fs::path& path() const noexcept {
    return path_;
  }

  // Moves the folder to the destination. With `replace`, what is there moves
  // aside first, returns if the move fails, and is removed once it succeeds.
  void publish(const fs::path& destination, bool replace) {
    std::error_code ignored;
    const bool occupied = fs::exists(fs::symlink_status(destination, ignored));
    if (occupied && !replace) {
      throw AnalysisError("output already exists: " + path_text(destination));
    }
    fs::path backup;
    if (occupied) {
      std::random_device entropy;
      backup = sibling(destination, "backup-", entropy);
      fs::rename(destination, backup);
    }
    try {
      fs::rename(path_, destination);
    } catch (...) {
      if (!backup.empty()) {
        fs::rename(backup, destination, ignored);
      }
      throw;
    }
    path_.clear();
    if (!backup.empty()) {
      fs::remove_all(backup, ignored);
    }
  }

 private:
  [[nodiscard]] static fs::path sibling(const fs::path& destination, std::string_view role,
                                        std::random_device& entropy) {
    return destination.parent_path() / std::format(".{}.{}{:08x}{:08x}",
                                                   destination.filename().string(), role, entropy(),
                                                   entropy());
  }

  fs::path path_;
};

[[nodiscard]] JsonValue backend_name(BackendKind kind) {
  return JsonValue::string(std::string(backend_kind_name(kind)));
}

}  // namespace

AnalysisSummary export_dataset(std::span<const fs::path> checkpoints, const fs::path& output,
                               const AnalysisOptions& options) {
  const auto occupied = [&output] {
    std::error_code ignored;
    return fs::exists(fs::symlink_status(output, ignored));
  };
  if (occupied() && !options.replace) {
    throw AnalysisError("output already exists: " + path_text(output));
  }
  if (checkpoints.empty()) {
    throw AnalysisError("at least one checkpoint is required");
  }
  const auto destination = fs::absolute(output).lexically_normal();
  fs::create_directories(destination.parent_path());

  Table frames = frames_table();
  Table cells = cells_table();
  Table species = species_table();
  Table contacts = contacts_table();
  Table external_contacts = external_contacts_table();
  JsonValue::Array sources;
  std::vector<Epoch> epochs;
  bool previous_had_grid = false;
  std::optional<double> previous_time;

  Stage stage(destination, "tmp-");
  std::optional<detail::ZarrStore> store;
  JsonValue::Array epoch_records;
  // An epoch is written once the frame after it is known not to extend it.
  const auto close_epoch = [&] {
    if (epochs.empty()) {
      return;
    }
    if (!store.has_value()) {
      store.emplace(stage.path() / "signals.zarr",
                    JsonValue::object({
                        {"format", JsonValue::string(std::string(analysis_format))},
                        {"version", count(analysis_format_version)},
                    }));
    }
    epoch_records.push_back(write_epoch(*store, epoch_records.size(), epochs.back()));
    epochs.back().levels = {};
  };

  for (std::size_t index = 0; index < checkpoints.size(); ++index) {
    const auto& path = checkpoints[index];
    const auto frame_index = static_cast<std::uint32_t>(index);
    // The frame is read from exactly the bytes whose digest is recorded.
    std::string encoded;
    try {
      encoded = read_file_prefix(path, max_checkpoint_bytes + 1);
    } catch (const FileError& error) {
      throw CheckpointError("could not read checkpoint " + path_text(path) + ": " + error.what());
    }
    const auto digest = sha256_hex(encoded);
    const auto document = parse_checkpoint(encoded);
    encoded = {};
    Simulation simulation(document.simulation, options.backend);
    const auto scene = capture_scene(simulation, document.channel_metadata);
    if (previous_time.has_value() && scene.time < *previous_time) {
      throw AnalysisError(std::format("checkpoint {} has time {:.9g}, before prior time {:.9g}",
                                      path_text(path), scene.time, *previous_time));
    }
    previous_time = scene.time;
    const auto label = options.path_provenance ? path_text(fs::weakly_canonical(fs::absolute(path)))
                                               : path_text(path.filename());

    for (const auto& cell : scene.cells) {
      cells.append(frame_index, cell.id, cell.parent_id, cell.slot, cell.position[0],
                   cell.position[1], cell.position[2], cell.direction[0], cell.direction[1],
                   cell.direction[2], cell.length, cell.radius, cell.length + 2.0F * cell.radius,
                   cell.growth_rate, cell.cell_type, cell.fixed);
      for (std::size_t channel = 0; channel < cell.species.size(); ++channel) {
        species.append(frame_index, cell.id, static_cast<std::uint32_t>(channel),
                       cell.species[channel]);
      }
    }

    std::uint64_t contact_count = 0;
    if (options.include_contacts) {
      const auto graph = simulation.find_cell_contacts(options.contact_parameters);
      for (const auto& contact : graph.contacts()) {
        contacts.append(frame_index, contact.first_id, contact.second_id, contact.first_slot,
                        contact.second_slot, contact.ordinal, contact.point_on_first.x,
                        contact.point_on_first.y, contact.point_on_first.z, contact.normal.x,
                        contact.normal.y, contact.normal.z, contact.signed_separation,
                        std::max(0.0F, -contact.signed_separation), contact.weight);
      }
      contact_count = graph.size();
    }
    std::uint64_t external_count = 0;
    if (options.include_external_contacts) {
      const auto graph = simulation.find_external_contacts(options.constraint_parameters);
      for (const auto& contact : graph.contacts()) {
        external_contacts.append(frame_index, contact.cell_id, contact.cell_slot,
                                 contact.constraint_id, constraint_name(contact.constraint_kind),
                                 location_name(contact.location), contact.point_on_cell.x,
                                 contact.point_on_cell.y, contact.point_on_cell.z, contact.normal.x,
                                 contact.normal.y, contact.normal.z, contact.signed_separation,
                                 std::max(0.0F, -contact.signed_separation), contact.weight);
      }
      external_count = graph.size();
    }

    const auto& source = document.source_backend;
    const auto& reconstructed = scene.backend;
    frames.append(
        frame_index, scene.time, std::string_view(label), std::string_view(digest),
        checkpoint_format_version, backend_kind_name(source.kind), std::string_view(source.name),
        std::string_view(source.device), source.device_index, source.native,
        backend_kind_name(reconstructed.kind), std::string_view(reconstructed.name),
        std::string_view(reconstructed.device), reconstructed.device_index, reconstructed.native,
        std::uint64_t{scene.cells.size()}, scene.species_count,
        scene.signal_grid.has_value() ? scene.signal_grid->signal_count : std::uint32_t{0},
        contact_count, external_count);
    sources.push_back(JsonValue::object({
        {"frame_index", count(index)},
        {"path", JsonValue::string(label)},
        {"sha256", JsonValue::string(digest)},
        {"checkpoint_version", count(checkpoint_format_version)},
        {"provenance", document.provenance},
    }));

    if (!scene.signal_grid.has_value()) {
      previous_had_grid = false;
      continue;
    }
    const auto& grid = *scene.signal_grid;
    if (!previous_had_grid || epochs.empty() || !same_geometry(epochs.back().grid, grid)) {
      close_epoch();
      Epoch epoch{.grid = grid, .frames = {}, .times = {}, .levels = {}};
      epoch.grid.levels = {};
      epochs.push_back(std::move(epoch));
    }
    auto& epoch = epochs.back();
    epoch.frames.push_back(frame_index);
    epoch.times.push_back(scene.time);
    epoch.levels.insert(epoch.levels.end(), grid.levels.begin(), grid.levels.end());
    previous_had_grid = true;
  }
  close_epoch();

  std::vector<const Table*> tables{&frames, &cells, &species};
  if (options.include_contacts) {
    tables.push_back(&contacts);
  }
  if (options.include_external_contacts) {
    tables.push_back(&external_contacts);
  }
  JsonValue::Object table_records;
  for (const auto* table : tables) {
    const auto encoded = detail::encode_parquet(table->columns());
    write_bytes(stage.path() / table->file(), encoded);
    table_records.push_back(
        {table->file(),
         JsonValue::object({
             {"rows", count(table->rows())},
             {"schema", array_json(table->columns(),
                                   [](const ParquetColumn& held) {
                                     return JsonValue::object({
                                         {"name", JsonValue::string(held.name)},
                                         {"type", JsonValue::string(std::string(
                                                      detail::parquet_type_name(held.type)))},
                                         {"nullable", JsonValue::boolean(held.nullable)},
                                     });
                                   })},
             {"sha256", JsonValue::string(sha256_hex(encoded))},
         })});
  }

  JsonValue signals;
  if (store.has_value()) {
    signals = JsonValue::object({
        {"path", JsonValue::string("signals.zarr")},
        {"sha256_tree", JsonValue::string(store->tree_digest())},
        {"epochs", JsonValue::array(std::move(epoch_records))},
    });
  }

  const bool any_contacts = options.include_contacts || options.include_external_contacts;
  const auto recorded_options = JsonValue::object({
      {"backend", backend_name(options.backend.kind)},
      {"device_index", count(options.backend.device_index)},
      {"include_contacts", JsonValue::boolean(options.include_contacts)},
      {"include_external_contacts", JsonValue::boolean(options.include_external_contacts)},
      {"path_provenance", JsonValue::boolean(options.path_provenance)},
      {"contact_parameters",
       options.include_contacts
           ? JsonValue::object({
                 {"activation_margin", real(options.contact_parameters.activation_margin)},
                 {"parallel_sine_threshold",
                  real(options.contact_parameters.parallel_sine_threshold)},
                 {"degeneracy_epsilon", real(options.contact_parameters.degeneracy_epsilon)},
             })
           : JsonValue()},
      {"constraint_contact_parameters",
       options.include_external_contacts
           ? JsonValue::object({
                 {"activation_margin", real(options.constraint_parameters.activation_margin)},
                 {"degeneracy_epsilon", real(options.constraint_parameters.degeneracy_epsilon)},
             })
           : JsonValue()},
      {"contact_conformance",
       any_contacts
           ? JsonValue::string(options.backend.kind == BackendKind::cpu ? "cpu_reference"
                                                                        : "hardware_conformant")
           : JsonValue()},
  });

  JsonValue::Object stated{
      {"format", JsonValue::string(std::string(analysis_format))},
      {"version", count(analysis_format_version)},
      {"sources", JsonValue::array(std::move(sources))},
      {"options", recorded_options},
      {"tables", JsonValue::object(std::move(table_records))},
      {"signals", signals},
  };
  const auto dataset_id = sha256_hex(canonical_json(JsonValue::object(stated)));
  stated.push_back({"dataset_id", JsonValue::string(dataset_id)});
  write_bytes(stage.path() / "manifest.json", pretty_json(JsonValue::object(std::move(stated))));
  stage.publish(destination, options.replace);

  return {.output = output,
          .dataset_id = dataset_id,
          .frame_count = checkpoints.size(),
          .cell_rows = cells.rows(),
          .species_rows = species.rows(),
          .contact_rows = options.include_contacts ? contacts.rows() : 0,
          .external_contact_rows = options.include_external_contacts ? external_contacts.rows() : 0,
          .signal_epochs = epochs.size()};
}

}  // namespace microsimulator
