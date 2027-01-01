#include "microsimulator/scene.hpp"

#include <array>
#include <cmath>
#include <limits>
#include <unordered_map>
#include <unordered_set>
#include <utility>

#include "core/json_reader.hpp"
#include "core/matrix.hpp"
#include "core/model_access.hpp"
#include "core/producer.hpp"
#include "core/simulation_io.hpp"
#include "microsimulator/atomic_file.hpp"
#include "microsimulator/names.hpp"
#include "microsimulator/sha256.hpp"

namespace microsimulator {
namespace {

using detail::array_json;
using detail::boundary_names;
using detail::floats_to_json;
using detail::JsonPath;
using detail::name_json;

[[noreturn]] void scene_fail(const JsonPath& path, std::string_view message) {
  throw SceneError(path.str() + ": " + std::string(message));
}

void check_channel_budget(std::uint64_t count, const JsonPath& path) {
  if (count > max_scene_channels) {
    scene_fail(path, "exceeds scene presentation channel budget of " +
                         std::to_string(max_scene_channels) + " per group");
  }
}

[[nodiscard]] std::array<const SceneGridBoundary*, 6> boundaries_of(const SceneSignalGrid& grid) {
  return {&grid.x_lower, &grid.x_upper, &grid.y_lower, &grid.y_upper, &grid.z_lower, &grid.z_upper};
}

// The number of levels a grid declares, or an empty optional when the product
// does not fit in 64 bits.
[[nodiscard]] std::optional<std::uint64_t> level_count(const SceneSignalGrid& grid) noexcept {
  std::uint64_t count = grid.signal_count;
  for (const auto dimension : grid.shape) {
    if (dimension != 0 && count > std::numeric_limits<std::uint64_t>::max() / dimension) {
      return std::nullopt;
    }
    count *= dimension;
  }
  return count;
}

void check_finite(float value, const JsonPath& path) {
  if (!std::isfinite(value)) {
    scene_fail(path, "number must be finite");
  }
}

void check_vector(const SceneVector& vector, const JsonPath& path) {
  for (std::size_t component = 0; component < vector.size(); ++component) {
    check_finite(vector[component], path[component]);
  }
}

void check_positive(float value, const JsonPath& path) {
  check_finite(value, path);
  if (value <= 0.0F) {
    scene_fail(path, "must be positive");
  }
}

void check_normalized(const SceneVector& vector, const JsonPath& path) {
  double squared = 0.0;
  for (const float component : vector) {
    squared += static_cast<double>(component) * static_cast<double>(component);
  }
  if (std::abs(std::sqrt(squared) - 1.0) > 1.0e-5) {
    scene_fail(path, "must be normalized");
  }
}

void check_boundary(const SceneGridBoundary& boundary, std::uint32_t signal_count,
                    const JsonPath& path) {
  const std::size_t expected = boundary.kind == GridBoundaryKind::fixed ? signal_count : 0;
  const auto values_path = path["values"];
  if (boundary.values.size() != expected) {
    scene_fail(values_path, "expected " + std::to_string(expected) + " values for " +
                                std::string(grid_boundary_kind_name(boundary.kind)) + " boundary");
  }
  for (std::size_t index = 0; index < boundary.values.size(); ++index) {
    check_finite(boundary.values[index], values_path[index]);
  }
}

[[nodiscard]] SceneVector to_scene_vector(const Vec3& value) noexcept {
  return {value.x, value.y, value.z};
}

[[nodiscard]] SceneGridBoundary to_scene_boundary(const GridBoundary& boundary) {
  return {.kind = boundary.kind, .values = boundary.values};
}

[[nodiscard]] JsonValue id_json(std::uint64_t id) {
  return JsonValue::string(std::to_string(id));
}

[[nodiscard]] JsonValue vector_json(const SceneVector& value) {
  return JsonValue::array(
      {JsonValue::number(value[0]), JsonValue::number(value[1]), JsonValue::number(value[2])});
}

[[nodiscard]] JsonValue boundary_json(const SceneGridBoundary& boundary) {
  return JsonValue::object({
      {"kind", name_json(grid_boundary_kind_name(boundary.kind))},
      {"values", floats_to_json(boundary.values)},
  });
}

SceneMatrix capture_matrix(const Simulation& simulation, const detail::MatrixState& matrix,
                           std::size_t index, const detail::MatrixPool& pool) {
  SceneMatrix layer{};
  layer.signal = static_cast<std::uint32_t>(index);
  layer.mobile_amount = detail::MatrixState::mobile_amount(*simulation.signal_grid(), index);
  const auto& world = simulation.world();
  for (const auto& [id, amount] : pool.bound) {
    if (amount == 0) continue;
    const auto slot = world.slot_for(id);
    layer.coatings.push_back({slot, amount, pool.thickness(world, slot)});
  }
  for (std::size_t i = 0; i < pool.wall.size(); ++i) {
    if (pool.wall[i] > 0) layer.film.push_back({matrix.faces[i].key, pool.wall[i]});
  }
  for (const auto& [id, p] : pool.fragments) {
    layer.fragments.push_back({id, to_scene_vector(p.center), p.radius(pool.rule.density), p.amount,
                               p.wall ? p.wall->count : 0U, p.wall ? p.wall->tension : 0.f});
  }
  return layer;
}

JsonValue matrix_json(const SceneMatrix& layer) {
  return JsonValue::object(
      {{"signal", JsonValue::integer(std::uint64_t{layer.signal})},
       {"mobile_amount", JsonValue::number(layer.mobile_amount)},
       {"coatings", array_json(layer.coatings,
                               [](const SceneCoating& c) {
                                 return JsonValue::object(
                                     {{"slot", JsonValue::integer(std::uint64_t{c.slot})},
                                      {"amount", JsonValue::number(c.amount)},
                                      {"thickness", JsonValue::number(c.thickness)}});
                               })},
       {"film", array_json(layer.film,
                           [](const SceneFilm& f) {
                             return JsonValue::object(
                                 {{"face", JsonValue::integer(std::uint64_t{f.face})},
                                  {"amount", JsonValue::number(f.amount)}});
                           })},
       {"fragments", array_json(layer.fragments, [](const SceneFragment& p) {
          return JsonValue::object({{"id", id_json(p.id)},
                                    {"position", vector_json(p.position)},
                                    {"radius", JsonValue::number(p.radius)},
                                    {"amount", JsonValue::number(p.amount)},
                                    {"wall_links", JsonValue::integer(std::uint64_t{p.wall_links})},
                                    {"wall_tension", JsonValue::number(p.wall_tension)}});
        })}});
}

[[nodiscard]] JsonValue frame_json(const SceneFrame& frame, bool with_levels) {
  JsonValue grid;
  if (frame.signal_grid.has_value()) {
    const auto& value = *frame.signal_grid;
    JsonValue::Object members{
        {"signal_count", JsonValue::integer(std::uint64_t{value.signal_count})},
        {"shape", array_json(value.shape,
                             [](std::uint32_t dimension) {
                               return JsonValue::integer(std::uint64_t{dimension});
                             })},
        {"origin", vector_json(value.origin)},
        {"spacing", vector_json(value.spacing)},
        {"boundaries", JsonValue::object({
                           {"x_lower", boundary_json(value.x_lower)},
                           {"x_upper", boundary_json(value.x_upper)},
                           {"y_lower", boundary_json(value.y_lower)},
                           {"y_upper", boundary_json(value.y_upper)},
                           {"z_lower", boundary_json(value.z_lower)},
                           {"z_upper", boundary_json(value.z_upper)},
                       })},
    };
    if (with_levels) {
      members.push_back({"levels", floats_to_json(value.levels)});
    }
    grid = JsonValue::object(std::move(members));
  }
  JsonValue::Object fields{
      {"time", JsonValue::number(frame.time)},
      {"backend",
       JsonValue::object({
           {"kind", name_json(backend_kind_name(frame.backend.kind))},
           {"name", JsonValue::string(frame.backend.name)},
           {"device", JsonValue::string(frame.backend.device)},
           {"device_index", JsonValue::integer(std::uint64_t{frame.backend.device_index})},
           {"native", JsonValue::boolean(frame.backend.native)},
       })},
      {"species_count", JsonValue::integer(std::uint64_t{frame.species_count})},
      {"cells", array_json(frame.cells,
                           [](const SceneCell& cell) {
                             return JsonValue::object({
                                 {"id", id_json(cell.id)},
                                 {"parent_id", cell.parent_id.has_value() ? id_json(*cell.parent_id)
                                                                          : JsonValue{}},
                                 {"slot", JsonValue::integer(std::uint64_t{cell.slot})},
                                 {"position", vector_json(cell.position)},
                                 {"direction", vector_json(cell.direction)},
                                 {"length", JsonValue::number(cell.length)},
                                 {"radius", JsonValue::number(cell.radius)},
                                 {"growth_rate", JsonValue::number(cell.growth_rate)},
                                 {"cell_type", JsonValue::integer(std::int64_t{cell.cell_type})},
                                 {"fixed", JsonValue::boolean(cell.fixed)},
                                 {"species", floats_to_json(cell.species)},
                             });
                           })},
      {"constraints",
       JsonValue::object({
           {"planes", array_json(frame.constraints.planes,
                                 [](const ScenePlaneConstraint& plane) {
                                   return JsonValue::object({
                                       {"id", id_json(plane.id)},
                                       {"point", vector_json(plane.point)},
                                       {"inward_normal", vector_json(plane.inward_normal)},
                                   });
                                 })},
           {"spheres", array_json(frame.constraints.spheres,
                                  [](const SceneSphereConstraint& sphere) {
                                    return JsonValue::object({
                                        {"id", id_json(sphere.id)},
                                        {"center", vector_json(sphere.center)},
                                        {"radius", JsonValue::number(sphere.radius)},
                                        {"allowed_region",
                                         name_json(constraint_region_name(sphere.allowed_region))},
                                    });
                                  })},
           {"boxes", array_json(frame.constraints.boxes,
                                [](const SceneBoxConstraint& box) {
                                  return JsonValue::object({
                                      {"id", id_json(box.id)},
                                      {"center", vector_json(box.center)},
                                      {"half_extents", vector_json(box.half_extents)},
                                      {"allowed_region",
                                       name_json(constraint_region_name(box.allowed_region))},
                                  });
                                })},
           {"cylinders", array_json(frame.constraints.cylinders,
                                    [](const SceneCylinderConstraint& cylinder) {
                                      return JsonValue::object({
                                          {"id", id_json(cylinder.id)},
                                          {"center", vector_json(cylinder.center)},
                                          {"radius", JsonValue::number(cylinder.radius)},
                                          {"half_height", JsonValue::number(cylinder.half_height)},
                                          {"allowed_region", name_json(constraint_region_name(
                                                                 cylinder.allowed_region))},
                                      });
                                    })},
       })},
      {"signal_grid", std::move(grid)},
      {"channel_metadata",
       channel_metadata_to_json(
           frame.channel_metadata, frame.species_count,
           frame.signal_grid.has_value() ? frame.signal_grid->signal_count : 0)},
  };
  if (!frame.matrix.empty()) fields.emplace_back("matrix", array_json(frame.matrix, matrix_json));
  return JsonValue::object(std::move(fields));
}

}  // namespace

void SceneFrame::validate() const {
  const JsonPath root;
  const auto path = root["frame"];
  check_channel_budget(species_count, path["species_count"]);
  const auto grid_path = path["signal_grid"];
  if (signal_grid.has_value()) {
    if (signal_grid->signal_count == 0) {
      scene_fail(grid_path["signal_count"], "integer is outside [1, 4294967295]");
    }
    check_channel_budget(signal_grid->signal_count, grid_path["signal_count"]);
  }
  try {
    static_cast<void>(channel_metadata.resolved(
        species_count, signal_grid.has_value() ? signal_grid->signal_count : 0));
  } catch (const ChannelMetadataError& error) {
    throw SceneError(error.what());
  }
  if (!std::isfinite(time)) {
    scene_fail(path["time"], "number must be finite");
  }
  if (time < 0.0) {
    scene_fail(path["time"], "must be non-negative");
  }
  if (backend.name.empty() || backend.device.empty()) {
    scene_fail(path["backend"], "name and device must not be empty");
  }

  const auto cells_path = path["cells"];
  std::unordered_set<CellId> cell_ids;
  cell_ids.reserve(cells.size());
  for (std::size_t index = 0; index < cells.size(); ++index) {
    const auto& cell = cells[index];
    const auto cell_path = cells_path[index];
    if (cell.slot != index) {
      scene_fail(cell_path["slot"], "cells must be compact and ordered by slot");
    }
    if (cell.id == invalid_cell_id) {
      scene_fail(cell_path["id"], "integer is outside [1, 18446744073709551615]");
    }
    if (!cell_ids.insert(cell.id).second) {
      scene_fail(cell_path["id"], "duplicate cell identifier");
    }
    if (cell.parent_id.has_value()) {
      if (*cell.parent_id == invalid_cell_id) {
        scene_fail(cell_path["parent_id"], "integer is outside [1, 18446744073709551615]");
      }
      if (*cell.parent_id >= cell.id) {
        scene_fail(cell_path["parent_id"], "must precede the child identifier");
      }
    }
    check_vector(cell.position, cell_path["position"]);
    check_vector(cell.direction, cell_path["direction"]);
    check_normalized(cell.direction, cell_path["direction"]);
    check_finite(cell.length, cell_path["length"]);
    check_finite(cell.radius, cell_path["radius"]);
    if (cell.length < 0.0F) {
      scene_fail(cell_path["length"], "must be non-negative");
    }
    if (cell.radius <= 0.0F) {
      scene_fail(cell_path["radius"], "must be positive");
    }
    check_finite(cell.growth_rate, cell_path["growth_rate"]);
    const auto species_path = cell_path["species"];
    if (cell.species.size() != species_count) {
      scene_fail(species_path, "expected " + std::to_string(species_count) + " values");
    }
    for (std::size_t species = 0; species < cell.species.size(); ++species) {
      check_finite(cell.species[species], species_path[species]);
    }
  }

  const auto constraints_path = path["constraints"];
  std::unordered_set<ConstraintId> constraint_ids;
  const auto check_id = [&](ConstraintId id, const JsonPath& id_path) {
    if (id == invalid_constraint_id) {
      scene_fail(id_path, "integer is outside [1, 18446744073709551615]");
    }
    if (!constraint_ids.insert(id).second) {
      scene_fail(id_path, "duplicate constraint identifier");
    }
  };
  const auto planes_path = constraints_path["planes"];
  for (std::size_t index = 0; index < constraints.planes.size(); ++index) {
    const auto& plane = constraints.planes[index];
    const auto item_path = planes_path[index];
    check_id(plane.id, item_path["id"]);
    check_vector(plane.point, item_path["point"]);
    check_vector(plane.inward_normal, item_path["inward_normal"]);
    check_normalized(plane.inward_normal, item_path["inward_normal"]);
  }
  const auto spheres_path = constraints_path["spheres"];
  for (std::size_t index = 0; index < constraints.spheres.size(); ++index) {
    const auto& sphere = constraints.spheres[index];
    const auto item_path = spheres_path[index];
    check_id(sphere.id, item_path["id"]);
    check_vector(sphere.center, item_path["center"]);
    check_positive(sphere.radius, item_path["radius"]);
  }
  const auto boxes_path = constraints_path["boxes"];
  for (std::size_t index = 0; index < constraints.boxes.size(); ++index) {
    const auto& box = constraints.boxes[index];
    const auto item_path = boxes_path[index];
    check_id(box.id, item_path["id"]);
    check_vector(box.center, item_path["center"]);
    check_vector(box.half_extents, item_path["half_extents"]);
    for (const float extent : box.half_extents) {
      if (extent <= 0.0F) {
        scene_fail(item_path["half_extents"], "values must be positive");
      }
    }
  }
  const auto cylinders_path = constraints_path["cylinders"];
  for (std::size_t index = 0; index < constraints.cylinders.size(); ++index) {
    const auto& cylinder = constraints.cylinders[index];
    const auto item_path = cylinders_path[index];
    check_id(cylinder.id, item_path["id"]);
    check_vector(cylinder.center, item_path["center"]);
    check_positive(cylinder.radius, item_path["radius"]);
    check_positive(cylinder.half_height, item_path["half_height"]);
  }

  if (!signal_grid.has_value()) {
    if (!matrix.empty()) scene_fail(path["matrix"], "EPS requires a signal grid");
    return;
  }
  const auto& grid = *signal_grid;
  const auto shape_path = grid_path["shape"];
  for (std::size_t index = 0; index < grid.shape.size(); ++index) {
    if (grid.shape[index] == 0) {
      scene_fail(shape_path[index], "integer is outside [1, 4294967295]");
    }
  }
  check_vector(grid.origin, grid_path["origin"]);
  const auto spacing_path = grid_path["spacing"];
  for (std::size_t component = 0; component < grid.spacing.size(); ++component) {
    check_positive(grid.spacing[component], spacing_path[component]);
  }
  const auto boundaries_path = grid_path["boundaries"];
  const auto boundaries = boundaries_of(grid);
  for (std::size_t index = 0; index < boundaries.size(); ++index) {
    check_boundary(*boundaries[index], grid.signal_count, boundaries_path[boundary_names[index]]);
  }
  const auto levels_path = grid_path["levels"];
  const auto expected = level_count(grid);
  if (!expected.has_value() || grid.levels.size() != *expected) {
    scene_fail(levels_path, expected.has_value()
                                ? "expected " + std::to_string(*expected) + " values"
                                : std::string("declared level count is too large"));
  }
  for (std::size_t index = 0; index < grid.levels.size(); ++index) {
    check_finite(grid.levels[index], levels_path[index]);
  }
  std::unordered_set<std::uint32_t> materials;
  const auto valid_amount = [](double x) { return x > 0 && std::isfinite(x); };
  for (const auto& layer : matrix) {
    const auto at = path["matrix"];
    if (layer.signal >= grid.signal_count || !materials.insert(layer.signal).second ||
        !std::isfinite(layer.mobile_amount) || layer.mobile_amount < 0)
      scene_fail(at, "invalid EPS channel or liquid amount");
    std::unordered_set<Slot> coated;
    for (const auto& c : layer.coatings)
      if (c.slot >= cells.size() || !coated.insert(c.slot).second || !valid_amount(c.amount) ||
          !valid_amount(c.thickness))
        scene_fail(at["coatings"], "invalid cell coating");
    std::optional<std::size_t> previous;
    for (const auto& f : layer.film) {
      if (f.face / 6 >= *expected / grid.signal_count || (previous && f.face <= *previous) ||
          !valid_amount(f.amount))
        scene_fail(at["film"], "invalid or unordered wall face");
      previous = f.face;
    }
    for (const auto& p : layer.fragments) {
      check_vector(p.position, at["fragments"]);
      if (p.id == invalid_cell_id || !cell_ids.insert(p.id).second || !valid_amount(p.amount) ||
          !valid_amount(p.radius) || !std::isfinite(p.wall_tension) || p.wall_tension < 0 ||
          (!p.wall_links && p.wall_tension != 0))
        scene_fail(at["fragments"], "invalid EPS fragment");
    }
  }
}

SceneFrame capture_scene(const Simulation& simulation, const ChannelMetadata& channel_metadata,
                         std::optional<SignalGridVelocityField>* velocity,
                         const detail::MatrixState* matrix) {
  // Reject an oversized channel count before copying state or expanding labels.
  const JsonPath root;
  const auto frame_path = root["frame"];
  const auto grid_path = frame_path["signal_grid"];
  check_channel_budget(simulation.species_count(), frame_path["species_count"]);
  check_channel_budget(simulation.signal_count(), grid_path["signal_count"]);

  auto checkpoint = simulation.checkpoint();
  const auto backend = simulation.backend_info();
  std::unordered_map<CellId, CellId> parents;
  parents.reserve(checkpoint.world.lineage.size());
  for (const auto& entry : checkpoint.world.lineage) {
    parents.emplace(entry.child, entry.parent);
  }

  SceneFrame frame;
  frame.time = checkpoint.time;
  frame.backend = {
      .kind = backend.kind,
      .name = backend.name,
      .device = backend.device,
      .device_index = backend.device_index,
      .native = backend.native,
  };
  frame.species_count = static_cast<std::uint32_t>(checkpoint.world.species_count);
  frame.cells.reserve(checkpoint.world.cells.size());
  for (auto& cell : checkpoint.world.cells) {
    const auto parent = parents.find(cell.id);
    frame.cells.push_back({
        .id = cell.id,
        .parent_id = parent == parents.end() ? std::nullopt : std::optional<CellId>(parent->second),
        .slot = cell.slot,
        .position = to_scene_vector(cell.position),
        .direction = to_scene_vector(cell.direction),
        .length = cell.length,
        .radius = cell.radius,
        .growth_rate = cell.growth_rate,
        .cell_type = cell.cell_type,
        .fixed = cell.fixed,
        .species = std::move(cell.species),
    });
  }
  for (const auto& plane : checkpoint.constraints.planes) {
    frame.constraints.planes.push_back({
        .id = plane.id,
        .point = to_scene_vector(plane.point),
        .inward_normal = to_scene_vector(plane.inward_normal),
    });
  }
  for (const auto& sphere : checkpoint.constraints.spheres) {
    frame.constraints.spheres.push_back({
        .id = sphere.id,
        .center = to_scene_vector(sphere.center),
        .radius = sphere.radius,
        .allowed_region = sphere.allowed_region,
    });
  }
  for (const auto& box : checkpoint.constraints.boxes) {
    frame.constraints.boxes.push_back({
        .id = box.id,
        .center = to_scene_vector(box.center),
        .half_extents = to_scene_vector(box.half_extents),
        .allowed_region = box.allowed_region,
    });
  }
  for (const auto& cylinder : checkpoint.constraints.cylinders) {
    frame.constraints.cylinders.push_back({
        .id = cylinder.id,
        .center = to_scene_vector(cylinder.center),
        .radius = cylinder.radius,
        .half_height = cylinder.half_height,
        .allowed_region = cylinder.allowed_region,
    });
  }
  if (checkpoint.signal_grid.has_value()) {
    const auto& spec = checkpoint.signal_grid->spec;
    frame.signal_grid = SceneSignalGrid{
        .signal_count = spec.signal_count,
        .shape = {spec.shape.x, spec.shape.y, spec.shape.z},
        .origin = to_scene_vector(spec.origin),
        .spacing = to_scene_vector(spec.spacing),
        .x_lower = to_scene_boundary(spec.x_lower),
        .x_upper = to_scene_boundary(spec.x_upper),
        .y_lower = to_scene_boundary(spec.y_lower),
        .y_upper = to_scene_boundary(spec.y_upper),
        .z_lower = to_scene_boundary(spec.z_lower),
        .z_upper = to_scene_boundary(spec.z_upper),
        .levels = std::move(checkpoint.signal_grid->levels),
    };
  }
  frame.channel_metadata =
      channel_metadata.resolved(simulation.species_count(), simulation.signal_count());
  if (matrix)
    for (const auto& [index, pool] : matrix->pools)
      frame.matrix.push_back(capture_matrix(simulation, *matrix, index, pool));
  frame.validate();
  if (velocity != nullptr) {
    *velocity = checkpoint.signal_grid ? std::move(checkpoint.signal_grid->spec.velocity_field)
                                       : std::nullopt;
  }
  return frame;
}

JsonValue scene_without_levels(const SceneFrame& frame) {
  frame.validate();
  return frame_json(frame, false);
}

std::string encode_scene(const SceneFrame& frame) {
  frame.validate();
  auto payload = frame_json(frame, true);
  auto digest = sha256_hex(canonical_json(payload));
  return pretty_json(JsonValue::object({
      {"format", name_json(scene_format)},
      {"version", JsonValue::integer(std::uint64_t{scene_format_version})},
      {"producer", detail::producer_json()},
      {"integrity", JsonValue::object({
                        {"algorithm", JsonValue::string("sha256")},
                        {"frame", JsonValue::string(std::move(digest))},
                    })},
      {"frame", std::move(payload)},
  }));
}

void save_scene(const std::filesystem::path& path, const SceneFrame& frame) {
  const auto encoded = encode_scene(frame);
  if (encoded.size() > max_scene_bytes) {
    throw SceneError("scene exceeds the " + std::to_string(max_scene_bytes) + "-byte limit");
  }
  try {
    write_file_atomically(path, encoded);
  } catch (const FileError& error) {
    throw SceneError("could not write scene " + path_text(path) + ": " + error.what());
  }
}

SceneFrame capture_scene(const Model& model) {
  return capture_scene(detail::ModelAccess::simulation(model), detail::channel_metadata(model),
                       nullptr, &detail::ModelAccess::matrix(model));
}

}  // namespace microsimulator
