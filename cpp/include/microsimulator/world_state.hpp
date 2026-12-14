#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

#include "microsimulator/types.hpp"

namespace microsimulator {

struct CellInit {
  Vec3 position{};
  Vec3 direction{1.0F, 0.0F, 0.0F};
  float length{3.5F};
  float radius{0.5F};
  float growth_rate{1.0F};
  std::int32_t cell_type{0};
  bool fixed{false};
  std::vector<float> species;
  // One value per cell property of the world, or empty for all zeros.
  std::vector<float> properties;
  // The length that the load along the cell's axis has pressed out of it:
  // its length at rest less its length. Zero is a cell at rest.
  float compression{0.0F};
};

struct CellSnapshot {
  CellId id{invalid_cell_id};
  Slot slot{invalid_slot};
  Vec3 position{};
  Vec3 direction{1.0F, 0.0F, 0.0F};
  float length{0.0F};
  float radius{0.0F};
  float growth_rate{0.0F};
  std::int32_t cell_type{0};
  bool fixed{false};
  std::vector<float> species;
  std::vector<float> properties;
  float compression{0.0F};
};

struct LineageEntry {
  CellId child{invalid_cell_id};
  CellId parent{invalid_cell_id};
};

struct LinkClock {
  float hazard{0};
  float threshold{0};
  std::uint64_t events{0};
};

// One equal-load spring per cell, pole and supporting surface. A dormant
// surface group preserves its waiting times while it carries no force.
struct Link {
  CellId cell{invalid_cell_id};
  // Minus one for the pole at the negative end of the cell's axis, one for
  // the pole at its positive end.
  std::int32_t pole{1};
  // Centroid of the binding positions of the links in this group.
  Vec3 point{};
  // The links the group stands for.
  std::uint32_t count{1};
  // What the group pulled with over the last contact step. It is zero until a
  // step has run, and a checkpoint does not hold it.
  float tension{0.0F};
  // Zero denotes an explicit anchor without a recruiting surface.
  std::uint64_t surface{0};
  // Interior box: -x,+x,-y,+y,-z,+z. Interior cylinder: barrel,-z,+z.
  // All other surfaces and isolated tethers have face zero.
  std::uint32_t face{0};
  LinkClock binding{};
  LinkClock release{};
  // The anchor is point + point_residual. Keep the low part when the
  // spacing of world coordinates exceeds a link's breaking extension.
  Vec3 point_residual{};

  [[nodiscard]] auto key() const noexcept {
    return std::tuple{cell, pole, surface, face};
  }
};

struct WorldStateCheckpoint {
  std::size_t species_count{0};
  std::size_t property_count{0};
  CellId next_id{1};
  std::vector<CellSnapshot> cells;
  std::vector<LineageEntry> lineage;
  // Ordered by cell, pole, surface and face.
  std::vector<Link> links;

  void validate() const;
};

struct GrowthStateView {
  std::span<float> lengths;
  std::span<const float> growth_rates;
};

struct CellGeometryView {
  std::span<const CellId> ids;
  std::span<const float> position_x;
  std::span<const float> position_y;
  std::span<const float> position_z;
  std::span<const float> direction_x;
  std::span<const float> direction_y;
  std::span<const float> direction_z;
  std::span<const float> lengths;
  std::span<const float> radii;

  [[nodiscard]] std::size_t size() const noexcept {
    return ids.size();
  }
};

struct CellAttributeView {
  std::span<const float> growth_rates;
  std::span<const std::int32_t> cell_types;
  std::span<const std::uint8_t> fixed;
};

struct SpeciesStateView {
  std::span<float> levels;
  std::size_t cell_count{0};
  std::size_t species_count{0};
};

struct ConstSpeciesStateView {
  std::span<const float> levels;
  std::size_t cell_count{0};
  std::size_t species_count{0};
};

// Cell properties: per-cell values a model keeps beside the species. A
// daughter inherits its parent's, and neither growth nor a rate plan changes
// them. Values are stored cell by cell.
struct PropertyStateView {
  std::span<float> values;
  std::size_t cell_count{0};
  std::size_t property_count{0};
};

struct ConstPropertyStateView {
  std::span<const float> values;
  std::size_t cell_count{0};
  std::size_t property_count{0};
};

namespace detail {
class SimulationStep;
}

class WorldState {
 public:
  explicit WorldState(std::size_t reserved_capacity = 0, std::size_t species_count = 0,
                      std::size_t property_count = 0);
  explicit WorldState(const WorldStateCheckpoint& checkpoint);

  [[nodiscard]] std::size_t size() const noexcept;
  [[nodiscard]] bool empty() const noexcept;
  [[nodiscard]] bool contains(CellId id) const noexcept;
  [[nodiscard]] std::size_t species_count() const noexcept;
  [[nodiscard]] std::size_t property_count() const noexcept;

  CellId add_cell(const CellInit& cell);
  void remove_cell(CellId id);
  std::pair<CellId, CellId> divide(CellId parent_id, float first_fraction);
  std::pair<CellId, CellId> divide_equal(CellId parent_id);
  void advance_growth(float dt);
  void set_cell_geometry(Slot slot, Vec3 position, Vec3 direction, float length);
  void set_cell_geometry(CellId id, Vec3 position, Vec3 direction, float length);
  void set_cell_attributes(CellId id, float growth_rate, std::int32_t cell_type);
  void set_cell_fixed(CellId id, bool fixed);
  void set_species(CellId id, std::span<const float> levels);
  void set_properties(CellId id, std::span<const float> values);
  void set_property(CellId id, std::size_t property, float value);
  void set_growth_rates(std::span<const float> growth_rates);
  // The length pressed out of each cell, by slot.
  void set_compressions(std::span<const float> compressions);
  [[nodiscard]] std::span<const float> compressions() const noexcept;
  void set_cell_type(CellId id, std::int32_t cell_type);
  [[nodiscard]] GrowthStateView growth_state() noexcept;
  [[nodiscard]] CellGeometryView geometry_state() const noexcept;
  [[nodiscard]] CellAttributeView cell_attributes() const noexcept;
  [[nodiscard]] SpeciesStateView species_state() noexcept;
  [[nodiscard]] ConstSpeciesStateView species_state() const noexcept;
  [[nodiscard]] PropertyStateView property_state() noexcept;
  [[nodiscard]] ConstPropertyStateView property_state() const noexcept;

  // The link groups of the world, ordered by cell and then by pole.
  [[nodiscard]] std::span<const Link> links() const noexcept;
  // Replaces the link groups. Each names a cell of the world and a pole, and
  // no two name the same pole, surface and face of the same cell.
  void set_links(std::vector<Link> links);
  float material_length(std::size_t slot) const noexcept {
    return length_[slot] + compression_[slot];
  }

  [[nodiscard]] Vec3 direction(CellId id) const;
  [[nodiscard]] CellSnapshot cell(CellId id) const;
  [[nodiscard]] std::vector<CellSnapshot> cells() const;
  [[nodiscard]] std::optional<CellId> lineage_parent(CellId id) const noexcept;
  [[nodiscard]] WorldStateCheckpoint checkpoint() const;

  void validate() const;

 private:
  friend class detail::SimulationStep;

  [[nodiscard]] CellId allocate_id();
  [[nodiscard]] Slot slot_for(CellId id) const;
  void append(CellId id, const CellInit& cell);
  void replace(Slot slot, CellId id, const CellInit& cell);

  CellId next_id_{1};
  std::size_t species_count_{0};
  std::size_t property_count_{0};
  std::vector<CellId> ids_;
  std::vector<float> position_x_;
  std::vector<float> position_y_;
  std::vector<float> position_z_;
  std::vector<float> direction_x_;
  std::vector<float> direction_y_;
  std::vector<float> direction_z_;
  std::vector<float> length_;
  std::vector<float> radius_;
  std::vector<float> compression_;
  std::vector<float> growth_rate_;
  std::vector<std::int32_t> cell_type_;
  std::vector<std::uint8_t> fixed_;
  std::vector<float> species_;
  std::vector<float> properties_;
  std::unordered_map<CellId, Slot> id_to_slot_;
  std::unordered_map<CellId, CellId> lineage_;
  std::vector<Link> links_;
};

}  // namespace microsimulator
