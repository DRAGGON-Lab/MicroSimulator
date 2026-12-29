#pragma once

#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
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

// Each pole holds at most one group per adhesive material. Its spring runs from
// the end of the centerline to the mean anchor of the links. The cell is
// free to turn about that end.
struct Link {
  CellId cell{invalid_cell_id};
  // Minus one for the pole at the negative end of the cell's axis, one for
  // the pole at its positive end.
  std::int32_t pole{1};
  // Where the links hold the end of the cell's centerline.
  Vec3 point{};
  // The links the group stands for.
  std::uint32_t count{1};
  // What the group pulled with over the last contact step. It is zero until a
  // step has run, and a checkpoint does not hold it.
  float tension{0.0F};
  // Zero for basal adhesion, otherwise the one-based signal index.
  std::uint32_t material{};
};

// What holds two cells of a chain together: the tip at the positive end of
// `cell`'s axis to the tip at the negative end of `next`'s. Each tip is in at
// most one joint.
struct Joint {
  CellId cell{invalid_cell_id};
  CellId next{invalid_cell_id};
  // What the joint pulled or pushed with over the last contact step. It is
  // zero until a step has run, and a checkpoint does not hold it.
  float tension{0.0F};
};

struct WorldStateCheckpoint {
  std::size_t species_count{0};
  std::size_t property_count{0};
  CellId next_id{1};
  std::vector<CellSnapshot> cells;
  std::vector<LineageEntry> lineage;
  // Ordered by cell and then by pole.
  std::vector<Link> links;
  // Ordered by `cell`.
  std::vector<Joint> joints;

  void validate() const;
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

// How fast a cell of this length at rest lengthens while its biomass grows at
// `growth_rate`. The biomass is that of the centerline and both caps, and the
// radius keeps, so a sphere lengthens too.
[[nodiscard]] constexpr float elongation_rate(float growth_rate, float rest_length,
                                              float radius) noexcept {
  return growth_rate * (rest_length + (2.0F * radius));
}

namespace device {
struct float4;
}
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
  // Divides a cell into two daughters end to end. The first, at the parent's
  // lower end, takes `first_fraction` of the centerline the two new caps
  // leave, and the second takes the rest.
  std::pair<CellId, CellId> divide(CellId parent_id, float first_fraction = 0.5F,
                                   bool joined = false);
  // Lengthens every cell from its resting length, with nothing touching it.
  void advance_growth(float dt);
  void set_cell_geometry(Slot slot, Vec3 position, Vec3 direction, float length);
  void set_cell_geometry(CellId id, Vec3 position, Vec3 direction, float length);
  // Every cell's center with its length in w, and its axis with its radius in
  // w, by slot. The axes keep their bits, and the radii are not read.
  void set_geometry(std::span<const device::float4> centers, std::span<const device::float4> axes);
  // Names the ids, positions, directions, lengths, and radii that the cells
  // have now. Cells that have others never have the same number.
  [[nodiscard]] std::uint64_t geometry_revision() const noexcept;
  void set_cell_fixed(CellId id, bool fixed);
  void set_species(CellId id, std::span<const float> levels);
  void set_properties(CellId id, std::span<const float> values);
  void set_property(CellId id, std::size_t property, float value);
  void set_growth_rates(std::span<const float> growth_rates);
  // The length pressed out of each cell, by slot.
  void set_compressions(std::span<const float> compressions);
  [[nodiscard]] std::span<const float> compressions() const noexcept;
  void set_cell_type(CellId id, std::int32_t cell_type);
  [[nodiscard]] CellGeometryView geometry_state() const noexcept;
  [[nodiscard]] CellAttributeView cell_attributes() const noexcept;
  [[nodiscard]] SpeciesStateView species_state() noexcept;
  [[nodiscard]] ConstSpeciesStateView species_state() const noexcept;
  [[nodiscard]] PropertyStateView property_state() noexcept;
  [[nodiscard]] ConstPropertyStateView property_state() const noexcept;

  // The link groups of the world, ordered by cell and then by pole.
  [[nodiscard]] std::span<const Link> links() const noexcept;
  // Replaces the link groups. Each names a cell of the world and a pole, and
  // no two name the same pole of the same cell.
  void set_links(std::vector<Link> links);
  // Records what each group pulled with, in the order of `links()`.
  void set_link_tensions(std::span<const float> tensions);

  // The joints of the world's chains, ordered by `cell`.
  [[nodiscard]] std::span<const Joint> joints() const noexcept;
  // Replaces the joints. Each names two cells of the world, and no tip is in
  // two of them.
  void set_joints(std::vector<Joint> joints);

  // A slot is valid until cells are added, divided or removed.
  [[nodiscard]] Slot slot_for(CellId id) const;
  [[nodiscard]] CellSnapshot cell(CellId id) const;
  [[nodiscard]] std::vector<CellSnapshot> cells() const;
  [[nodiscard]] std::optional<CellId> lineage_parent(CellId id) const noexcept;
  [[nodiscard]] WorldStateCheckpoint checkpoint() const;

  void validate() const;

 private:
  friend class detail::SimulationStep;

  [[nodiscard]] CellId allocate_id();
  void append(CellId id, const CellInit& cell);
  void replace(Slot slot, CellId id, const CellInit& cell);

  CellId next_id_{1};
  std::uint64_t geometry_revision_;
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
  std::vector<Joint> joints_;
};

}  // namespace microsimulator
