#include "microsimulator/world_state.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_set>

#include "core/device_types.hpp"
#include "core/revision.hpp"

namespace microsimulator {
namespace {

void validate_cell(const CellInit& cell, std::size_t species_count, std::size_t property_count) {
  const std::array values{
      cell.position.x,  cell.position.y, cell.position.z, cell.direction.x, cell.direction.y,
      cell.direction.z, cell.length,     cell.radius,     cell.growth_rate,
  };
  if (!std::ranges::all_of(values, [](float value) { return std::isfinite(value); })) {
    throw std::invalid_argument("cell fields must be finite");
  }
  if (cell.length < 0.0F) {
    throw std::invalid_argument("cell length must be non-negative");
  }
  if (cell.radius <= 0.0F) {
    throw std::invalid_argument("cell radius must be positive");
  }
  if (!std::isfinite(cell.compression) || cell.compression < 0.0F) {
    throw std::invalid_argument("cell compression must be finite and non-negative");
  }
  static_cast<void>(normalized(cell.direction));
  if (!cell.species.empty() && cell.species.size() != species_count) {
    throw std::invalid_argument("cell species count does not match the world state");
  }
  if (!std::ranges::all_of(cell.species, [](float value) { return std::isfinite(value); })) {
    throw std::invalid_argument("cell species levels must be finite");
  }
  if (!cell.properties.empty() && cell.properties.size() != property_count) {
    throw std::invalid_argument("cell property count does not match the world state");
  }
  if (!std::ranges::all_of(cell.properties, [](float value) { return std::isfinite(value); })) {
    throw std::invalid_argument("cell properties must be finite");
  }
}

// Writes one cell's values over its row of a cell-major table, zeros when
// the cell states none.
void write_row(std::vector<float>& table, std::size_t index, std::size_t width,
               const std::vector<float>& values) {
  const auto begin = table.begin() + static_cast<std::ptrdiff_t>(index * width);
  if (values.empty()) {
    std::fill_n(begin, width, 0.0F);
  } else {
    std::copy(values.begin(), values.end(), begin);
  }
}

[[nodiscard]] std::vector<float> read_row(const std::vector<float>& table, std::size_t index,
                                          std::size_t width) {
  const auto begin = table.begin() + static_cast<std::ptrdiff_t>(index * width);
  return {begin, begin + static_cast<std::ptrdiff_t>(width)};
}

}  // namespace

WorldState::WorldState(std::size_t reserved_capacity, std::size_t species_count,
                       std::size_t property_count)
    : geometry_revision_(detail::next_revision()),
      species_count_(species_count),
      property_count_(property_count) {
  if (species_count != 0 &&
      reserved_capacity > std::numeric_limits<std::size_t>::max() / species_count) {
    throw std::overflow_error("reserved species storage size overflow");
  }
  if (property_count != 0 &&
      reserved_capacity > std::numeric_limits<std::size_t>::max() / property_count) {
    throw std::overflow_error("reserved property storage size overflow");
  }
  ids_.reserve(reserved_capacity);
  position_x_.reserve(reserved_capacity);
  position_y_.reserve(reserved_capacity);
  position_z_.reserve(reserved_capacity);
  direction_x_.reserve(reserved_capacity);
  direction_y_.reserve(reserved_capacity);
  direction_z_.reserve(reserved_capacity);
  length_.reserve(reserved_capacity);
  radius_.reserve(reserved_capacity);
  compression_.reserve(reserved_capacity);
  growth_rate_.reserve(reserved_capacity);
  cell_type_.reserve(reserved_capacity);
  fixed_.reserve(reserved_capacity);
  species_.reserve(reserved_capacity * species_count);
  properties_.reserve(reserved_capacity * property_count);
  id_to_slot_.reserve(reserved_capacity);
  lineage_.reserve(reserved_capacity);
}

namespace {

// Orders link groups by cell and then by pole, and checks each against the
// cells `holds` says are in the world.
template <typename Holds>
void order_links(std::vector<Link>& links, Holds&& holds) {
  std::ranges::sort(links, [](const Link& left, const Link& right) {
    return std::tie(left.cell, left.pole, left.material) <
           std::tie(right.cell, right.pole, right.material);
  });
  for (std::size_t index = 0; index < links.size(); ++index) {
    const auto& link = links[index];
    if (!holds(link.cell)) {
      throw std::invalid_argument("a link names a cell that is not in the world");
    }
    if (link.pole != -1 && link.pole != 1) {
      throw std::invalid_argument("a link's pole must be minus one or one");
    }
    if (!std::isfinite(link.point.x) || !std::isfinite(link.point.y) ||
        !std::isfinite(link.point.z) || !std::isfinite(link.tension)) {
      throw std::invalid_argument("a link's point and tension must be finite");
    }
    if (link.count == 0) {
      throw std::invalid_argument("a link group holds at least one link");
    }
    if (index != 0 && links[index - 1].cell == link.cell && links[index - 1].pole == link.pole &&
        links[index - 1].material == link.material) {
      throw std::invalid_argument("a pole of a cell holds at most one link group");
    }
  }
}

// Orders joints by the cell whose upper tip they hold, and checks each
// against the cells `holds` says are in the world.
template <typename Holds>
void order_joints(std::vector<Joint>& joints, Holds&& holds) {
  std::ranges::sort(joints, {}, &Joint::cell);
  std::unordered_set<CellId> joined;
  for (std::size_t index = 0; index < joints.size(); ++index) {
    const auto& joint = joints[index];
    if (!holds(joint.cell) || !holds(joint.next)) {
      throw std::invalid_argument("a joint names a cell that is not in the world");
    }
    if (joint.cell == joint.next) {
      throw std::invalid_argument("a joint holds two cells together");
    }
    if (!std::isfinite(joint.tension)) {
      throw std::invalid_argument("a joint's tension must be finite");
    }
    if ((index != 0 && joints[index - 1].cell == joint.cell) || !joined.insert(joint.next).second) {
      throw std::invalid_argument("a tip of a cell is in at most one joint");
    }
  }
}

}  // namespace

void WorldStateCheckpoint::validate() const {
  if (next_id == invalid_cell_id) {
    throw std::invalid_argument("checkpoint next cell identifier is invalid");
  }
  if (cells.size() > static_cast<std::size_t>(invalid_slot)) {
    throw std::overflow_error("checkpoint exceeds the cell slot space");
  }
  if (species_count != 0 &&
      cells.size() > std::numeric_limits<std::size_t>::max() / species_count) {
    throw std::overflow_error("checkpoint species storage size overflow");
  }
  if (property_count != 0 &&
      cells.size() > std::numeric_limits<std::size_t>::max() / property_count) {
    throw std::overflow_error("checkpoint property storage size overflow");
  }

  std::unordered_set<CellId> active_ids;
  active_ids.reserve(cells.size());
  for (std::size_t index = 0; index < cells.size(); ++index) {
    const auto& cell = cells[index];
    if (cell.slot != static_cast<Slot>(index)) {
      throw std::invalid_argument("checkpoint cell slots are not compact and ordered");
    }
    if (cell.id == invalid_cell_id || cell.id >= next_id) {
      throw std::invalid_argument("checkpoint cell identifier is outside the allocated range");
    }
    if (!active_ids.insert(cell.id).second) {
      throw std::invalid_argument("checkpoint contains a duplicate active cell identifier");
    }
    if (cell.species.size() != species_count) {
      throw std::invalid_argument("checkpoint cell species count does not match the world");
    }
    if (cell.properties.size() != property_count) {
      throw std::invalid_argument("checkpoint cell property count does not match the world");
    }
    validate_cell(
        {
            .position = cell.position,
            .direction = cell.direction,
            .length = cell.length,
            .radius = cell.radius,
            .growth_rate = cell.growth_rate,
            .cell_type = cell.cell_type,
            .fixed = cell.fixed,
            .species = cell.species,
            .properties = cell.properties,
            .compression = cell.compression,
        },
        species_count, property_count);
    if (std::abs(norm(cell.direction) - 1.0F) > 1.0e-5F) {
      throw std::invalid_argument("checkpoint cell direction is not normalized");
    }
  }

  std::unordered_set<CellId> lineage_children;
  lineage_children.reserve(lineage.size());
  for (const auto& entry : lineage) {
    if (entry.child == invalid_cell_id || entry.parent == invalid_cell_id ||
        entry.parent >= entry.child || entry.child >= next_id) {
      throw std::invalid_argument("checkpoint lineage violates monotonic cell identity");
    }
    if (!lineage_children.insert(entry.child).second) {
      throw std::invalid_argument("checkpoint contains a duplicate lineage child");
    }
  }

  auto ordered = links;
  order_links(ordered, [&](CellId id) { return active_ids.contains(id); });
  for (std::size_t index = 0; index < links.size(); ++index) {
    if (links[index].cell != ordered[index].cell || links[index].pole != ordered[index].pole ||
        links[index].material != ordered[index].material) {
      throw std::invalid_argument("checkpoint links are not ordered by cell and pole");
    }
  }
  auto chained = joints;
  order_joints(chained, [&](CellId id) { return active_ids.contains(id); });
  if (!std::ranges::equal(joints, chained, {}, &Joint::cell, &Joint::cell)) {
    throw std::invalid_argument("checkpoint joints are not ordered by cell");
  }
}

WorldState::WorldState(const WorldStateCheckpoint& checkpoint)
    : WorldState(checkpoint.cells.size(), checkpoint.species_count, checkpoint.property_count) {
  checkpoint.validate();
  next_id_ = checkpoint.next_id;
  for (const auto& cell : checkpoint.cells) {
    ids_.push_back(cell.id);
    position_x_.push_back(cell.position.x);
    position_y_.push_back(cell.position.y);
    position_z_.push_back(cell.position.z);
    direction_x_.push_back(cell.direction.x);
    direction_y_.push_back(cell.direction.y);
    direction_z_.push_back(cell.direction.z);
    length_.push_back(cell.length);
    radius_.push_back(cell.radius);
    compression_.push_back(cell.compression);
    growth_rate_.push_back(cell.growth_rate);
    cell_type_.push_back(cell.cell_type);
    fixed_.push_back(static_cast<std::uint8_t>(cell.fixed));
    species_.insert(species_.end(), cell.species.begin(), cell.species.end());
    properties_.insert(properties_.end(), cell.properties.begin(), cell.properties.end());
    id_to_slot_.emplace(cell.id, cell.slot);
  }
  for (const auto& entry : checkpoint.lineage) {
    lineage_.emplace(entry.child, entry.parent);
  }
  links_ = checkpoint.links;
  for (auto& link : links_) {
    link.tension = 0.0F;
  }
  joints_ = checkpoint.joints;
  for (auto& joint : joints_) {
    joint.tension = 0.0F;
  }
  validate();
}

std::span<const Link> WorldState::links() const noexcept {
  return links_;
}

void WorldState::set_links(std::vector<Link> links) {
  order_links(links, [&](CellId id) { return contains(id); });
  links_ = std::move(links);
}

void WorldState::set_link_tensions(std::span<const float> tensions) {
  if (tensions.size() != links_.size()) {
    throw std::invalid_argument("link tensions must hold one value per link group");
  }
  for (std::size_t index = 0; index < links_.size(); ++index) {
    links_[index].tension = tensions[index];
  }
}

std::span<const Joint> WorldState::joints() const noexcept {
  return joints_;
}

void WorldState::set_joints(std::vector<Joint> joints) {
  order_joints(joints, [&](CellId id) { return contains(id); });
  joints_ = std::move(joints);
}

std::size_t WorldState::size() const noexcept {
  return ids_.size();
}

bool WorldState::empty() const noexcept {
  return ids_.empty();
}

bool WorldState::contains(CellId id) const noexcept {
  return id_to_slot_.contains(id);
}

std::size_t WorldState::species_count() const noexcept {
  return species_count_;
}

std::size_t WorldState::property_count() const noexcept {
  return property_count_;
}

CellId WorldState::allocate_id() {
  if (next_id_ == invalid_cell_id || next_id_ == std::numeric_limits<CellId>::max()) {
    throw std::overflow_error("cell identifier space exhausted");
  }
  return next_id_++;
}

Slot WorldState::slot_for(CellId id) const {
  const auto found = id_to_slot_.find(id);
  if (found == id_to_slot_.end()) {
    throw std::out_of_range("unknown cell id " + std::to_string(id));
  }
  return found->second;
}

void WorldState::append(CellId id, const CellInit& cell) {
  validate_cell(cell, species_count_, property_count_);
  if (ids_.size() >= static_cast<std::size_t>(invalid_slot)) {
    throw std::overflow_error("cell slot space exhausted");
  }
  const auto direction = normalized(cell.direction);
  const auto slot = static_cast<Slot>(ids_.size());
  geometry_revision_ = detail::next_revision();
  ids_.push_back(id);
  position_x_.push_back(cell.position.x);
  position_y_.push_back(cell.position.y);
  position_z_.push_back(cell.position.z);
  direction_x_.push_back(direction.x);
  direction_y_.push_back(direction.y);
  direction_z_.push_back(direction.z);
  length_.push_back(cell.length);
  radius_.push_back(cell.radius);
  compression_.push_back(cell.compression);
  growth_rate_.push_back(cell.growth_rate);
  cell_type_.push_back(cell.cell_type);
  fixed_.push_back(static_cast<std::uint8_t>(cell.fixed));
  species_.resize(ids_.size() * species_count_);
  write_row(species_, slot, species_count_, cell.species);
  properties_.resize(ids_.size() * property_count_);
  write_row(properties_, slot, property_count_, cell.properties);
  id_to_slot_.emplace(id, slot);
}

void WorldState::replace(Slot slot, CellId id, const CellInit& cell) {
  validate_cell(cell, species_count_, property_count_);
  const auto index = static_cast<std::size_t>(slot);
  if (index >= size()) {
    throw std::out_of_range("cell slot is out of range");
  }
  const auto direction = normalized(cell.direction);
  geometry_revision_ = detail::next_revision();
  ids_[index] = id;
  position_x_[index] = cell.position.x;
  position_y_[index] = cell.position.y;
  position_z_[index] = cell.position.z;
  direction_x_[index] = direction.x;
  direction_y_[index] = direction.y;
  direction_z_[index] = direction.z;
  length_[index] = cell.length;
  radius_[index] = cell.radius;
  compression_[index] = cell.compression;
  growth_rate_[index] = cell.growth_rate;
  cell_type_[index] = cell.cell_type;
  fixed_[index] = static_cast<std::uint8_t>(cell.fixed);
  write_row(species_, index, species_count_, cell.species);
  write_row(properties_, index, property_count_, cell.properties);
  id_to_slot_[id] = slot;
}

CellId WorldState::add_cell(const CellInit& cell) {
  const auto id = allocate_id();
  append(id, cell);
  return id;
}

std::pair<CellId, CellId> WorldState::divide(CellId parent_id, float first_fraction, bool joined) {
  if (!(first_fraction > 0.0F && first_fraction < 1.0F)) {
    throw std::invalid_argument("first daughter fraction must lie between zero and one");
  }
  const auto parent = cell(parent_id);
  const auto available_length = parent.length - (2.0F * parent.radius);
  if (!(available_length >= 0.0F)) {
    throw std::domain_error("parent is too short to divide into valid daughters");
  }

  const auto first_length = available_length * first_fraction;
  const auto second_length = available_length - first_length;
  const auto first_offset = parent.direction * ((parent.length - first_length) * 0.5F);
  const auto second_offset = parent.direction * ((parent.length - second_length) * 0.5F);
  CellInit first_daughter{
      .position = parent.position - first_offset,
      .direction = parent.direction,
      .length = first_length,
      .radius = parent.radius,
      .growth_rate = parent.growth_rate,
      .cell_type = parent.cell_type,
      .fixed = parent.fixed,
      .species = parent.species,
      .properties = parent.properties,
      // Each daughter takes its share of what the load pressed out of the
      // parent.
      .compression = parent.compression * first_fraction,
  };

  const auto first_id = allocate_id();
  const auto second_id = allocate_id();
  const auto parent_slot = parent.slot;

  id_to_slot_.erase(parent_id);
  replace(parent_slot, first_id, first_daughter);
  auto second_daughter = first_daughter;
  second_daughter.position = parent.position + second_offset;
  second_daughter.length = second_length;
  second_daughter.compression = parent.compression - first_daughter.compression;
  append(second_id, second_daughter);
  lineage_[first_id] = parent_id;
  lineage_[second_id] = parent_id;
  // Each daughter keeps the links of the parent's pole that became its own.
  // The poles the division made hold none.
  auto moved = false;
  for (auto& link : links_) {
    if (link.cell == parent_id) {
      link.cell = link.pole < 0 ? first_id : second_id;
      moved = true;
    }
  }
  if (moved) {
    order_links(links_, [&](CellId id) { return contains(id); });
  }
  // The lower tip of the parent is its first daughter's and the upper tip its
  // second's, so the joints to the cells before and after go to them.
  moved = joined;
  for (auto& joint : joints_) {
    if (joint.next == parent_id) {
      joint.next = first_id;
    }
    if (joint.cell == parent_id) {
      joint.cell = second_id;
      moved = true;
    }
  }
  if (joined) {
    joints_.push_back({.cell = first_id, .next = second_id});
  }
  if (moved) {
    std::ranges::sort(joints_, {}, &Joint::cell);
  }
  return {first_id, second_id};
}

void WorldState::remove_cell(CellId id) {
  const auto slot = slot_for(id);
  geometry_revision_ = detail::next_revision();
  std::erase_if(links_, [id](const Link& link) { return link.cell == id; });
  std::erase_if(joints_, [id](const Joint& joint) { return joint.cell == id || joint.next == id; });
  const auto last = ids_.size() - 1;
  if (slot != last) {
    ids_[slot] = ids_[last];
    position_x_[slot] = position_x_[last];
    position_y_[slot] = position_y_[last];
    position_z_[slot] = position_z_[last];
    direction_x_[slot] = direction_x_[last];
    direction_y_[slot] = direction_y_[last];
    direction_z_[slot] = direction_z_[last];
    length_[slot] = length_[last];
    radius_[slot] = radius_[last];
    compression_[slot] = compression_[last];
    growth_rate_[slot] = growth_rate_[last];
    cell_type_[slot] = cell_type_[last];
    fixed_[slot] = fixed_[last];
    for (std::size_t index = 0; index < species_count_; ++index) {
      species_[(slot * species_count_) + index] = species_[(last * species_count_) + index];
    }
    for (std::size_t index = 0; index < property_count_; ++index) {
      properties_[(slot * property_count_) + index] = properties_[(last * property_count_) + index];
    }
    id_to_slot_[ids_[slot]] = static_cast<Slot>(slot);
  }
  ids_.pop_back();
  position_x_.pop_back();
  position_y_.pop_back();
  position_z_.pop_back();
  direction_x_.pop_back();
  direction_y_.pop_back();
  direction_z_.pop_back();
  length_.pop_back();
  radius_.pop_back();
  compression_.pop_back();
  growth_rate_.pop_back();
  cell_type_.pop_back();
  fixed_.pop_back();
  species_.resize(ids_.size() * species_count_);
  properties_.resize(ids_.size() * property_count_);
  id_to_slot_.erase(id);
}

void WorldState::advance_growth(float dt) {
  if (!std::isfinite(dt) || dt < 0.0F) {
    throw std::invalid_argument("time step must be finite and non-negative");
  }
  if (dt == 0.0F) {
    return;
  }
  const auto grown = [&](std::size_t index) {
    const auto rest = length_[index] + compression_[index];
    return rest + (elongation_rate(growth_rate_[index], rest, radius_[index]) * dt);
  };
  for (std::size_t index = 0; index < size(); ++index) {
    const auto candidate = grown(index);
    if (!std::isfinite(candidate) || candidate < 0.0F) {
      throw std::runtime_error("growth produced a non-finite or negative cell length");
    }
  }
  geometry_revision_ = detail::next_revision();
  for (std::size_t index = 0; index < size(); ++index) {
    length_[index] = grown(index);
    compression_[index] = 0.0F;
  }
}

void WorldState::set_compressions(std::span<const float> compressions) {
  if (compressions.size() != size()) {
    throw std::invalid_argument("compressions must hold one value per cell");
  }
  for (const auto value : compressions) {
    if (!std::isfinite(value) || value < 0.0F) {
      throw std::invalid_argument("cell compression must be finite and non-negative");
    }
  }
  std::ranges::copy(compressions, compression_.begin());
}

std::span<const float> WorldState::compressions() const noexcept {
  return compression_;
}

void WorldState::set_cell_geometry(Slot slot, Vec3 position, Vec3 direction, float length) {
  const auto index = static_cast<std::size_t>(slot);
  if (index >= size()) {
    throw std::out_of_range("cell geometry slot is out of range");
  }
  const CellInit candidate{
      .position = position,
      .direction = direction,
      .length = length,
      .radius = radius_[index],
      .growth_rate = growth_rate_[index],
      .cell_type = cell_type_[index],
      .fixed = fixed_[index] != 0,
      .species = {},
      .properties = {},
      .compression = compression_[index],
  };
  validate_cell(candidate, species_count_, property_count_);
  const auto unit_direction = normalized(direction);
  geometry_revision_ = detail::next_revision();
  position_x_[index] = position.x;
  position_y_[index] = position.y;
  position_z_[index] = position.z;
  direction_x_[index] = unit_direction.x;
  direction_y_[index] = unit_direction.y;
  direction_z_[index] = unit_direction.z;
  length_[index] = length;
}

void WorldState::set_cell_geometry(CellId id, Vec3 position, Vec3 direction, float length) {
  set_cell_geometry(slot_for(id), position, direction, length);
}

void WorldState::set_geometry(std::span<const device::float4> centers,
                              std::span<const device::float4> axes) {
  const auto count = size();
  if (centers.size() != count || axes.size() != count) {
    throw std::invalid_argument("cell geometry must hold one center and one axis per cell");
  }
  auto valid = true;
  for (std::size_t index = 0; index < count; ++index) {
    const auto& center = centers[index];
    const auto& axis = axes[index];
    valid &= std::isfinite(center.x) && std::isfinite(center.y) && std::isfinite(center.z) &&
             std::isfinite(center.w) && center.w >= 0.0F &&
             std::abs(norm({axis.x, axis.y, axis.z}) - 1.0F) <= 1.0e-5F;
  }
  if (!valid) {
    throw std::invalid_argument(
        "cell geometry must be finite, with unit axes and no negative length");
  }
  geometry_revision_ = detail::next_revision();
  for (std::size_t index = 0; index < count; ++index) {
    position_x_[index] = centers[index].x;
    position_y_[index] = centers[index].y;
    position_z_[index] = centers[index].z;
    length_[index] = centers[index].w;
    direction_x_[index] = axes[index].x;
    direction_y_[index] = axes[index].y;
    direction_z_[index] = axes[index].z;
  }
}

std::uint64_t WorldState::geometry_revision() const noexcept {
  return geometry_revision_;
}

void WorldState::set_cell_fixed(CellId id, bool fixed) {
  fixed_[static_cast<std::size_t>(slot_for(id))] = static_cast<std::uint8_t>(fixed);
}

void WorldState::set_species(CellId id, std::span<const float> levels) {
  if (levels.size() != species_count_) {
    throw std::invalid_argument("cell species count does not match the world state");
  }
  if (!std::ranges::all_of(levels, [](float value) { return std::isfinite(value); })) {
    throw std::invalid_argument("cell species levels must be finite");
  }
  const auto offset = static_cast<std::size_t>(slot_for(id)) * species_count_;
  std::copy(levels.begin(), levels.end(), species_.begin() + static_cast<std::ptrdiff_t>(offset));
}

void WorldState::set_properties(CellId id, std::span<const float> values) {
  if (values.size() != property_count_) {
    throw std::invalid_argument("cell property count does not match the world state");
  }
  if (!std::ranges::all_of(values, [](float value) { return std::isfinite(value); })) {
    throw std::invalid_argument("cell properties must be finite");
  }
  const auto offset = static_cast<std::size_t>(slot_for(id)) * property_count_;
  std::copy(values.begin(), values.end(),
            properties_.begin() + static_cast<std::ptrdiff_t>(offset));
}

void WorldState::set_property(CellId id, std::size_t property, float value) {
  if (property >= property_count_) {
    throw std::out_of_range("cell property index is out of range");
  }
  if (!std::isfinite(value)) {
    throw std::invalid_argument("cell properties must be finite");
  }
  properties_[(static_cast<std::size_t>(slot_for(id)) * property_count_) + property] = value;
}

void WorldState::set_growth_rates(std::span<const float> growth_rates) {
  if (growth_rates.size() != size()) {
    throw std::invalid_argument("growth rates must hold one value per cell");
  }
  if (!std::ranges::all_of(growth_rates, [](float value) { return std::isfinite(value); })) {
    throw std::invalid_argument("cell growth rate must be finite");
  }
  std::ranges::copy(growth_rates, growth_rate_.begin());
}

void WorldState::set_cell_type(CellId id, std::int32_t cell_type) {
  cell_type_[static_cast<std::size_t>(slot_for(id))] = cell_type;
}

CellGeometryView WorldState::geometry_state() const noexcept {
  return {
      .ids = ids_,
      .position_x = position_x_,
      .position_y = position_y_,
      .position_z = position_z_,
      .direction_x = direction_x_,
      .direction_y = direction_y_,
      .direction_z = direction_z_,
      .lengths = length_,
      .radii = radius_,
  };
}

CellAttributeView WorldState::cell_attributes() const noexcept {
  return {
      .growth_rates = growth_rate_,
      .cell_types = cell_type_,
      .fixed = fixed_,
  };
}

SpeciesStateView WorldState::species_state() noexcept {
  return {
      .levels = species_,
      .cell_count = size(),
      .species_count = species_count_,
  };
}

ConstSpeciesStateView WorldState::species_state() const noexcept {
  return {
      .levels = species_,
      .cell_count = size(),
      .species_count = species_count_,
  };
}

PropertyStateView WorldState::property_state() noexcept {
  return {
      .values = properties_,
      .cell_count = size(),
      .property_count = property_count_,
  };
}

ConstPropertyStateView WorldState::property_state() const noexcept {
  return {
      .values = properties_,
      .cell_count = size(),
      .property_count = property_count_,
  };
}

CellSnapshot WorldState::cell(CellId id) const {
  const auto slot = slot_for(id);
  const auto index = static_cast<std::size_t>(slot);
  return {
      .id = ids_[index],
      .slot = slot,
      .position = {position_x_[index], position_y_[index], position_z_[index]},
      .direction = {direction_x_[index], direction_y_[index], direction_z_[index]},
      .length = length_[index],
      .radius = radius_[index],
      .growth_rate = growth_rate_[index],
      .cell_type = cell_type_[index],
      .fixed = fixed_[index] != 0,
      .species = read_row(species_, index, species_count_),
      .properties = read_row(properties_, index, property_count_),
      .compression = compression_[index],
  };
}

std::vector<CellSnapshot> WorldState::cells() const {
  std::vector<CellSnapshot> result;
  result.reserve(size());
  for (const auto id : ids_) {
    result.push_back(cell(id));
  }
  return result;
}

std::optional<CellId> WorldState::lineage_parent(CellId id) const noexcept {
  const auto found = lineage_.find(id);
  if (found == lineage_.end()) {
    return std::nullopt;
  }
  return found->second;
}

WorldStateCheckpoint WorldState::checkpoint() const {
  validate();
  WorldStateCheckpoint result{
      .species_count = species_count_,
      .property_count = property_count_,
      .next_id = next_id_,
      .cells = cells(),
      .lineage = {},
      .links = links_,
      .joints = joints_,
  };
  for (auto& link : result.links) {
    link.tension = 0.0F;
  }
  for (auto& joint : result.joints) {
    joint.tension = 0.0F;
  }
  result.lineage.reserve(lineage_.size());
  for (const auto& [child, parent] : lineage_) {
    result.lineage.push_back({.child = child, .parent = parent});
  }
  std::ranges::sort(result.lineage, {}, &LineageEntry::child);
  result.validate();
  return result;
}

void WorldState::validate() const {
  const auto expected = ids_.size();
  const std::array sizes{
      position_x_.size(),  position_y_.size(),  position_z_.size(), direction_x_.size(),
      direction_y_.size(), direction_z_.size(), length_.size(),     radius_.size(),
      growth_rate_.size(), cell_type_.size(),   fixed_.size(),      compression_.size(),
  };
  if (!std::ranges::all_of(sizes, [expected](std::size_t size) { return size == expected; })) {
    throw std::logic_error("world state arrays have inconsistent lengths");
  }
  if (id_to_slot_.size() != expected) {
    throw std::logic_error("cell id index has the wrong size");
  }
  if (species_count_ != 0 && expected > std::numeric_limits<std::size_t>::max() / species_count_) {
    throw std::logic_error("world species storage size overflow");
  }
  if (species_.size() != expected * species_count_) {
    throw std::logic_error("world species storage has the wrong size");
  }
  if (!std::ranges::all_of(species_, [](float value) { return std::isfinite(value); })) {
    throw std::logic_error("world species levels must be finite");
  }
  if (property_count_ != 0 &&
      expected > std::numeric_limits<std::size_t>::max() / property_count_) {
    throw std::logic_error("world property storage size overflow");
  }
  if (properties_.size() != expected * property_count_) {
    throw std::logic_error("world property storage has the wrong size");
  }
  if (!std::ranges::all_of(properties_, [](float value) { return std::isfinite(value); })) {
    throw std::logic_error("world properties must be finite");
  }
  if (next_id_ == invalid_cell_id) {
    throw std::logic_error("world next cell identifier is invalid");
  }
  for (std::size_t index = 0; index < expected; ++index) {
    const auto id = ids_[index];
    if (id == invalid_cell_id) {
      throw std::logic_error("active cell has an invalid identifier");
    }
    if (id >= next_id_) {
      throw std::logic_error("active cell identifier is outside the allocated range");
    }
    const auto found = id_to_slot_.find(id);
    if (found == id_to_slot_.end() || found->second != static_cast<Slot>(index)) {
      throw std::logic_error("cell id and slot index disagree");
    }
    const CellInit value{
        .position = {position_x_[index], position_y_[index], position_z_[index]},
        .direction = {direction_x_[index], direction_y_[index], direction_z_[index]},
        .length = length_[index],
        .radius = radius_[index],
        .growth_rate = growth_rate_[index],
        .cell_type = cell_type_[index],
        .fixed = fixed_[index] != 0,
        .species = {},
        .properties = {},
        .compression = compression_[index],
    };
    validate_cell(value, species_count_, property_count_);
    if (std::abs(norm(value.direction) - 1.0F) > 1.0e-5F) {
      throw std::logic_error("cell direction is not normalized");
    }
    if (fixed_[index] > 1) {
      throw std::logic_error("cell fixed flag is invalid");
    }
  }
  for (const auto& [child, parent] : lineage_) {
    if (child == invalid_cell_id || parent == invalid_cell_id || parent >= child ||
        child >= next_id_) {
      throw std::logic_error("world lineage violates monotonic cell identity");
    }
  }
  for (const auto& link : links_) {
    if (!contains(link.cell)) {
      throw std::logic_error("a link names a cell that is not in the world");
    }
  }
}

}  // namespace microsimulator
