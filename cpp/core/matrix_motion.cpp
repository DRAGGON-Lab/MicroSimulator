#include <algorithm>

#include "core/device_types.hpp"
#include "core/matrix.hpp"

namespace microsimulator::detail {

// Resolve one coupled contact problem. Only the temporary mechanical world
// has the extra sphere slots, so no rate, strain or lineage sees a parcel.
std::optional<WorldState> MatrixState::contact_world(const WorldState& cells,
                                                     std::size_t strain_count) const {
  if (std::ranges::none_of(pools, [](const auto& p) { return !p.second.fragments.empty(); }))
    return {};
  // Only live cells participate. A long lineage history stays with the model.
  WorldStateCheckpoint trial{.species_count = cells.species_count(),
                             .property_count = cells.property_count(),
                             .next_id = fragment_limit,
                             .cells = cells.cells(),
                             .lineage = {},
                             .links = {cells.links().begin(), cells.links().end()},
                             .joints = {cells.joints().begin(), cells.joints().end()}};
  if (std::ranges::any_of(trial.cells, [](const auto& c) { return c.id >= first_fragment; }))
    throw ModelError("cell and EPS IDs overlap");
  for (const auto& [index, pool] : pools) {
    for (const auto& [id, p] : pool.fragments) {
      CellSnapshot sphere;
      sphere.id = id;
      sphere.slot = static_cast<Slot>(trial.cells.size());
      sphere.position = p.center;
      sphere.direction = {1, 0, 0};
      sphere.radius = static_cast<float>(p.radius(pool.rule.density));
      sphere.cell_type = static_cast<std::int32_t>(strain_count);
      sphere.species.resize(trial.species_count);
      sphere.properties.resize(trial.property_count);
      trial.cells.push_back(std::move(sphere));
      if (p.wall) trial.links.push_back(*p.wall);
    }
  }
  std::ranges::stable_sort(trial.links, {}, &Link::cell);
  return WorldState(trial);
}

void MatrixState::accept_motion(const WorldState& bodies, WorldState& cells) {
  const auto g = bodies.geometry_state();
  std::vector<device::float4> centers, axes;
  centers.reserve(cells.size());
  axes.reserve(cells.size());
  for (std::size_t i = 0; i < cells.size(); ++i) {
    centers.push_back({g.position_x[i], g.position_y[i], g.position_z[i], g.lengths[i]});
    axes.push_back({g.direction_x[i], g.direction_y[i], g.direction_z[i], g.radii[i]});
  }
  cells.set_geometry(centers, axes);
  cells.set_compressions(bodies.compressions().first(cells.size()));
  cells.set_joints({bodies.joints().begin(), bodies.joints().end()});
  for (auto& [index, pool] : pools) {
    for (auto& [id, p] : pool.fragments) {
      const auto slot = bodies.slot_for(id);
      p.center = {g.position_x[slot], g.position_y[slot], g.position_z[slot]};
      p.wall.reset();
    }
  }
  std::vector<Link> links;
  for (const auto& link : bodies.links()) {
    if (link.cell >= first_fragment)
      pools.at(link.material - 1).fragments.at(link.cell).wall = link;
    else
      links.push_back(link);
  }
  cells.set_links(std::move(links));
}

void MatrixState::prune_bonds(std::vector<CellBond>& bonds, const BondRules& rules) const {
  std::erase_if(bonds, [&](const CellBond& b) {
    if (b.second_id < first_fragment) return false;
    const auto material = rules.at(b.species).matrix;
    return !compatible(b.first_id, material) || !compatible(b.second_id, material);
  });
}

}  // namespace microsimulator::detail
