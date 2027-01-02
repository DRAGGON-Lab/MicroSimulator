#include "core/cell_bonds.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <tuple>

#include "core/cell_contact_plan.hpp"
#include "core/json_reader.hpp"
#include "core/link_kinetics.hpp"
#include "core/matrix.hpp"
#include "core/model_documents.hpp"
#include "core/nearness.hpp"
#include "microsimulator/checkpoint_file.hpp"

namespace microsimulator::detail {

BondRules adhesion_proteins(const ModelDefinition& definition, const SymbolTable& symbols,
                            Backend backend) {
  BondRules proteins;
  for (std::size_t i = 0; i < definition.strains.size(); ++i) {
    std::size_t item = 0;
    for (const auto& [species, rate] : definition.strains[i].rules().expression) {
      if (!species.cell_adhesion) continue;
      const auto path = strain_path(i, "cellAdhesion") + "[" + std::to_string(item++) + "].value";
      if (!definition.mechanics) throw ModelError("cell adhesion requires mechanics", path);
      if (backend.kind != BackendKind::cpu)
        throw ModelError("cell adhesion requires the CPU backend", path);
      const auto& rule = *species.cell_adhesion;
      if (!(rule.half_density > 0 && std::isfinite(rule.half_density)))
        throw ModelError("half_density must be finite and positive", path + ".halfDensity");
      if (!(rule.basal_rate >= 0 && std::isfinite(rule.basal_rate)))
        throw ModelError("basal_rate must be finite and non-negative", path + ".basalRate");
      const auto& links = rule.links();
      try {
        validate_adhesion(links);
      } catch (const std::invalid_argument& error) {
        throw ModelError(error.what(), path);
      }
      const auto sites = static_cast<float>(links.sites);
      if (!(links.strength > 0 && std::isfinite(sites * links.strength) &&
            std::isfinite(sites * links.stiffness) && std::isfinite(1.0F / links.stiffness)))
        throw ModelError("cell bond strength and stiffness must give finite positive group totals",
                         path);
      auto& p = proteins[species.name];
      if (p.expressed.empty()) {
        p.rule = rule;
        p.species = static_cast<std::size_t>(std::ranges::find(symbols.species, species.name) -
                                             symbols.species.begin());
        p.expressed.resize(definition.strains.size());
      } else if (!(p.rule == rule)) {
        throw ModelError("conflicting cell adhesion rules for '" + species.name + "'", path);
      }
      p.expressed[i] = true;
    }
  }
  if (proteins.empty()) return proteins;
  for (std::size_t i = 0; i < definition.strains.size(); ++i) {
    const auto& rules = definition.strains[i].rules();
    for (const auto& [species, rate] : rules.expression) {
      if (!species.cell_adhesion && proteins.contains(species.name))
        throw ModelError("conflicting cell adhesion rules for '" + species.name + "'",
                         strain_path(i, "cellAdhesion"));
    }
    for (const auto& [species, expr] : rules.assignment) {
      if (proteins.contains(species.name))
        throw ModelError("adhesive species '" + species.name + "' cannot also be a reporter",
                         strain_path(i, "assignment"));
    }
  }
  return proteins;
}

namespace {

auto key(const CellBond& b) {
  return std::tie(b.first_id, b.second_id, b.species);
}

// Geometry alone, without copying species or properties into a cell snapshot.
struct Rod {
  Vec3 position, direction;
  float length, radius;
};

Rod rod(CellGeometryView g, Slot s) {
  return {{g.position_x[s], g.position_y[s], g.position_z[s]},
          {g.direction_x[s], g.direction_y[s], g.direction_z[s]},
          g.lengths[s],
          g.radii[s]};
}

float fraction(const Rod& c, Vec3 p) {
  return c.length > 0 ? std::clamp(dot(p - c.position, c.direction) / c.length, -0.5F, 0.5F) : 0;
}

Vec3 anchor(const Rod& c, float f) {
  return c.position + c.direction * (f * c.length);
}

// Inside regions and planes are convex. For two permitted anchors only a
// solid obstacle can interrupt their segment. Clip t in [0,1] to each slab.
bool obstructed(const ConstraintSet& walls, Vec3 a, Vec3 b) {
  const auto delta = b - a;
  float low = 0, high = 1;
  const auto clip = [&](float start, float change, float extent) {
    if (change == 0) return std::abs(start) < extent;
    const auto t1 = (-extent - start) / change, t2 = (extent - start) / change;
    low = std::max(low, std::min(t1, t2));
    high = std::min(high, std::max(t1, t2));
    return low < high;
  };
  const auto intersects = [&](Vec3 start, Vec3 d, float radius) {
    const auto square = dot(d, d);
    const auto t = square > 0 ? std::clamp(-dot(start, d) / square, low, high) : low;
    return norm(start + d * t) < radius;
  };
  for (const auto& sphere : walls.spheres()) {
    if (sphere.allowed_region == ConstraintRegion::outside &&
        intersects(a - sphere.center, delta, sphere.radius))
      return true;
  }
  for (const auto& box : walls.boxes()) {
    if (box.allowed_region != ConstraintRegion::outside) continue;
    low = 0;
    high = 1;
    const auto p = a - box.center, e = box.half_extents;
    if (clip(p.x, delta.x, e.x) && clip(p.y, delta.y, e.y) && clip(p.z, delta.z, e.z)) return true;
  }
  for (const auto& cylinder : walls.cylinders()) {
    if (cylinder.allowed_region != ConstraintRegion::outside) continue;
    low = 0;
    high = 1;
    const auto p = a - cylinder.center;
    if (clip(p.z, delta.z, cylinder.half_height) &&
        intersects({p.x, p.y, 0}, {delta.x, delta.y, 0}, cylinder.radius))
      return true;
  }
  return false;
}

bool blocked(const ConstraintSet& walls, const WorldState& world, const CellBond& group) {
  if (walls.empty()) return false;
  const auto g = world.geometry_state();
  return obstructed(walls, anchor(rod(g, world.slot_for(group.first_id)), group.first_fraction),
                    anchor(rod(g, world.slot_for(group.second_id)), group.second_fraction));
}

}  // namespace

void divide_bonds(std::vector<CellBond>& groups, const BondDivisions& divisions) {
  bool moved = false;
  const auto inherit = [&](CellId& id, float& f) {
    const auto it = divisions.find(id);
    if (it == divisions.end()) return true;
    const auto& d = it->second;
    const float x = (f + 0.5F) * d.parent_length;
    const bool first = x <= d.first_length;
    const float start = first ? 0 : d.parent_length - d.second_length;
    if (x < start) return false;
    const float length = first ? d.first_length : d.second_length;
    id = first ? d.first : d.second;
    f = length > 0 ? std::clamp((x - start) / length - 0.5F, -0.5F, 0.5F) : 0;
    moved = true;
    return true;
  };
  std::erase_if(groups, [&](CellBond& b) {
    if (!inherit(b.first_id, b.first_fraction) || !inherit(b.second_id, b.second_fraction))
      return true;
    if (b.first_id > b.second_id) {
      std::swap(b.first_id, b.second_id);
      std::swap(b.first_fraction, b.second_fraction);
    }
    return false;
  });
  if (moved) std::ranges::sort(groups, {}, key);
}

BondStep::BondStep(const BondRules& rules, const WorldState& world, const ConstraintSet& walls,
                   std::vector<CellBond>& groups, ContactDynamicsParameters& dynamics,
                   const MatrixState& matrix)
    : rules_(rules), walls_(walls), groups_(groups) {
  std::erase_if(groups, [&](const CellBond& b) {
    return !world.contains(b.first_id) || !world.contains(b.second_id) || blocked(walls, world, b);
  });
  dynamics.cell_springs.reserve(groups.size());
  for (const auto& b : groups) {
    const auto& links = rules.at(b.species).rule;
    const auto n = static_cast<float>(b.count);
    dynamics.cell_springs.push_back({world.slot_for(b.first_id), world.slot_for(b.second_id),
                                     b.first_fraction, b.second_fraction, b.rest,
                                     n * links.stiffness, n * links.strength});
  }
  const auto geometry = world.geometry_state();
  const auto levels = world.species_state();
  const auto types = world.cell_attributes().cell_types;
  for (const auto& [name, p] : rules) {
    reach = std::max(reach, p.rule.reach);
    auto& activity = activity_[name];
    activity.resize(world.size());
    if (p.matrix && matrix.pools.at(*p.matrix).rule.extends_reach) {
      const auto& pool = matrix.pools.at(*p.matrix);
      auto& h = extensions_[name];
      for (std::size_t i = 0; i < world.size(); ++i) {
        h.push_back(pool.extension(world, static_cast<Slot>(i)));
        reach = std::max(reach, p.rule.reach + 2 * h.back());
      }
    }
    for (std::size_t i = 0; i < world.size(); ++i) {
      const auto id = geometry.ids[i];
      if (!matrix.compatible(id, p.matrix)) {
        activity[i] = -1;
        continue;
      }
      if (p.matrix) {
        activity[i] = matrix.pools.at(*p.matrix).activity(world, static_cast<Slot>(i));
        continue;
      }
      const auto length = geometry.lengths[i], r = geometry.radii[i];
      const double c = std::max(0.0F, levels.levels[i * levels.species_count + p.species]);
      const double amount = c * effective_cell_volume(length + world.compressions()[i], r);
      const double density = amount / effective_cell_surface_area(length, r);
      // A switched cell can still carry protein. Basal association is
      // restricted to expressing strains or cells with residual protein.
      activity[i] = c > 0 || p.expressed.at(static_cast<std::size_t>(types[i]))
                        ? density / (p.rule.half_density + density)
                        : -1;
    }
  }
}

void BondStep::finish(const WorldState& world, const ContactGraph& contacts,
                      std::span<const float> tensions, float dt, std::uint64_t seed,
                      std::uint64_t step) {
  using Key = std::tuple<CellId, CellId, std::string>;
  std::map<Key, CellBond> held;
  const auto draw = [&](const BondRule& p, CellId i, CellId j, DrawPurpose purpose) {
    return DrawKey{
        .seed = mix(mix(seed ^ p.stream()) ^ j), .cell = i, .step = step, .purpose = purpose};
  };
  for (std::size_t i = 0; i < groups_.size(); ++i) {
    auto& b = groups_[i];
    const auto& p = rules_.at(b.species);
    const auto& l = p.rule;
    b.tension = tensions[i];
    const auto n = static_cast<float>(b.count);
    if (blocked(walls_, world, b) || ruptured(b.tension, n * l.strength)) {
      // Keep a marker to prevent reattachment during the rupture step.
      b.count = 0;
    } else {
      const auto rate = release_rate(l.unbinding_rate, b.tension / n, l.force_scale);
      b.count -= happen(b.count, chance(rate, dt),
                        draw(p, b.first_id, b.second_id, DrawPurpose::cell_release));
      if (!b.count) continue;
    }
    held.emplace(key(b), b);
  }
  const auto geometry = world.geometry_state();
  auto remaining = contacts.contacts();
  while (!remaining.empty()) {
    const auto points = take_pair(remaining);
    const auto& contact = points.front();
    if (contact.gap > reach) continue;
    const auto i = contact.first_id, j = contact.second_id;
    const auto a = rod(geometry, contact.first_slot), b = rod(geometry, contact.second_slot);
    for (const auto& [name, p] : rules_) {
      const auto& l = p.rule;
      const auto& values = activity_.at(name);
      const auto x = values[contact.first_slot], y = values[contact.second_slot];
      if (x < 0 || y < 0) continue;
      // Homophilic pairs are limited by the less covered partner.
      // Inclusive matrix attachment can use either coated surface.
      const auto rate =
          l.basal_rate + l.binding_rate * (p.inclusive ? std::max(x, y) : std::min(x, y));
      if (!(rate > 0)) continue;
      float shell = 0;
      if (const auto it = extensions_.find(name); it != extensions_.end())
        shell = it->second[contact.first_slot] + it->second[contact.second_slot];
      double proximity = nearness(contact.gap - shell, l.reach);
      if (proximity == 0) continue;
      const Key k{i, j, name};
      auto found = held.find(k);
      const bool fresh = found == held.end();
      const auto count = fresh ? 0U : found->second.count;
      if (!fresh && (count == 0 || count == l.sites)) continue;
      float fa = 0, fb = 0;
      if (!fresh) {
        fa = found->second.first_fraction;
        fb = found->second.second_fraction;
      } else {
        // Preserve the midpoint of a parallel patch. If neither mechanical
        // witness is in reach, use the actual nearest points between them.
        float weight = 0;
        for (const auto& c : points) {
          const float w = static_cast<float>(nearness(c.signed_separation - shell, l.reach));
          fa += w * fraction(a, c.point_on_first - c.normal * a.radius);
          fb += w * fraction(b, c.point_on_first + c.normal * (c.signed_separation + b.radius));
          weight += w;
        }
        if (weight > 0) {
          fa /= weight;
          fb /= weight;
        } else {
          const auto [pa, pb] = closest_centers(geometry, contact.first_slot, contact.second_slot);
          fa = fraction(a, pa);
          fb = fraction(b, pb);
        }
      }
      const auto first = anchor(a, fa), second = anchor(b, fb);
      const auto distance = norm(first - second);
      if (!fresh) {
        // Additional links bind to the existing patch even if the cells slid.
        proximity = nearness(distance - (a.radius + b.radius) - shell, l.reach);
      }
      if (proximity == 0 || distance == 0 || obstructed(walls_, first, second)) {
        continue;
      }
      const auto added = happen(l.sites - count, chance(static_cast<float>(rate * proximity), dt),
                                draw(p, i, j, DrawPurpose::cell_binding));
      if (!added) continue;
      const auto rest = std::max(distance, a.radius + b.radius);
      if (fresh) {
        held.emplace(k, CellBond{i, j, name, fa, fb, rest, added, 0});
      } else {
        auto& group = found->second;
        group.count += added;
        group.rest +=
            (rest - group.rest) * (static_cast<float>(added) / static_cast<float>(group.count));
      }
    }
  }
  groups_.clear();
  for (auto& [k, b] : held)
    if (b.count) groups_.push_back(std::move(b));
}

JsonValue bonds_json(std::span<const CellBond> groups) {
  return array_json(groups, [](const CellBond& b) {
    return JsonValue::object({{"first", JsonValue::integer(b.first_id)},
                              {"second", JsonValue::integer(b.second_id)},
                              {"protein", JsonValue::string(b.species)},
                              {"first_fraction", JsonValue::number(b.first_fraction)},
                              {"second_fraction", JsonValue::number(b.second_fraction)},
                              {"rest", JsonValue::number(b.rest)},
                              {"count", JsonValue::integer(std::uint64_t{b.count})},
                              {"tension", JsonValue::number(b.tension)}});
  });
}

std::vector<CellBond> restore_bonds(const JsonValue* value, const WorldState& world,
                                    const BondRules& rules, const MatrixState& matrix) {
  if (!value && rules.empty()) return {};
  if (!value || rules.empty() || !value->is_array())
    throw CheckpointError("invalid cell_bonds state");
  std::vector<CellBond> groups;
  try {
    const JsonPath root;
    const auto path = root["cell_bonds"];
    for (const auto& entry : value->as_array()) {
      const auto item = path[groups.size()];
      ObjectReader r(entry, item);
      const auto id = [&](std::string_view field) {
        return expect_unsigned(r.require(field), r.at(field), 1,
                               std::numeric_limits<CellId>::max());
      };
      const auto number = [&](std::string_view field) {
        return expect_float(r.require(field), r.at(field));
      };
      CellBond b{id("first"),
                 id("second"),
                 expect_string(r.require("protein"), r.at("protein")),
                 number("first_fraction"),
                 number("second_fraction"),
                 number("rest"),
                 static_cast<std::uint32_t>(
                     expect_count(r.require("count"), r.at("count"), 1, max_adhesion_sites)),
                 number("tension")};
      r.finish();
      if (b.first_id >= b.second_id || !world.contains(b.first_id) ||
          !world.contains(b.second_id) || !rules.contains(b.species) ||
          !matrix.compatible(b.first_id, rules.at(b.species).matrix) ||
          !matrix.compatible(b.second_id, rules.at(b.species).matrix) ||
          b.count > rules.at(b.species).rule.sites || std::abs(b.first_fraction) > 0.5F ||
          std::abs(b.second_fraction) > 0.5F || b.rest <= 0 || b.tension < 0 ||
          b.tension > static_cast<float>(rules.at(b.species).rule.sites) *
                          rules.at(b.species).rule.strength ||
          (!groups.empty() && key(groups.back()) >= key(b)))
        throw CheckpointError("invalid cell bond");
      groups.push_back(std::move(b));
    }
  } catch (const JsonError& e) {
    throw CheckpointError(e.what());
  }
  return groups;
}

}  // namespace microsimulator::detail
