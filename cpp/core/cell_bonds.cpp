#include "core/cell_bonds.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <tuple>

#include "core/json_reader.hpp"
#include "core/link_kinetics.hpp"
#include "core/nearness.hpp"
#include "microsimulator/checkpoint_file.hpp"

namespace microsimulator::detail {

Proteins adhesion_proteins(const ModelDefinition& definition, const SymbolTable& symbols,
                           Backend backend) {
  Proteins proteins;
  for (std::size_t i = 0; i < definition.strains.size(); ++i) {
    for (const auto& [species, rate] : definition.strains[i].rules().expression) {
      if (!species.cell_adhesion) continue;
      if (!definition.mechanics) throw ModelError("cell adhesion requires mechanics");
      if (backend.kind != BackendKind::cpu)
        throw ModelError("cell adhesion requires the CPU backend");
      const auto& rule = *species.cell_adhesion;
      if (!(rule.half_density > 0 && std::isfinite(rule.half_density)))
        throw ModelError("half_density must be finite and positive");
      if (!(rule.basal_rate >= 0 && std::isfinite(rule.basal_rate)))
        throw ModelError("basal_rate must be finite and non-negative");
      const auto& links = rule.links();
      try {
        validate_adhesion(links);
      } catch (const std::invalid_argument& error) {
        throw ModelError(error.what());
      }
      const auto sites = static_cast<float>(links.sites);
      if (!(links.strength > 0 && std::isfinite(sites * links.strength) &&
            std::isfinite(sites * links.stiffness) && std::isfinite(1.0F / links.stiffness)))
        throw ModelError("cell bond strength and stiffness must give finite positive group totals");
      auto& p = proteins[species.name];
      if (p.expressed.empty()) {
        p.rule = rule;
        p.species = static_cast<std::size_t>(std::ranges::find(symbols.species, species.name) -
                                             symbols.species.begin());
        p.expressed.resize(definition.strains.size());
      } else if (!(p.rule == rule)) {
        throw ModelError("conflicting cell adhesion rules for '" + species.name + "'");
      }
      p.expressed[i] = true;
    }
  }
  if (proteins.empty()) return proteins;
  for (const auto& strain : definition.strains) {
    for (const auto& [species, rate] : strain.rules().expression) {
      if (!species.cell_adhesion && proteins.contains(species.name))
        throw ModelError("conflicting cell adhesion rules for '" + species.name + "'");
    }
    for (const auto& [species, expr] : strain.rules().assignment) {
      if (proteins.contains(species.name))
        throw ModelError("adhesive species '" + species.name + "' cannot also be a reporter");
    }
  }
  return proteins;
}

namespace {

auto key(const CellBond& b) {
  return std::tie(b.first_id, b.second_id, b.species);
}

float fraction(const CellSnapshot& c, Vec3 p) {
  return c.length > 0 ? std::clamp(dot(p - c.position, c.direction) / c.length, -0.5F, 0.5F) : 0;
}

Vec3 anchor(const CellSnapshot& c, float f) {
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
  return obstructed(walls, anchor(world.cell(group.first_id), group.first_fraction),
                    anchor(world.cell(group.second_id), group.second_fraction));
}

}  // namespace

void divide_bonds(std::vector<CellBond>& groups, const CellSnapshot& parent,
                  const CellSnapshot& first, const CellSnapshot& second) {
  // Retain anchors on the surviving centerline segments, before jitter.
  const auto inherit = [&](CellId& id, float& f) {
    if (id != parent.id) return true;
    const auto x = (f + 0.5F) * parent.length;
    const auto& daughter = x <= first.length ? first : second;
    if (x > first.length && x < parent.length - second.length) return false;
    id = daughter.id;
    f = fraction(daughter, anchor(parent, f));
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
  std::ranges::sort(groups, {}, key);
}

BondStep::BondStep(const Proteins& proteins, const WorldState& world, const ConstraintSet& walls,
                   std::vector<CellBond>& groups, ContactDynamicsParameters& dynamics)
    : proteins_(proteins), walls_(walls), groups_(groups) {
  std::erase_if(groups, [&](const CellBond& b) {
    return !world.contains(b.first_id) || !world.contains(b.second_id) || blocked(walls, world, b);
  });
  for (const auto& b : groups) {
    const auto& links = proteins.at(b.species).rule;
    const auto n = static_cast<float>(b.count);
    dynamics.cell_springs.push_back({world.cell(b.first_id).slot, world.cell(b.second_id).slot,
                                     b.first_fraction, b.second_fraction, b.rest,
                                     n * links.stiffness, n * links.strength});
  }
  const auto geometry = world.geometry_state();
  const auto levels = world.species_state();
  const auto types = world.cell_attributes().cell_types;
  for (const auto& [name, p] : proteins) {
    reach = std::max(reach, p.rule.reach);
    auto& activity = activity_[name];
    activity.resize(world.size());
    for (std::size_t i = 0; i < world.size(); ++i) {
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
  using Pair = std::pair<CellId, CellId>;
  std::map<Pair, std::vector<const CellContact*>> touching;
  for (const auto& c : contacts.contacts()) touching[{c.first_id, c.second_id}].push_back(&c);

  using Key = std::tuple<CellId, CellId, std::string>;
  std::map<Key, CellBond> held;
  const auto draw = [&](const Protein& p, CellId i, CellId j, DrawPurpose purpose) {
    return DrawKey{
        .seed = mix(mix(seed ^ p.species) ^ j), .cell = i, .step = step, .purpose = purpose};
  };
  for (std::size_t i = 0; i < groups_.size(); ++i) {
    auto& b = groups_[i];
    const auto& p = proteins_.at(b.species);
    const auto& l = p.rule;
    b.tension = tensions[i];
    const auto n = static_cast<float>(b.count);
    if (blocked(walls_, world, b) || b.tension >= CellSpring::rupture_fraction * (n * l.strength)) {
      // Keep a marker to prevent reattachment during the rupture step.
      b.count = 0;
    } else {
      auto rate = l.unbinding_rate;
      if (rate > 0 && l.force_scale > 0) rate *= std::exp((b.tension / n) / l.force_scale);
      b.count -= happen(b.count, chance(rate, dt),
                        draw(p, b.first_id, b.second_id, DrawPurpose::cell_release));
      if (!b.count) continue;
    }
    held.emplace(key(b), b);
  }
  for (const auto& [pair, points] : touching) {
    const auto [i, j] = pair;
    const auto a = world.cell(i), b = world.cell(j);
    for (const auto& [name, p] : proteins_) {
      const auto& l = p.rule;
      const auto& values = activity_.at(name);
      const auto x = values[a.slot], y = values[b.slot];
      if (x < 0 || y < 0) continue;
      // Each homophilic link needs protein on both cells. Excess on one
      // side cannot raise the rate past the other side's activity.
      const auto rate = l.basal_rate + l.binding_rate * std::min(x, y);
      if (!(rate > 0)) continue;
      // A parallel contact has two witnesses but only one patch.
      float fa = 0, fb = 0, weight = 0;
      double proximity = 0;
      for (const auto* c : points) {
        const auto near = nearness(c->signed_separation, l.reach);
        proximity = std::max(proximity, near);
        const auto w = static_cast<float>(near);
        fa += w * fraction(a, c->point_on_first - c->normal * a.radius);
        fb += w * fraction(b, c->point_on_first + c->normal * (c->signed_separation + b.radius));
        weight += w;
      }
      if (weight == 0) continue;
      const Key k{i, j, name};
      auto found = held.find(k);
      const bool fresh = found == held.end();
      const auto count = fresh ? 0U : found->second.count;
      if (!fresh && (count == 0 || count == l.sites)) continue;
      if (!fresh) {
        fa = found->second.first_fraction;
        fb = found->second.second_fraction;
      } else {
        fa /= weight;
        fb /= weight;
      }
      const auto distance = norm(anchor(a, fa) - anchor(b, fb));
      if (!fresh) {
        // Additional links bind to the existing patch even if the cells slid.
        proximity = nearness(distance - (a.radius + b.radius), l.reach);
      }
      if (proximity == 0 || distance == 0 || obstructed(walls_, anchor(a, fa), anchor(b, fb))) {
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
                                    const Proteins& proteins) {
  if (!value && proteins.empty()) return {};
  if (!value || proteins.empty() || !value->is_array())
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
          !world.contains(b.second_id) || !proteins.contains(b.species) ||
          b.count > proteins.at(b.species).rule.sites || std::abs(b.first_fraction) > 0.5F ||
          std::abs(b.second_fraction) > 0.5F || b.rest <= 0 || b.tension < 0 ||
          b.tension > static_cast<float>(proteins.at(b.species).rule.sites) *
                          proteins.at(b.species).rule.strength ||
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
