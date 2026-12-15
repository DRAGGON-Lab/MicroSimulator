#include "core/links.hpp"

#include <bit>
#include <cmath>
#include <cstdint>
#include <map>
#include <utility>
#include <vector>

#include "core/random.hpp"

namespace microsimulator::detail {

namespace {

// The share of a group's strength at which it counts as having given way.
// The solve holds a tension at its bound to within rounding.
constexpr float given_way_fraction = 0.999F;

// The draws of the two poles of a cell are numbered apart.
constexpr std::uint32_t pole_draws = 1U << 16U;

[[nodiscard]] float chance(float rate, float dt) {
  return rate > 0.0F ? -std::expm1(-rate * dt) : 0.0F;
}

// How many of `trials` independent events of probability `probability`
// happen, from the draws of `key` on.
[[nodiscard]] std::uint32_t happen(std::uint32_t trials, float probability, DrawKey key) {
  std::uint32_t count = 0;
  for (std::uint32_t trial = 0; trial < trials; ++trial, ++key.index) {
    count += draw_unit(key) < static_cast<double>(probability) ? 1U : 0U;
  }
  return count;
}

}  // namespace

void advance_links(WorldState& state, const ExternalContactGraph& touching,
                   const Adhesion& adhesion, float dt, double time) {
  if (!(adhesion.strength > 0.0F)) {
    return;
  }
  const auto step = std::bit_cast<std::uint64_t>(time);
  const auto key = [&](CellId cell, std::int32_t pole, DrawPurpose purpose) {
    return DrawKey{.seed = adhesion.seed,
                   .cell = cell,
                   .step = step,
                   .purpose = purpose,
                   .index = pole > 0 ? pole_draws : 0U};
  };

  std::map<std::pair<CellId, std::int32_t>, Link> groups;
  for (auto link : state.links()) {
    const auto strength = static_cast<float>(link.count) * adhesion.strength;
    if (link.tension >= given_way_fraction * strength) {
      continue;
    }
    const auto force = link.tension / static_cast<float>(link.count);
    const auto rate = adhesion.unbinding_rate *
                      (adhesion.force_scale > 0.0F ? std::exp(force / adhesion.force_scale) : 1.0F);
    link.count -=
        happen(link.count, chance(rate, dt), key(link.cell, link.pole, DrawPurpose::link_release));
    if (link.count != 0) {
      groups.emplace(std::pair{link.cell, link.pole}, link);
    }
  }

  // The nearest wall within reach of each pole.
  std::map<std::pair<CellId, std::int32_t>, const ExternalContact*> nearest;
  for (const auto& contact : touching.contacts()) {
    if (contact.location == RodContactLocation::interior ||
        contact.signed_separation > adhesion.reach) {
      continue;
    }
    const std::pair site{contact.cell_id,
                         contact.location == RodContactLocation::positive ? 1 : -1};
    const auto [held, inserted] = nearest.emplace(site, &contact);
    if (!inserted && contact.signed_separation < held->second->signed_separation) {
      held->second = &contact;
    }
  }
  const auto binding = chance(adhesion.binding_rate, dt);
  for (const auto& [site, contact] : nearest) {
    const auto found = groups.find(site);
    const auto bound = found == groups.end() ? 0U : found->second.count;
    if (bound >= adhesion.sites) {
      continue;
    }
    const auto added = happen(adhesion.sites - bound, binding,
                              key(site.first, site.second, DrawPurpose::link_binding));
    if (added == 0) {
      continue;
    }
    const auto cell = state.cell(site.first);
    const auto end =
        cell.position + cell.direction * (0.5F * static_cast<float>(site.second) * cell.length);
    if (found != groups.end()) {
      // New links bind at rest. Move the mean anchor without adding force.
      auto& group = found->second;
      const auto total = group.count + added;
      group.point = group.point +
                    (end - group.point) * (static_cast<float>(added) / static_cast<float>(total));
      group.count = total;
      continue;
    }
    groups.emplace(site, Link{.cell = site.first,
                              .pole = site.second,
                              .point = end,
                              .count = added,
                              .tension = 0.0F});
  }

  std::vector<Link> links;
  links.reserve(groups.size());
  for (const auto& [site, link] : groups) {
    links.push_back(link);
  }
  state.set_links(std::move(links));
}

}  // namespace microsimulator::detail
