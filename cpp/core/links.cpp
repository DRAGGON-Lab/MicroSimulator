#include "core/links.hpp"

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <map>
#include <span>
#include <utility>
#include <vector>

#include "core/link_kinetics.hpp"
#include "core/matrix.hpp"
#include "core/nearness.hpp"

namespace microsimulator::detail {

namespace {

// The draws of the two poles of a cell are numbered apart.
constexpr std::uint32_t pole_draws = 1U << 16U;

}  // namespace

float joint_strength(const WorldState& state, const Joint& joint,
                     const ContactDynamicsParameters& parameters) {
  const auto strength = [&](CellId id) {
    const auto type = state.cell_attributes().cell_types[state.cell(id).slot];
    return type >= 0 && static_cast<std::size_t>(type) < parameters.joint_strengths.size()
               ? parameters.joint_strengths[static_cast<std::size_t>(type)]
               : 0.0F;
  };
  return std::min(strength(joint.cell), strength(joint.next));
}

void release_joints(WorldState& state, const ContactDynamicsParameters& parameters,
                    std::span<const float> tensions) {
  if (state.joints().empty()) {
    return;
  }
  std::vector<Joint> held;
  held.reserve(state.joints().size());
  for (std::size_t index = 0; index < state.joints().size(); ++index) {
    auto joint = state.joints()[index];
    if (!tensions.empty()) {
      joint.tension = tensions[index];
    }
    const auto strength = joint_strength(state, joint, parameters);
    if (strength > 0.0F && joint.tension <= strength) {
      held.push_back(joint);
    }
  }
  state.set_joints(std::move(held));
}

void advance_links(WorldState& state, const ExternalContactGraph& touching, const Adhesion& basal,
                   float dt, double time, const MatrixState* matrix, const SignalGridSpec* grid,
                   std::span<const Adhesion> materials) {
  std::vector<Link> links;
  for (std::size_t group = 0; group <= materials.size(); ++group) {
    const auto& adhesion = group ? materials[group - 1] : basal;
    if (!(adhesion.strength > 0.0F)) continue;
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
      if (link.material != group) continue;
      const auto strength = static_cast<float>(link.count) * adhesion.strength;
      if (ruptured(link.tension, strength)) {
        continue;
      }
      const auto force = link.tension / static_cast<float>(link.count);
      const auto rate = release_rate(adhesion.unbinding_rate, force, adhesion.force_scale);
      link.count -= happen(link.count, chance(rate, dt),
                           key(link.cell, link.pole, DrawPurpose::link_release));
      if (link.count != 0) {
        groups.emplace(std::pair{link.cell, link.pole}, link);
      }
    }

    // The nearest wall within reach of each pole.
    const auto gap = [&](const ExternalContact& contact) {
      const auto h = group ? matrix->pools.at(group - 1).extension(state, contact.cell_slot) : 0.f;
      return contact.signed_separation - h;
    };
    std::map<std::pair<CellId, std::int32_t>, const ExternalContact*> nearest;
    for (const auto& contact : touching.contacts()) {
      const bool parcel = matrix && contact.cell_id >= first_fragment;
      if (parcel && (!group || !matrix->pools.at(group - 1).fragments.contains(contact.cell_id)))
        continue;
      if ((!parcel && contact.location == RodContactLocation::interior) ||
          gap(contact) > adhesion.reach) {
        continue;
      }
      const std::pair site{contact.cell_id,
                           parcel || contact.location == RodContactLocation::positive ? 1 : -1};
      const auto [held, inserted] = nearest.emplace(site, &contact);
      if (!inserted && contact.signed_separation < held->second->signed_separation) {
        held->second = &contact;
      }
    }
    for (const auto& [site, contact] : nearest) {
      const auto found = groups.find(site);
      const auto bound = found == groups.end() ? 0U : found->second.count;
      if (bound >= adhesion.sites) {
        continue;
      }
      const auto activity = group ? matrix->wall_activity(group - 1, state, *contact, *grid) : 1.;
      const auto rate = static_cast<float>(adhesion.binding_rate * activity *
                                           nearness(gap(*contact), adhesion.reach));
      const auto added = happen(adhesion.sites - bound, chance(rate, dt),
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
                                .tension = 0.0F,
                                .material = static_cast<std::uint32_t>(group)});
    }

    for (const auto& [site, link] : groups) {
      links.push_back(link);
    }
  }
  state.set_links(std::move(links));
}

}  // namespace microsimulator::detail
