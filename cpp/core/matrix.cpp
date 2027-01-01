#include "core/matrix.hpp"

#include <algorithm>
#include <cmath>
#include <format>
#include <numbers>
#include <numeric>
#include <set>

#include "core/coating.hpp"
#include "core/flow_grid.hpp"
#include "core/json_reader.hpp"
#include "core/rate_interpreter.hpp"
#include "microsimulator/checkpoint_file.hpp"
#include "microsimulator/names.hpp"

namespace microsimulator::detail {

namespace {
// Amount left by a unit source over a step with a first-order loss.
double integrated_source(double loss, double dt) {
  return loss == 0 ? dt : -std::expm1(-loss * dt) / loss;
}

double area(const WorldState& world, Slot slot) {
  const auto geometry = world.geometry_state();
  return effective_cell_surface_area(geometry.lengths[slot], geometry.radii[slot]);
}

void validate(const Adsorption& rule) {
  if (!(rule.binding_rate >= 0 && rule.release_rate >= 0 && rule.saturation_density > 0 &&
        std::isfinite(rule.binding_rate) && std::isfinite(rule.release_rate) &&
        std::isfinite(rule.saturation_density)))
    throw ModelError("adsorption needs finite nonnegative rates and positive saturation density");
}
}  // namespace

double MatrixPool::amount(CellId id) const {
  const auto found = bound.find(id);
  return found == bound.end() ? 0 : found->second;
}

double MatrixPool::activity(const WorldState& world, Slot slot) const {
  const auto id = world.geometry_state().ids[slot];
  const double density =
      (id >= first_fragment ? fragments.at(id).amount : amount(id)) / area(world, slot);
  return density / (rule.half_density + density);
}

double MatrixPool::thickness(const WorldState& world, Slot slot) const {
  const auto g = world.geometry_state();
  const double volume = amount(g.ids[slot]) / rule.density;
  if (volume == 0) return 0;
  // Expand V(r+h)-V(r) to avoid subtracting nearly equal volumes for thin coats.
  const double r = g.radii[slot], l = g.lengths[slot];
  const double target = volume / std::numbers::pi;
  const double a = 2 * r * (l + 2 * r), b = l + 4 * r;
  double h = std::min({target / a, std::sqrt(target / b), std::cbrt(0.75 * target)});
  for (int j = 0; j < 8; ++j) {
    const auto correction = (h * (a + h * (b + 4 * h / 3)) - target) / (a + h * (2 * b + 4 * h));
    h -= correction;
    if (std::abs(correction) <= h * 1e-12) break;
  }
  if (!(h >= 0 && std::isfinite(static_cast<float>(2 * h))))
    throw ModelError("invalid EPS coating thickness");
  return h;
}

void check_coatings(const ModelDefinition& definition) {
  const auto& media = definition.environment.media();
  for (const auto& strain : definition.strains) {
    const auto& rules = strain.rules();
    for (const auto* entries : {&rules.exchange, &rules.degradation}) {
      for (const auto& [signal, rate] : *entries) {
        if (!signal.coating) continue;
        const auto found =
            std::ranges::find_if(media, [&](const auto& m) { return m.first.name == signal.name; });
        if (found == media.end() || found->first.coating != signal.coating)
          throw ModelError("conflicting coating definitions for '" + signal.name + "'");
      }
    }
  }
}

void MatrixState::configure(const ModelDefinition& definition, Backend backend, BondRules& rules) {
  check_coatings(definition);
  const auto& media = definition.environment.media();
  for (std::size_t i = 0; i < media.size(); ++i) {
    const auto& signal = media[i].first;
    if (!signal.coating) continue;
    if (backend.kind != BackendKind::cpu) throw ModelError("EPS requires the CPU backend");
    const auto& c = *signal.coating;
    if (!(c.density > 0 && c.half_density > 0 && c.decay_rate >= 0 &&
          c.viscosity_coefficient >= 0 && std::isfinite(c.density) &&
          std::isfinite(c.half_density) && std::isfinite(c.decay_rate) &&
          std::isfinite(c.viscosity_coefficient)))
      throw ModelError("EPS needs finite positive densities and nonnegative decay and viscosity");
    validate(c.adsorption);
    if (!(c.deposition_rate >= 0 && std::isfinite(c.deposition_rate)) ||
        (c.deposition_rate > 0 && !c.wall_adsorption))
      throw ModelError("EPS deposition needs a finite nonnegative rate and wall adsorption");
    if (c.aggregation) {
      const auto& [threshold, fraction, adsorption] = *c.aggregation;
      if (adsorption) validate(*adsorption);
      if (!definition.mechanics) throw ModelError("EPS fragments require mechanics");
      if (!(threshold > 0 && std::isfinite(threshold) && fraction > 0 && fraction <= 1))
        throw ModelError("EPS shedding needs positive finite thickness and a fraction in (0, 1]");
    }
    if (c.wall_adsorption) validate(*c.wall_adsorption);
    if (c.wall.has_value() != c.wall_adsorption.has_value())
      throw ModelError("wall adhesion and adsorption must be defined together");
    for (auto* links : {&c.wall, &c.cell}) {
      if (!*links) continue;
      if (!definition.mechanics) throw ModelError("EPS adhesion requires mechanics");
      const auto& a = **links;
      validate_adhesion(a);
      if (!(a.strength > 0 && std::isfinite(a.strength * static_cast<float>(a.sites)) &&
            std::isfinite(a.stiffness * static_cast<float>(a.sites)) &&
            std::isfinite(1.f / a.stiffness)))
        throw ModelError("EPS bonds need finite positive strength and stiffness");
    }
    if (c.viscosity_coefficient > 0 || c.relative_viscosity) {
      if (viscous) throw ModelError("only one EPS viscosity law is supported");
      viscous = i;
      viscosity_coefficient_ = c.viscosity_coefficient;
      if (c.relative_viscosity) {
        if (c.viscosity_coefficient != 0) throw ModelError("choose only one EPS viscosity law");
        SymbolTable symbols;
        symbols.signals.push_back(signal.name);
        ExprCompiler compiler(symbols);
        viscosity_output_ = compiler.add(c.relative_viscosity->ratio);
        viscosity_program_ = compiler.take_instructions();
        validate_rate_program(viscosity_program_, {&viscosity_output_, 1}, 0, 1, 0, false,
                              "EPS viscosity");
        for (const auto& instruction : viscosity_program_) {
          const auto op = instruction.operation;
          if (rate_operand_count(op) == 0 && op != RateOp::constant && op != RateOp::signal)
            throw ModelError("EPS viscosity can only read its own mobile concentration");
        }
        viscosity_workspace_.resize(viscosity_program_.size());
        if (viscosity_increase(0) != 0)
          throw ModelError("relative EPS viscosity must equal one at zero concentration");
      }
    }
    if (c.cell) {
      const auto& a = *c.cell;
      // Pair groups share the existing solver. Keep their keys and draws distinct.
      const auto key = "EPS:" + signal.name;
      if (rules.contains(key)) throw ModelError("ambiguous EPS bond key '" + key + "'");
      auto& pair = rules[key];
      pair.matrix = i;
      pair.inclusive = c.partners == MatrixPartners::any_cell;
      pair.rule = {c.half_density, a.binding_rate,   a.strength,    0,      a.stiffness,
                   a.reach,        a.unbinding_rate, a.force_scale, a.sites};
    }
    pools.emplace(i, MatrixPool{signal.name, c, {}, {}, {}});
  }
}

float MatrixState::viscosity_increase(float concentration) {
  if (!std::isfinite(concentration) || concentration < 0)
    throw ModelError("EPS viscosity requires a finite nonnegative mobile concentration");
  if (viscosity_program_.empty()) {
    const float increase = viscosity_coefficient_ * concentration;
    if (!std::isfinite(increase))
      throw ModelError(std::format(
          "linear EPS viscosity increase is not finite at raw concentration {}", concentration));
    return increase;
  }
  // One µM corresponds to 10^-6 mol/L × 10^-15 L/µm³ × Avogadro's constant.
  const float micromolar = concentration / 602.214076F;
  const RateInputs inputs{{}, {&micromolar, 1}, {}, {}, {}};
  for (std::size_t i = 0; i < viscosity_program_.size(); ++i) {
    const auto& instruction = viscosity_program_[i];
    const float value = evaluate_rate_instruction(instruction, viscosity_workspace_, inputs);
    if (!std::isfinite(value))
      throw ModelError(
          std::format("EPS viscosity instruction {} ({}) produced a non-finite value at {} µM", i,
                      rate_op_name(instruction.operation), micromolar));
    viscosity_workspace_[i] = value;
  }
  const auto ratio = viscosity_workspace_[viscosity_output_];
  if (ratio < 1)
    throw ModelError(
        std::format("relative EPS viscosity must be at least one at {} µM "
                    "(check the law's concentration range)",
                    micromolar));
  return ratio - 1;
}

void MatrixState::locate_faces(const SignalGridSpec& grid, std::span<const FlowPort> ports) {
  if (!std::ranges::any_of(pools, [](const auto& p) { return p.second.rule.wall.has_value(); }))
    return;
  const FlowGridLayout layout(grid);
  for (std::size_t site = 0; site < grid.site_count(); ++site) {
    if (grid.solid_site(site)) continue;
    const auto xyz = layout.site_coordinates(site);
    for (std::size_t side = 0; side < 6; ++side) {
      const auto axis = side / 2;
      const auto neighbor = layout.neighbor_site(site, axis, side % 2 ? 1 : -1);
      if (neighbor && !grid.solid_site(*neighbor)) continue;
      if (!neighbor) {
        const auto face = static_cast<GridFace>(side);
        const auto u = xyz[axis == 0 ? 1 : 0], v = xyz[axis == 2 ? 1 : 2];
        if (std::ranges::any_of(ports, [&](const auto& port) {
              return port.face == face && port.patch.contains(u, v);
            }))
          continue;
        if (ports.empty() && grid.boundary(face).kind == GridBoundaryKind::fixed) continue;
      }
      faces.push_back({6 * site + side, grid.voxel_volume() / layout.spacing()[axis]});
    }
  }
  for (auto& [index, pool] : pools)
    if (pool.rule.wall) pool.wall.resize(faces.size());
}

void MatrixState::divide(CellId parent, CellId first, CellId second, double share) {
  for (auto& [index, pool] : pools) {
    const auto held = pool.amount(parent);
    pool.bound.erase(parent);
    pool.bound[first] = share * held;
    pool.bound[second] = held - pool.bound[first];
  }
}

void MatrixState::remove(CellId id) {
  for (auto& [index, pool] : pools) pool.bound.erase(id);
}

void MatrixState::exchange(const WorldState& world, SignalGrid& grid,
                           std::span<const FluidContact> contacts,
                           std::span<const MatrixStencil> stencils,
                           const std::map<CellId, FragmentSurface>& surfaces,
                           std::span<float> rates, float dt) {
  if (dt == 0) return;
  const auto& spec = grid.spec();
  const auto volume = spec.voxel_volume();
  const auto sites = spec.site_count();
  std::vector<float> levels(grid.levels().begin(), grid.levels().end());
  struct Transfer {
    std::size_t site;
    double* surface;
    double demand;
  };
  for (auto& [index, pool] : pools) {
    auto field = std::span(levels).subspan(index * sites, sites);
    std::vector<double> available(sites), demand(sites);
    std::vector<Transfer> transfers;
    for (std::size_t site = 0; site < sites; ++site)
      available[site] = volume * static_cast<double>(field[site]);
    // Plan every withdrawal against the same initial concentrations. Release is
    // internal to the material balance. Unavailable liquid cannot receive it.
    const auto exchange_surface = [&](double& amount, double surface, double share,
                                      const Adsorption& rule,
                                      std::span<const MatrixWeight> stencil) {
      if (share == 0 || stencil.empty()) return;
      const double capacity = surface * rule.saturation_density;
      const double free = std::max(0., capacity - amount);
      double concentration = 0;
      for (const auto& [site, weight] : stencil) concentration += field[site] * weight;
      // Freeze the liquid concentration over this exchange step. Integrate
      // the two competing rates together so equilibrium stays stationary.
      const double on = free > 0 ? rule.binding_rate * concentration / rule.saturation_density : 0;
      const double off = rule.release_rate;
      const double duration = integrated_source(on + off, share * dt);
      const double capture = free * (on * duration);
      const double released = amount * std::min(1., off * duration);
      amount -= released;
      for (const auto& [site, weight] : stencil) {
        available[site] += released * weight;
        if (concentration > 0 && capture > 0 && weight > 0 && field[site] > 0) {
          const double request = capture * weight * field[site] / concentration;
          demand[site] += request;
          transfers.push_back({site, &amount, request});
        }
      }
    };
    const auto ids = world.geometry_state().ids;
    for (std::size_t i = 0; i < world.size(); ++i) {
      exchange_surface(pool.bound[ids[i]], area(world, static_cast<Slot>(i)), contacts[i].share,
                       pool.rule.adsorption, stencils[i]);
    }
    // The stencil uses the same diameter-wide support as cell exchange.
    if (pool.rule.aggregation && pool.rule.aggregation->adsorption) {
      const auto& exchange = *pool.rule.aggregation->adsorption;
      for (auto& [id, p] : pool.fragments) {
        const double radius = p.radius(pool.rule.density);
        exchange_surface(p.amount, 4 * std::numbers::pi * radius * radius, 1., exchange,
                         surfaces.at(id).stencil);
      }
    }
    for (std::size_t j = 0; j < pool.wall.size(); ++j) {
      const std::array one{MatrixWeight{static_cast<std::uint32_t>(faces[j].key / 6), 1.}};
      // A voxel stores the concentration at its center. Eliminate the wall
      // concentration between diffusion across the half voxel and adsorption
      // on the free surface. The same resistance also slows desorption.
      const auto& rule = *pool.rule.wall_adsorption;
      const double surface = faces[j].area;
      const double free = std::max(0., 1 - pool.wall[j] / (surface * rule.saturation_density));
      const double half_width = volume / (2 * surface);
      const double share = 1 / (1 + half_width * free * rule.binding_rate / spec.diffusion[index]);
      exchange_surface(pool.wall[j], surface, share, rule, one);
    }
    for (const auto& transfer : transfers) {
      const auto site = transfer.site;
      *transfer.surface += transfer.demand * std::min(1., available[site] / demand[site]);
    }
    for (std::size_t site = 0; site < sites; ++site)
      available[site] = std::max(0., available[site] - demand[site]);
    const double survival = std::exp(-static_cast<double>(pool.rule.decay_rate) * dt);
    // Only retire a dissolving parcel after competing captures settle. Return
    // the unresolved amount before applying the common decay to the liquid.
    const double resolution = 1e-3 * std::min({spec.spacing.x, spec.spacing.y, spec.spacing.z});
    for (auto& [id, p] : pool.fragments) {
      const auto surface = surfaces.find(id);
      if (surface != surfaces.end() && p.amount < surface->second.initial_amount &&
          p.radius(pool.rule.density) < resolution) {
        const auto& stencil = surface->second.stencil;
        for (const auto& [site, weight] : stencil) available[site] += p.amount * weight;
        if (!stencil.empty()) p.amount = 0;
      }
      p.amount *= survival;
    }
    std::erase_if(pool.fragments, [](const auto& entry) { return entry.second.amount == 0; });
    for (auto& amount : pool.wall) amount *= survival;
    for (auto& amount : available) amount *= survival;
    // Fresh production starts on the cell. Count its surviving amount once,
    // distributing only the part released during this step to liquid.
    const double decay = pool.rule.decay_rate;
    const double total = integrated_source(decay, dt);
    for (std::size_t i = 0; i < world.size(); ++i) {
      auto& bound = pool.bound.at(ids[i]);
      bound *= survival;
      auto& rate = rates[i * spec.signal_count + index];
      if (rate <= 0) continue;
      const auto& stencil = stencils[i];
      const double release =
          stencil.empty()
              ? 0
              : static_cast<double>(pool.rule.adsorption.release_rate) * contacts[i].share;
      const double retained = integrated_source(decay + release, dt);
      bound += rate * retained;
      const auto released = rate * std::max(0., total - retained);
      for (const auto& [site, weight] : stencil) available[site] += released * weight;
      rate = 0;
    }
    for (std::size_t site = 0; site < sites; ++site)
      field[site] = static_cast<float>(available[site] / volume);
  }
  grid.set_levels(levels);
}

double MatrixState::wall_activity(std::size_t signal, const WorldState& world,
                                  const ExternalContact& contact,
                                  const SignalGridSpec& grid) const {
  const auto& pool = pools.at(signal);
  const double x = pool.activity(world, contact.cell_slot);
  if (!pool.rule.cell || pool.wall.empty()) return x;
  const FlowGridLayout layout(grid);
  // ExternalContact uses a normal from the cell toward the wall. Step
  // half a voxel inward from the projected wall point to find the fluid face.
  const auto n = contact.normal * -1.f;
  const std::array normal{n.x, n.y, n.z};
  std::size_t axis = 0;
  for (std::size_t i = 1; i < 3; ++i)
    if (std::abs(normal[i]) > std::abs(normal[axis])) axis = i;
  const auto point = contact.point_on_cell - n * contact.signed_separation - grid.origin;
  const std::array position{point.x, point.y, point.z};
  std::array<std::uint32_t, 3> xyz{};
  for (std::size_t i = 0; i < 3; ++i) {
    const auto coord = position[i] / layout.spacing()[i] + 0.5f * normal[i];
    xyz[i] = static_cast<std::uint32_t>(
        std::clamp(std::floor(coord + 0.5f), 0.f, static_cast<float>(layout.dimensions()[i] - 1)));
  }
  const auto key = 6 * layout.site_index(xyz[0], xyz[1], xyz[2]) + 2 * axis + (normal[axis] < 0);
  const auto face = std::ranges::lower_bound(faces, key, {}, &MatrixFace::key);
  if (face == faces.end() || face->key != key) return x;
  const auto density = pool.wall[static_cast<std::size_t>(face - faces.begin())] / face->area;
  const double y = density / (pool.rule.half_density + density);
  const double trail = pool.rule.partners == MatrixPartners::any_cell ? y : std::min(x, y);
  return x + (1 - x) * trail;
}

namespace {
JsonValue amounts(std::span<const double> values) {
  JsonValue::Array out;
  for (double x : values) out.push_back(JsonValue::number(x));
  return JsonValue::array(std::move(out));
}
}  // namespace

JsonValue MatrixState::snapshot(const WorldState& world) const {
  JsonValue::Object out;
  for (const auto& [index, pool] : pools) {
    std::vector<double> cells;
    for (auto id : world.geometry_state().ids) cells.push_back(pool.amount(id));
    JsonValue::Object state{{"cells", amounts(cells)}, {"walls", amounts(pool.wall)}};
    if (pool.rule.aggregation) {
      JsonValue::Array fragments;
      state.emplace_back("lastFragment", JsonValue::integer(pool.last_fragment));
      for (const auto& [id, particle] : pool.fragments) {
        JsonValue::Object item{{"id", JsonValue::integer(id)},
                               {"position", vec3_to_json(particle.center)},
                               {"amount", JsonValue::number(particle.amount)}};
        if (particle.wall) {
          item.emplace_back(
              "wall",
              JsonValue::object({{"point", vec3_to_json(particle.wall->point)},
                                 {"count", JsonValue::integer(std::uint64_t{particle.wall->count})},
                                 {"tension", JsonValue::number(particle.wall->tension)}}));
        }
        fragments.push_back(JsonValue::object(std::move(item)));
      }
      state.emplace_back("aggregates", JsonValue::array(std::move(fragments)));
    }
    out.emplace_back(pool.name, JsonValue::object(std::move(state)));
  }
  return JsonValue::object(std::move(out));
}

void MatrixState::restore(const JsonValue* held, const WorldState& world) {
  for (const auto& link : world.links()) {
    if (link.material == 0) continue;
    const auto it = pools.find(link.material - 1);
    if (it == pools.end() || !it->second.rule.wall || link.count > it->second.rule.wall->sites)
      throw CheckpointError("invalid EPS wall links");
  }
  if (pools.empty() && !held) return;
  if (!held || !held->is_object() || held->as_object().size() != pools.size())
    throw CheckpointError("checkpoint needs matching EPS materials");
  std::set<CellId> seen;
  CellId legacy = first_fragment;
  for (auto& [index, pool] : pools) {
    const auto* state = held->find(pool.name);
    const auto* last = state && state->is_object() ? state->find("lastFragment") : nullptr;
    if (!state || !state->is_object() ||
        state->as_object().size() != (pool.rule.aggregation ? (last ? 4U : 3U) : 2U))
      throw CheckpointError("invalid EPS state");
    const auto read = [&](const char* key, std::size_t size, auto set) {
      const auto* values = state->find(key);
      if (!values || !values->is_array() || values->as_array().size() != size)
        throw CheckpointError("EPS state size mismatch");
      for (std::size_t i = 0; i < size; ++i) {
        const auto& value = values->as_array()[i];
        const auto amount = expect_number(value, JsonPath{}[key][i]);
        if (!(amount >= 0 && std::isfinite(amount))) throw CheckpointError("invalid EPS amount");
        set(i, amount);
      }
    };
    read("cells", world.size(),
         [&](std::size_t i, double value) { pool.bound[world.geometry_state().ids[i]] = value; });
    read("walls", pool.wall.size(), [&](std::size_t i, double value) { pool.wall[i] = value; });
    if (pool.rule.aggregation) {
      const auto* particles = state->find("aggregates");
      if (!particles || !particles->is_array()) throw CheckpointError("missing EPS aggregates");
      if (last)
        pool.last_fragment =
            expect_unsigned(*last, JsonPath{}, first_fragment - 1, fragment_limit - 1);
      for (const auto& entry : particles->as_array()) {
        const JsonPath path;
        ObjectReader reader(entry, path);
        MatrixFragment fragment{expect_vec3(reader.require("position"), reader.at("position")),
                                expect_number(reader.require("amount"), reader.at("amount"))};
        const CellId id = last ? expect_unsigned(reader.require("id"), reader.at("id"),
                                                 first_fragment, pool.last_fragment)
                               : legacy++;
        if (!seen.insert(id).second) throw CheckpointError("duplicate EPS fragment ID");
        if (!last) pool.last_fragment = id;
        if (const auto* wall = reader.find("wall")) {
          if (!pool.rule.wall) throw CheckpointError("unexpected EPS fragment wall link");
          ObjectReader link(*wall, reader.at("wall"));
          fragment.wall =
              Link{.cell = id,
                   .pole = 1,
                   .point = expect_vec3(link.require("point"), link.at("point")),
                   .count = static_cast<std::uint32_t>(expect_count(
                       link.require("count"), link.at("count"), 1, pool.rule.wall->sites)),
                   .tension = expect_float(link.require("tension"), link.at("tension")),
                   .material = static_cast<std::uint32_t>(index + 1)};
          if (fragment.wall->tension < 0) throw CheckpointError("invalid EPS wall tension");
          link.finish();
        }
        reader.finish();
        const float radius = static_cast<float>(fragment.radius(pool.rule.density));
        if (!(radius > 0 && std::isfinite(radius))) throw CheckpointError("invalid EPS aggregate");
        pool.fragments.emplace(id, fragment);
      }
    }
  }
}

double MatrixState::mobile_amount(const SignalGrid& grid, std::size_t index) {
  const auto sites = grid.spec().site_count();
  const auto field = grid.levels().subspan(index * sites, sites);
  return std::accumulate(field.begin(), field.end(), 0.) * grid.spec().voxel_volume();
}

JsonValue MatrixState::report(const WorldState& world, const SignalGrid& grid,
                              const Signal& signal) const {
  for (const auto& [index, pool] : pools) {
    if (signal.name != pool.name) continue;
    std::vector<double> bound, densities, activities, thickness, wall_density;
    JsonValue::Array keys;
    const auto geometry = world.geometry_state();
    for (std::size_t i = 0; i < world.size(); ++i) {
      const auto slot = static_cast<Slot>(i);
      const auto amount = pool.amount(geometry.ids[i]);
      bound.push_back(amount);
      densities.push_back(amount / area(world, slot));
      activities.push_back(pool.activity(world, slot));
      thickness.push_back(pool.thickness(world, slot));
    }
    for (std::size_t i = 0; i < pool.wall.size(); ++i) {
      wall_density.push_back(pool.wall[i] / faces[i].area);
      keys.push_back(JsonValue::integer(static_cast<std::uint64_t>(faces[i].key)));
    }
    const double mobile = mobile_amount(grid, index);
    JsonValue::Array particles;
    double aggregate = 0;
    for (const auto& [id, p] : pool.fragments) {
      aggregate += p.amount;
      particles.push_back(JsonValue::object(
          {{"id", JsonValue::integer(id)},
           {"wall_links", JsonValue::integer(std::uint64_t{p.wall ? p.wall->count : 0U})},
           {"wall_tension", JsonValue::number(p.wall ? p.wall->tension : 0.f)},
           {"position", vec3_to_json(p.center)},
           {"amount", JsonValue::number(p.amount)},
           {"radius", JsonValue::number(p.radius(pool.rule.density))}}));
    }
    const double total = mobile + aggregate + std::accumulate(bound.begin(), bound.end(), 0.) +
                         std::accumulate(pool.wall.begin(), pool.wall.end(), 0.);
    return JsonValue::object({{"bound_amount", amounts(bound)},
                              {"aggregates", JsonValue::array(std::move(particles))},
                              {"aggregate_amount", JsonValue::number(aggregate)},
                              {"total_amount", JsonValue::number(total)},
                              {"surface_density", amounts(densities)},
                              {"activity", amounts(activities)},
                              {"thickness", amounts(thickness)},
                              {"wall_amount", amounts(pool.wall)},
                              {"wall_density", amounts(wall_density)},
                              {"wall_faces", JsonValue::array(std::move(keys))},
                              {"mobile_amount", JsonValue::number(mobile)}});
  }
  throw ModelError("no coating for signal '" + signal.name + "'");
}
}  // namespace microsimulator::detail
