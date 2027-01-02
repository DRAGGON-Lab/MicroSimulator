#include "microsimulator/model.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <limits>
#include <numbers>
#include <stdexcept>
#include <system_error>
#include <tuple>
#include <type_traits>
#include <unordered_set>

#include "core/cell_bonds.hpp"
#include "core/cell_contact_plan.hpp"
#include "core/crowding.hpp"
#include "core/division.hpp"
#include "core/flow_grid.hpp"
#include "core/fluid_contact.hpp"
#include "core/matrix.hpp"
#include "core/model_access.hpp"
#include "core/model_documents.hpp"
#include "core/nearness.hpp"
#include "core/random.hpp"
#include "core/shedding.hpp"
#include "core/step_rollback.hpp"
#include "core/well_posed.hpp"
#include "microsimulator/checkpoint_file.hpp"

namespace microsimulator {
namespace {

using detail::anchor_names;
using detail::DeviceFlow;
using detail::division_length_name;
using detail::DrawKey;
using detail::DrawPurpose;

// Whether the engine keeps a property for itself.
[[nodiscard]] bool is_kept(std::string_view name) {
  return name == division_length_name || std::ranges::contains(anchor_names, name);
}

constexpr std::array<GridFace, 6> faces{GridFace::x_lower, GridFace::x_upper, GridFace::y_lower,
                                        GridFace::y_upper, GridFace::z_lower, GridFace::z_upper};

// Whether what the ports hold drives any flow between them.
[[nodiscard]] bool ports_drive(std::span<const FlowPort> ports) {
  std::optional<float> held;
  for (const auto& port : ports) {
    if (port.kind == FlowPortKind::speed || (held.has_value() && *held != port.value)) {
      return true;
    }
    held = port.value;
  }
  return false;
}

void add_name(std::vector<std::string>& names, const std::string& name) {
  if (std::ranges::find(names, name) == names.end()) {
    names.push_back(name);
  }
}

[[nodiscard]] std::size_t index_of(const std::vector<std::string>& names, const std::string& name) {
  return static_cast<std::size_t>(std::ranges::find(names, name) - names.begin());
}

// Adds every species and property an expression reads to the tables.
void collect(const Expr& expression, SymbolTable& symbols) {
  if (expression.operation() == RateOp::species) {
    add_name(symbols.species, expression.symbol());
  } else if (expression.operation() == RateOp::property) {
    add_name(symbols.properties, expression.symbol());
  }
  for (const auto& operand : expression.operands()) {
    collect(operand, symbols);
  }
}

using detail::strain_path;

// Checks one declared expression, and says where it was declared, in words
// and as a document path,
// when it cannot run. Only the rates of a step may read the volume change.
void check(const Expr& expression, const SymbolTable& symbols, bool in_step,
           const std::string& where, const std::string& path) {
  const auto fail = [&](const std::string& why) { throw ModelError(where + ": " + why, path); };
  const auto visit = [&](const auto& self, const Expr& node) -> void {
    switch (node.operation()) {
      case RateOp::signal:
        if (std::ranges::find(symbols.signals, node.symbol()) == symbols.signals.end()) {
          fail("it reads signal '" + node.symbol() + "', which no device carries");
        }
        break;
      case RateOp::cell_volume_change_rate:
        if (!in_step) {
          fail("it reads the volume change rate, which exists only inside a step's rates");
        }
        break;
      default:
        break;
    }
    for (const auto& operand : node.operands()) {
      self(self, operand);
    }
  };
  visit(visit, expression);
}

// One expression for all strains from each strain's own: the rule of the
// strain a cell belongs to, and `otherwise` for a strain that states none.
[[nodiscard]] Expr by_strain(const std::vector<std::optional<Expr>>& rules, const Expr& otherwise) {
  if (rules.size() == 1) {
    return rules[0].value_or(otherwise);
  }
  Expr result = otherwise;
  for (std::size_t strain = rules.size(); strain-- > 0;) {
    if (rules[strain].has_value()) {
      result = select(cell::type == static_cast<float>(strain), *rules[strain], result);
    }
  }
  return result;
}

// A kind of matrix that the cells of a strain shed, and the output of the
// rules that holds its rate.
struct SheddingRule {
  std::size_t strain;
  std::size_t matrix;
  std::size_t output;
};

// One particle that a cell sheds in this step, under one of the rules.
struct ShedParticle {
  CellId cell;
  std::size_t matrix;
  std::size_t item;
  std::uint32_t particle;
};

// The mean speed into the device, in µm per second, from which the medium
// outside a port that holds a pressure is the inlet medium alone: 1 µm a
// minute, which is slow beside the flow of a channel.
constexpr double media_blend_speed = 1.0 / 60.0;

// The most particles that a cell sheds in a step under one rule, and how many
// places are tried for each.
constexpr std::uint32_t max_particles_shed = 1000;
constexpr std::uint32_t shedding_attempts = 8;

template <typename Symbol>
[[nodiscard]] const Expr* find_rule(const std::vector<std::pair<Symbol, Expr>>& rules,
                                    const std::string& name) {
  for (const auto& [symbol, expression] : rules) {
    if (symbol.name == name) {
      return &expression;
    }
  }
  return nullptr;
}

[[nodiscard]] std::filesystem::path periodic_path(const std::filesystem::path& output,
                                                  std::uint64_t step) {
  auto stem = output.filename().string();
  constexpr std::string_view suffix = ".json";
  if (stem.ends_with(suffix)) {
    stem.resize(stem.size() - suffix.size());
  }
  std::array<char, 32> digits{};
  std::snprintf(digits.data(), digits.size(), "%08llu", static_cast<unsigned long long>(step));
  return output.parent_path() / (stem + ".step-" + digits.data() + std::string(suffix));
}

}  // namespace

GrowthLoadResponse linear_load(float stall_load, float free_load) {
  const GrowthLoadResponse response{
      .law = GrowthLoadLaw::linear,
      .sensitivity = 0.0F,
      .free_load = free_load,
      .stall_load = stall_load,
  };
  validate_growth_load_response(response);
  return response;
}

GrowthLoadResponse exponential_load(float sensitivity) {
  const GrowthLoadResponse response{
      .law = GrowthLoadLaw::exponential,
      .sensitivity = sensitivity,
      .free_load = 0.0F,
      .stall_load = 1.0F,
  };
  validate_growth_load_response(response);
  return response;
}

struct Model::Impl {
  // A transition that fires on a condition, and where its flag is among the
  // rule outputs.
  struct ConditionTransition {
    std::size_t strain{0};
    std::size_t transition{0};
    std::size_t output{0};
  };

  ModelDefinition definition;
  Backend backend;
  SymbolTable symbols;
  std::vector<std::string> strain_names;
  std::optional<Simulation> simulation;

  CellRulePlan rules;
  std::optional<std::size_t> growth_output;
  std::optional<std::size_t> removal_output;
  std::optional<std::size_t> division_output;
  std::vector<ConditionTransition> condition_transitions;
  std::vector<SheddingRule> shedding_rules;
  // The signal each degradation output removes.
  std::vector<std::pair<std::size_t, std::size_t>> degradation_outputs;
  // Whether a strain slows diffusion in a model that carries signals.
  bool slowed_diffusion{false};
  // Evaluated for the cells that are about to move.
  CellRulePlan motility;
  std::optional<std::size_t> swimming_output;
  std::optional<std::size_t> tumbling_output;
  ReactionPlan reactions;
  CellRulePlan assignments;
  std::vector<std::size_t> assigned_species;
  // The farthest reach of the changes of strain on contact, zero where no
  // strain changes on contact.
  float contact_reach{0.0F};
  std::optional<std::size_t> division_property;
  // The first of the three anchor properties.
  std::optional<std::size_t> anchor_property;

  DeviceFlow flow{DeviceFlow::none};
  std::vector<FlowPort> ports;
  // What each port states: its side, its speed or pressure and their
  // schedule, and what stands outside it. Which solver drives the flow.
  std::vector<Port> stated_ports;
  FlowSolverKind flow_solver{FlowSolverKind::shallow};
  std::vector<FlowPortState> port_states;
  // Whether a port's speed or pressure changes over time, and the flows that
  // any values of the ports combine. The basis is empty until a flow is
  // solved through scheduled ports.
  // The concentration of every signal in each reservoir, in the order of
  // the environment's reservoirs, and for each port the reservoir it opens
  // onto, or the count of reservoirs for a port that opens onto none.
  std::vector<std::vector<double>> reservoir_levels;
  std::vector<std::size_t> port_reservoirs;
  bool scheduled_ports{false};
  FlowPortBasis port_basis;
  // What the cells exerted on the fluid when the flow was last solved, as the
  // solver took it and as the deposit held it, and the steps since.
  FlowDrag solved_drag;
  std::vector<float> solved_deposit;
  std::uint64_t steps_since_flow{0};
  bool scheduled_inlets{false};

  std::optional<ContactDynamicsParameters> dynamics;
  detail::BondRules bond_rules;
  std::vector<CellBond> bonds;
  detail::MatrixState matrix;

  std::uint64_t completed_steps{0};
  // The run the model was built from, when it was built from one.
  std::optional<RunDefinition> run;
  StepReport last;

  Impl(ModelDefinition declared, Backend chosen)
      : definition(std::move(declared)), backend(chosen) {
  }

  [[nodiscard]] const StrainRules& strain(std::size_t index) const {
    return definition.strains[index].rules();
  }

  // The device's fluid in the engine's units.
  [[nodiscard]] detail::FluidUnits fluid() const {
    return detail::fluid_units(definition.environment.fluid(), seconds_per(definition.time_unit));
  }

  void validate_definition() const;
  void declare_symbols();
  void check_references() const;
  void check_well_posed() const;
  void build();
  void compile();
  void assemble_simulation();
  // What the ports of the device state, and whether they follow schedules,
  // which the first solve of the flow already depends on.
  void classify_flow() {
    const auto& device = definition.environment.device();
    const auto stated = detail::device_ports(device);
    stated_ports.assign(stated.begin(), stated.end());
    const auto* layout = std::get_if<Layout>(&device);
    flow_solver = layout != nullptr && layout->resolved_flow ? FlowSolverKind::resolved
                                                             : FlowSolverKind::shallow;
    if (matrix.viscous && flow_solver == FlowSolverKind::resolved)
      throw ModelError("EPS viscosity requires shallow CPU flow");
    scheduled_ports = std::ranges::any_of(
        stated_ports, [](const Port& port) { return !port.schedule.constant(); });
  }
  void adopt(const SimulationCheckpoint& checkpoint);
  void add_founders();
  // Adds a cell of a strain, with what the strain's rules give a new cell.
  void add_founder(std::size_t index, const Founder& founder);
  // The particles of matrix that cells shed over a step, by the rates in
  // `values`, and their places beside the cells.
  [[nodiscard]] std::vector<ShedParticle> matrix_to_shed(std::span<const float> values,
                                                         float dt) const;
  void shed_matrix(std::vector<ShedParticle> shed);
  void set_boundaries(SignalGridSpec& spec, double time) const;
  void apply_inlets();
  void apply_assignments();
  void refresh_medium(std::span<const float> values);
  [[nodiscard]] std::vector<float> volumes_per_biomass(const DepositCells& cells,
                                                       const WorldState& bodies) const;
  // The cells of the model as a deposit takes them, in slot order.
  [[nodiscard]] DepositCells deposit_cells(const WorldState& bodies) const;
  // Sets what the next contact step takes from the grid around each cell:
  // what crowding multiplies the fluid's drag by, and the fluid's velocity,
  // averaged as the cell's force on the fluid is spread.
  // Turns the cells that tumble over `dt` and gives the speed at which each
  // cell swims, by slot, or nothing where no strain swims.
  [[nodiscard]] std::vector<float> steer_cells(float dt);
  void sample_surroundings(ContactDynamicsParameters& motion, const WorldState& bodies);
  // Plays the reactions of every cell out over `dt`.
  void react(float dt);
  // Solves the device's flow with what its cells exert on it.
  void solve_flow(const FlowDrag& cells);
  // The flow through the ports of a layout's grid, with what cells exert.
  void solve_ports(SignalGridSpec& spec, const FlowDrag& cells);
  // The flow the ports' present values combine from the solved basis.
  void combine_ports(SignalGridSpec& spec);
  // Takes up the coupling of cells and flow where a checkpoint left it: the
  // steps since the flow was solved, what the cells exerted on it then, and
  // what its ports hold.
  void restore_flow(const JsonValue& held);
  // What the ports last carried and hold at present.
  [[nodiscard]] JsonValue fluid_json() const;
  // Gives the ports the speeds and pressures of the present time, and the
  // device the flow they drive.
  void apply_ports();
  // Gives the grid's boundaries the media of the present time.
  void push_boundaries();
  // The volume each port carries into the device per unit of time, from the
  // velocity field of `spec`: none where it has no field.
  // What each port carries into the device, and the open area it crosses.
  struct PortFlow {
    double flux{0.0};
    double area{0.0};
  };
  [[nodiscard]] std::vector<PortFlow> port_flows(const SignalGridSpec& spec) const;
  // Each reservoir's concentrations as the model begins with them.
  void fill_reservoirs();
  // The liquid each reservoir's overflow carries off per unit of time, and
  // zero for one whose ports and feed balance to the accuracy of the flow.
  // Throws ModelError for a step of `dt` that a reservoir cannot supply.
  [[nodiscard]] std::vector<double> reservoir_overflows(float dt) const;
  // Gives each reservoir what its feed and its ports carried over a step of
  // `dt`, and takes what its overflow carried off.
  void advance_reservoirs(float dt, std::span<const double> overflows, const StepReport& report);
  // Deposits what the last contact step's cells exert on the fluid, and
  // solves the flow again when it is due.
  void couple_flow(const WorldState& bodies, const ContactDynamicsResult& motion,
                   std::span<const float> swim_speeds, StepReport& report);
  void divide(CellId parent_id, detail::BondDivisions& divisions);
  void settle_daughter(CellId id, const CellSnapshot& parent);
  [[nodiscard]] float division_target(const StrainRules& rules, CellId id, float length) const;
  void step(float dt);
};

void Model::Impl::validate_definition() const {
  if (definition.name.empty()) {
    throw ModelError("a model needs a name");
  }
  const auto device_ports = detail::device_ports(definition.environment.device());
  for (std::size_t port = 0; port < device_ports.size(); ++port) {
    try {
      device_ports[port].schedule.validate();
    } catch (const ModelError& error) {
      throw ModelError(error.what(),
                       ".environment.device.ports[" + std::to_string(port) + "].schedule");
    }
  }
  if (definition.strains.size() >
      static_cast<std::size_t>(std::numeric_limits<std::int32_t>::max())) {
    throw ModelError("a model holds too many strains");
  }
  if (definition.founders.size() != definition.strains.size()) {
    throw ModelError("a model needs one list of founders per strain");
  }
  std::unordered_set<std::string> names;
  for (std::size_t index = 0; index < definition.strains.size(); ++index) {
    const auto& entry = definition.strains[index];
    if (!names.insert(entry.name()).second) {
      throw ModelError("strain '" + entry.name() + "' is named twice", strain_path(index, "name"));
    }
  }
  for (std::size_t index = 0; index < definition.strains.size(); ++index) {
    const auto& rules = definition.strains[index].rules();
    if (rules.division_length.has_value() && rules.division_condition.has_value()) {
      throw ModelError(
          "strain '" + rules.name + "' states both a length and a condition for division",
          strain_path(index, "divisionCondition"));
    }
    if (rules.division_fraction.has_value()) {
      try {
        validate_division_fraction(*rules.division_fraction);
      } catch (const ModelError& error) {
        throw ModelError("strain '" + rules.name + "': " + error.what(),
                         strain_path(index, "divisionFraction"));
      }
    }
    for (std::size_t item = 0; item < rules.transitions.size(); ++item) {
      const auto& [target, trigger] = rules.transitions[item];
      const auto path = strain_path(index, "transitions") + "[" + std::to_string(item) + "]";
      if (!names.contains(target)) {
        throw ModelError("strain '" + rules.name + "' becomes '" + target +
                             "', which the model does not inoculate",
                         path + ".target");
      }
      for (const auto& neighbor : trigger.neighbors) {
        if (!names.contains(neighbor)) {
          throw ModelError("strain '" + rules.name + "' responds to contact with '" + neighbor +
                               "', which the model does not inoculate",
                           path + ".neighbors");
        }
      }
    }
    if (rules.joint_strength > 0.0F) {
      const auto refuse = [&](const char* why) {
        throw ModelError("strain '" + rules.name + "' grows in chains, " + why,
                         strain_path(index, "jointStrength"));
      };
      if (!definition.mechanics.has_value()) {
        refuse("which needs the model's mechanics");
      }
      if (rules.division_axis != DivisionAxis::same) {
        refuse("so its daughters must keep their parent's axis");
      }
      if (rules.tumbling.has_value()) {
        refuse("so its cells cannot tumble");
      }
    }
    for (std::size_t item = 0; item < rules.shedding.size(); ++item) {
      const auto& matrix = rules.shedding[item].first;
      const auto refuse = [&](const std::string& why) {
        throw ModelError("strain '" + rules.name + "' sheds '" + matrix + "', " + why,
                         strain_path(index, "shedding") + "[" + std::to_string(item) + "].name");
      };
      if (!names.contains(matrix)) {
        refuse("which the model does not inoculate");
      }
      if (matrix == rules.name) {
        refuse("which is itself");
      }
      if (!definition.mechanics.has_value()) {
        refuse("which needs the model's mechanics");
      }
    }
    for (std::size_t item = 0; item < rules.cohesion.size(); ++item) {
      const auto& target = rules.cohesion[item].first;
      const auto path = strain_path(index, "cohesion") + "[" + std::to_string(item) + "].name";
      if (!names.contains(target)) {
        throw ModelError("strain '" + rules.name + "' holds on to '" + target +
                             "', which the model does not inoculate",
                         path);
      }
      if (!definition.mechanics.has_value()) {
        throw ModelError("strain '" + rules.name +
                             "' holds on to other cells, which needs the model's mechanics",
                         path);
      }
      for (std::size_t other = 0; other < index; ++other) {
        const auto& earlier = definition.strains[other].rules();
        if (earlier.name == target &&
            std::ranges::contains(earlier.cohesion, rules.name,
                                  &std::pair<std::string, float>::first)) {
          throw ModelError("strains '" + target + "' and '" + rules.name +
                               "' both state how hard they hold on to each other",
                           path);
        }
      }
    }
  }
  if (definition.degradation_interval == 0) {
    throw ModelError("degradation must be refreshed at least every step",
                     ".numerics.degradation.interval");
  }
  // A document holds these counts as integers every JSON reader keeps exact.
  constexpr std::uint64_t largest_count = (std::uint64_t{1} << 53U) - 1U;
  if (definition.flow_resolve_interval > largest_count ||
      definition.degradation_interval > largest_count ||
      definition.reserved_capacity > largest_count) {
    throw ModelError("a step interval or reserved capacity must be at most 2^53 - 1");
  }
  if (definition.time_step.has_value() &&
      !(std::isfinite(*definition.time_step) && *definition.time_step > 0.0F)) {
    throw ModelError("a model's time step must be positive and finite", ".numerics.timeStep");
  }
  if (!definition.extensions_required.empty()) {
    throw ModelError("the model requires extension '" + definition.extensions_required.front() +
                         "', which this engine does not implement",
                     ".extensionsRequired[0]");
  }
  for (std::size_t index = 0; index < definition.strains.size(); ++index) {
    const auto& rules = definition.strains[index].rules();
    const auto reject_reserved = [&](const std::string& name, std::string_view member) {
      if (is_kept(name)) {
        throw ModelError("strain '" + rules.name + "' sets property '" + name +
                             "', which the engine keeps for itself",
                         strain_path(index, member));
      }
    };
    for (const auto& [property, value] : rules.initial_properties) {
      reject_reserved(property.name, "initialProperties");
    }
    for (const auto& group : rules.partitions) {
      for (const auto& property : group) {
        reject_reserved(property.name, "partitions");
        if (std::ranges::find(rules.shares, property.name, &Property::name) != rules.shares.end()) {
          throw ModelError("strain '" + rules.name + "' both copies and shares out '" +
                               property.name + "' at division",
                           strain_path(index, "shares"));
        }
      }
    }
    for (const auto& property : rules.shares) {
      reject_reserved(property.name, "shares");
    }
    for (const auto& reaction : rules.reactions) {
      if (reaction.changes.empty()) {
        throw ModelError("a reaction of strain '" + rules.name + "' changes nothing",
                         strain_path(index, "reactions"));
      }
      for (const auto& [property, amount] : reaction.changes) {
        reject_reserved(property.name, "reactions");
        if (!std::isfinite(amount) || amount != std::round(amount)) {
          throw ModelError("a reaction of strain '" + rules.name + "' changes '" + property.name +
                               "' by an amount that is not a whole number",
                           strain_path(index, "reactions"));
        }
      }
    }
    for (const auto& founder : definition.founders[index]) {
      for (const auto& [property, value] : founder.properties) {
        reject_reserved(property.name, "founders");
      }
    }
  }
  if (!std::isfinite(definition.degradation_radius) || definition.degradation_radius <= 0.0F) {
    throw ModelError("the degradation averaging radius must be positive and finite",
                     ".degradation.averagingRadius");
  }
}

void Model::Impl::declare_symbols() {
  symbols = {};
  strain_names.clear();
  for (const auto& [signal, medium] : definition.environment.media()) {
    add_name(symbols.signals, signal.name);
  }
  bool draws_division_length = false;
  for (const auto& entry : definition.strains) {
    draws_division_length = draws_division_length || entry.rules().division_length.has_value();
  }
  if (draws_division_length) {
    division_property = symbols.properties.size();
    symbols.properties.emplace_back(division_length_name);
  }
  if (std::ranges::any_of(definition.strains,
                          [](const Strain& entry) { return entry.rules().anchors; })) {
    anchor_property = symbols.properties.size();
    for (const auto name : anchor_names) {
      symbols.properties.emplace_back(name);
    }
  }
  for (std::size_t index = 0; index < definition.strains.size(); ++index) {
    const auto& rules = strain(index);
    strain_names.push_back(rules.name);
    for (const auto& [species, value] : rules.initial_species) {
      add_name(symbols.species, species.name);
    }
    for (const auto& [species, rate] : rules.expression) {
      add_name(symbols.species, species.name);
      collect(rate, symbols);
    }
    for (const auto& [species, value] : rules.assignment) {
      add_name(symbols.species, species.name);
      collect(value, symbols);
    }
    for (const auto& [species, factor] : rules.inheritance) {
      add_name(symbols.species, species.name);
    }
    for (const auto& [property, value] : rules.initial_properties) {
      add_name(symbols.properties, property.name);
    }
    for (const auto& group : rules.partitions) {
      for (const auto& property : group) {
        add_name(symbols.properties, property.name);
      }
    }
    for (const auto& property : rules.shares) {
      add_name(symbols.properties, property.name);
    }
    for (const auto& reaction : rules.reactions) {
      for (const auto& [property, amount] : reaction.changes) {
        add_name(symbols.properties, property.name);
      }
      collect(reaction.propensity, symbols);
    }
    for (const auto& [signal, rate] : rules.exchange) {
      collect(rate, symbols);
    }
    for (const auto& [signal, rate] : rules.degradation) {
      collect(rate, symbols);
    }
    for (const auto& [matrix, rate] : rules.shedding) {
      collect(rate, symbols);
    }
    for (const auto* rule : {&rules.growth, &rules.swimming, &rules.tumbling,
                             &rules.division_condition, &rules.death}) {
      if (rule->has_value()) {
        collect(**rule, symbols);
      }
    }
    for (const auto& [target, trigger] : rules.transitions) {
      if (trigger.condition.has_value()) {
        collect(*trigger.condition, symbols);
      }
    }
    for (const auto& founder : definition.founders[index]) {
      for (const auto& [species, level] : founder.species) {
        add_name(symbols.species, species.name);
      }
      for (const auto& [property, value] : founder.properties) {
        add_name(symbols.properties, property.name);
      }
    }
  }
  if (definition.environment.removal().has_value()) {
    collect(*definition.environment.removal(), symbols);
  }
}

void Model::Impl::check_references() const {
  for (std::size_t index = 0; index < definition.references.size(); ++index) {
    const auto& reference = definition.references[index];
    const std::vector<std::string>* names = nullptr;
    switch (reference.subject) {
      case ReferenceSubject::model:
        continue;
      case ReferenceSubject::strain:
        names = &strain_names;
        break;
      case ReferenceSubject::signal:
        names = &symbols.signals;
        break;
      case ReferenceSubject::species:
        names = &symbols.species;
        break;
      case ReferenceSubject::property:
        names = &symbols.properties;
        break;
    }
    if (std::ranges::find(*names, reference.name) == names->end()) {
      throw ModelError(
          "a reference names '" + reference.name + "', which the model does not declare",
          ".references[" + std::to_string(index) + "].subject.name");
    }
  }
}

void Model::Impl::check_well_posed() const {
  detail::ModelNames names{
      .signals = symbols.signals, .species = symbols.species, .properties = {}};
  std::ranges::copy_if(symbols.properties, std::back_inserter(names.properties),
                       [](const std::string& name) { return !is_kept(name); });
  if (auto issues = detail::ill_posed(definition, names, backend.experimental_cell_adhesion,
                                      backend.experimental_eps);
      !issues.empty()) {
    throw IllPosedModelError(std::move(issues));
  }
}

void Model::Impl::build() {
  validate_definition();
  declare_symbols();
  check_references();
  bond_rules = detail::adhesion_proteins(definition, symbols, backend);
  matrix.configure(definition, backend, bond_rules);
  assemble_simulation();
  compile();
  add_founders();
  if (simulation->has_signal_grid()) {
    try {
      static_cast<void>(simulation->fluid_contacts());
    } catch (const std::exception& error) {
      throw ModelError(
          std::string("a founder lies where the device's signals cannot be sampled: ") +
          error.what());
    }
  }
  check_well_posed();
  apply_assignments();
  simulation->validate();
}

void Model::Impl::compile() {
  if (!matrix.pools.empty()) {
    matrix.locate_faces(simulation->signal_grid()->spec(), ports);
  }
  const auto strain_count = definition.strains.size();
  const auto said = [&](std::size_t index, const std::string& verb) {
    return "strain '" + strain(index).name + "' " + verb;
  };
  const auto carried = [&](const Signal& signal, std::size_t index, const std::string& verb) {
    if (std::ranges::find(symbols.signals, signal.name) == symbols.signals.end()) {
      throw ModelError(said(index, verb) + " signal '" + signal.name + "', which no device carries",
                       strain_path(index, verb == "exchanges" ? "exchange" : "degradation"));
    }
  };

  // The rates of a step: each species' rate of change and each signal's
  // exchange with the cells.
  constexpr bool rate = true;
  ExprCompiler rate_compiler(symbols);
  std::vector<std::uint32_t> species_outputs;
  for (const auto& species : symbols.species) {
    std::vector<std::optional<Expr>> per_strain(strain_count);
    for (std::size_t index = 0; index < strain_count; ++index) {
      if (const auto* rule = find_rule(strain(index).expression, species)) {
        check(*rule, symbols, rate, said(index, "expresses '" + species + "'"),
              strain_path(index, "expression"));
        per_strain[index] = *rule;
      }
    }
    species_outputs.push_back(rate_compiler.add(by_strain(per_strain, Expr(0.0F))));
  }
  std::vector<std::uint32_t> signal_outputs;
  for (std::size_t index = 0; index < strain_count; ++index) {
    for (const auto& [signal, rule] : strain(index).exchange) {
      carried(signal, index, "exchanges");
    }
    for (const auto& [signal, rule] : strain(index).degradation) {
      carried(signal, index, "degrades");
    }
  }
  for (const auto& signal : symbols.signals) {
    std::vector<std::optional<Expr>> per_strain(strain_count);
    for (std::size_t index = 0; index < strain_count; ++index) {
      if (const auto* rule = find_rule(strain(index).exchange, signal)) {
        check(*rule, symbols, rate, said(index, "exchanges '" + signal + "'"),
              strain_path(index, "exchange"));
        per_strain[index] = *rule;
      }
    }
    signal_outputs.push_back(rate_compiler.add(by_strain(per_strain, Expr(0.0F))));
  }
  if (!symbols.signals.empty() || !symbols.species.empty()) {
    simulation->set_rate_plan(RatePlan(symbols.species.size(), symbols.signals.size(),
                                       symbols.properties.size(), rate_compiler.take_instructions(),
                                       std::move(species_outputs), std::move(signal_outputs)));
  }

  // What is decided for each cell before a step.
  constexpr bool rule = false;
  ExprCompiler compiler(symbols);
  std::vector<std::uint32_t> outputs;
  const auto emit = [&](const Expr& expression) {
    outputs.push_back(compiler.add(expression));
    return outputs.size() - 1;
  };

  std::vector<std::optional<Expr>> growth(strain_count);
  std::vector<std::optional<Expr>> death(strain_count);
  std::vector<std::optional<Expr>> division(strain_count);
  bool grows = false;
  bool dies = definition.environment.removal().has_value();
  bool divides = false;
  for (std::size_t index = 0; index < strain_count; ++index) {
    const auto& rules = strain(index);
    if (rules.growth.has_value()) {
      check(*rules.growth, symbols, rule, said(index, "grows"), strain_path(index, "growth"));
      growth[index] = rules.growth;
      grows = true;
    }
    if (rules.death.has_value()) {
      check(*rules.death, symbols, rule, said(index, "dies"), strain_path(index, "death"));
      death[index] = rules.death;
      dies = true;
    }
    if (rules.division_length.has_value()) {
      division[index] = cell::length > Property{std::string(division_length_name)};
      divides = true;
    } else if (rules.division_condition.has_value()) {
      check(*rules.division_condition, symbols, rule, said(index, "divides"),
            strain_path(index, "divisionCondition"));
      division[index] = rules.division_condition;
      divides = true;
    }
  }
  if (grows) {
    growth_output = emit(by_strain(growth, Expr(0.0F)));
  }
  if (dies) {
    Expr removal = by_strain(death, Expr(0.0F));
    if (const auto& everywhere = definition.environment.removal(); everywhere.has_value()) {
      check(*everywhere, symbols, rule, "the device removes cells", ".environment.removal");
      removal = *everywhere || removal;
    }
    removal_output = emit(removal);
  }
  if (divides) {
    division_output = emit(by_strain(division, Expr(0.0F)));
  }
  for (std::size_t index = 0; index < strain_count; ++index) {
    const auto& transitions = strain(index).transitions;
    for (std::size_t transition = 0; transition < transitions.size(); ++transition) {
      const auto& [target, trigger] = transitions[transition];
      if (trigger.condition.has_value()) {
        check(*trigger.condition, symbols, rule, said(index, "becomes '" + target + "'"),
              strain_path(index, "transitions"));
        condition_transitions.push_back({index, transition, emit(*trigger.condition)});
      } else {
        contact_reach = std::max(contact_reach, trigger.reach);
      }
    }
  }
  for (std::size_t index = 0; index < strain_count; ++index) {
    for (const auto& [matrix, rate] : strain(index).shedding) {
      check(rate, symbols, rule, said(index, "sheds '" + matrix + "'"),
            strain_path(index, "shedding"));
      shedding_rules.push_back({index, index_of(strain_names, matrix), emit(rate)});
    }
  }
  for (std::size_t index = 0; index < strain_count; ++index) {
    slowed_diffusion |= !symbols.signals.empty() && strain(index).diffusion_inside < 1.0F;
  }
  for (std::size_t signal = 0; signal < symbols.signals.size(); ++signal) {
    std::vector<std::optional<Expr>> per_strain(strain_count);
    bool any = false;
    for (std::size_t index = 0; index < strain_count; ++index) {
      if (const auto* found = find_rule(strain(index).degradation, symbols.signals[signal])) {
        check(*found, symbols, rule, said(index, "degrades '" + symbols.signals[signal] + "'"),
              strain_path(index, "degradation"));
        per_strain[index] = *found;
        any = true;
      }
    }
    if (any) {
      degradation_outputs.emplace_back(signal, emit(by_strain(per_strain, Expr(0.0F))));
    }
  }
  rules = CellRulePlan(symbols.species.size(), symbols.signals.size(), symbols.properties.size(),
                       compiler.take_instructions(), std::move(outputs));

  ExprCompiler motility_compiler(symbols);
  std::vector<std::uint32_t> motility_outputs;
  const auto compile_motility = [&](std::optional<Expr> StrainRules::* member,
                                    const std::string& verb, const std::string& name) {
    std::vector<std::optional<Expr>> per_strain(strain_count);
    bool any = false;
    for (std::size_t index = 0; index < strain_count; ++index) {
      if (const auto& found = strain(index).*member; found.has_value()) {
        if (!definition.mechanics.has_value()) {
          throw ModelError(said(index, verb + ", and a model without mechanics moves no cells"),
                           strain_path(index, name));
        }
        check(*found, symbols, rule, said(index, verb), strain_path(index, name));
        per_strain[index] = found;
        any = true;
      }
    }
    if (!any) {
      return std::optional<std::size_t>{};
    }
    motility_outputs.push_back(motility_compiler.add(by_strain(per_strain, Expr(0.0F))));
    return std::optional{motility_outputs.size() - 1};
  };
  swimming_output = compile_motility(&StrainRules::swimming, "swims", "swimming");
  tumbling_output = compile_motility(&StrainRules::tumbling, "tumbles", "tumbling");
  motility = CellRulePlan(symbols.species.size(), symbols.signals.size(), symbols.properties.size(),
                          motility_compiler.take_instructions(), std::move(motility_outputs));

  ExprCompiler propensity_compiler(symbols);
  std::vector<std::uint32_t> propensities;
  std::vector<std::vector<CountChange>> changes;
  for (std::size_t index = 0; index < strain_count; ++index) {
    for (const auto& reaction : strain(index).reactions) {
      check(reaction.propensity, symbols, rule, said(index, "reacts"),
            strain_path(index, "reactions"));
      std::vector<std::optional<Expr>> per_strain(strain_count);
      per_strain[index] = reaction.propensity;
      propensities.push_back(propensity_compiler.add(by_strain(per_strain, Expr(0.0F))));
      auto& change = changes.emplace_back();
      for (const auto& [property, amount] : reaction.changes) {
        change.push_back(
            {.property = static_cast<std::uint32_t>(index_of(symbols.properties, property.name)),
             .amount = amount});
      }
    }
  }
  reactions = ReactionPlan(
      CellRulePlan(symbols.species.size(), symbols.signals.size(), symbols.properties.size(),
                   propensity_compiler.take_instructions(), std::move(propensities)),
      changes);

  ExprCompiler assignment_compiler(symbols);
  std::vector<std::uint32_t> assignment_outputs;
  for (std::size_t species = 0; species < symbols.species.size(); ++species) {
    const auto& name = symbols.species[species];
    std::vector<std::optional<Expr>> per_strain(strain_count);
    bool any = false;
    for (std::size_t index = 0; index < strain_count; ++index) {
      if (const auto* found = find_rule(strain(index).assignment, name)) {
        check(*found, symbols, rule, said(index, "reports '" + name + "'"),
              strain_path(index, "assignment"));
        if (find_rule(strain(index).expression, name) != nullptr) {
          throw ModelError(said(index, "both expresses and reports '" + name + "'"),
                           strain_path(index, "assignment"));
        }
        per_strain[index] = *found;
        any = true;
      }
    }
    if (any) {
      assigned_species.push_back(species);
      assignment_outputs.push_back(
          assignment_compiler.add(by_strain(per_strain, Expr(Species{name}))));
    }
  }
  assignments =
      CellRulePlan(symbols.species.size(), symbols.signals.size(), symbols.properties.size(),
                   assignment_compiler.take_instructions(), std::move(assignment_outputs));

  if (definition.mechanics.has_value()) {
    const auto& mechanics = *definition.mechanics;
    if (!std::isfinite(mechanics.axial_stiffness)) {
      throw ModelError("the axial stiffness of a cell must be finite");
    }
    dynamics = ContactDynamicsParameters{
        .surface_friction = definition.environment.surface().friction,
        .adhesion = definition.environment.surface().adhesion,
        .axial_stiffness = mechanics.axial_stiffness,
        .viscosity = fluid().viscosity,
        .contact_stiffness = mechanics.contact_stiffness,
        .wall_stiffness = mechanics.wall_stiffness,
        .overlap_tolerance = mechanics.overlap_tolerance,
        .max_iterations = mechanics.max_iterations,
        .growth = mechanics.load,
    };
    dynamics->adhesion.seed = definition.seed;
    for (const auto& [index, pool] : matrix.pools) {
      if (!pool.rule.wall) continue;
      dynamics->wall_materials.resize(symbols.signals.size());
      auto& wall = dynamics->wall_materials[index];
      wall = *pool.rule.wall;
      wall.seed = definition.seed ^ (0x9e3779b97f4a7c15ULL * (index + 1));
    }
    const auto strains = definition.strains.size();
    for (std::size_t index = 0; index < strains; ++index) {
      if (const auto strength = strain(index).joint_strength; strength > 0.0F) {
        dynamics->joint_strengths.resize(strains, 0.0F);
        dynamics->joint_strengths[index] = strength;
      }
      for (const auto& [target, force] : strain(index).cohesion) {
        const auto other =
            static_cast<std::size_t>(std::ranges::find(definition.strains, target, &Strain::name) -
                                     definition.strains.begin());
        dynamics->holds.resize(strains * strains, 0.0F);
        dynamics->holds[(index * strains) + other] = force;
        dynamics->holds[(other * strains) + index] = force;
      }
    }
    try {
      validate_contact_dynamics_parameters(*dynamics);
    } catch (const std::invalid_argument& error) {
      throw ModelError(error.what(), ".mechanics");
    }
  } else if (definition.environment.surface().adhesion.strength > 0.0F) {
    throw ModelError("adhesion needs mechanics, which solve the forces its links carry",
                     ".environment.surface.adhesion");
  }
  for (const auto& [signal, medium] : definition.environment.media()) {
    scheduled_inlets = scheduled_inlets || !medium.inlet.constant();
  }
  const auto& reservoirs = definition.environment.reservoirs();
  port_reservoirs.clear();
  for (const auto& reservoir : reservoirs) {
    for (const auto* levels : {&reservoir.initial, &reservoir.feed}) {
      for (const auto& [signal, level] : *levels) {
        if (index_of(symbols.signals, signal.name) == symbols.signals.size()) {
          throw ModelError("reservoir '" + reservoir.name + "' holds signal '" + signal.name +
                               "', which the device does not carry",
                           ".environment.reservoirs");
        }
      }
    }
  }
  if (reservoir_levels.empty()) {
    fill_reservoirs();
  }
  const auto device_ports = detail::device_ports(definition.environment.device());
  for (std::size_t port = 0; port < device_ports.size(); ++port) {
    const auto& stated = device_ports[port];
    const auto path = ".environment.device.ports[" + std::to_string(port) + "]";
    std::size_t reservoir = reservoirs.size();
    if (stated.reservoir.has_value()) {
      const auto found = std::ranges::find(reservoirs, *stated.reservoir, &Reservoir::name);
      if (found == reservoirs.end()) {
        throw ModelError("a port opens onto reservoir '" + *stated.reservoir +
                             "', which the environment does not hold",
                         path + ".reservoir");
      }
      if (!stated.media.empty()) {
        throw ModelError("a port onto a reservoir carries the reservoir's media", path);
      }
      reservoir = static_cast<std::size_t>(found - reservoirs.begin());
    }
    port_reservoirs.push_back(reservoir);
  }
  if (definition.flow_resolve_interval != 0) {
    if (flow == DeviceFlow::none) {
      throw ModelError("the flow can be re-solved only in a device that media flows through",
                       ".numerics.flow.resolveInterval");
    }
    if (flow == DeviceFlow::ports && !scheduled_ports && !ports_drive(ports)) {
      throw ModelError("the flow can be re-solved only where its ports drive it",
                       ".numerics.flow.resolveInterval");
    }
    if (!dynamics.has_value()) {
      throw ModelError(
          "re-solving the flow needs mechanics, which give the force of the fluid on each cell",
          ".numerics.flow.resolveInterval");
    }
  }
  const auto& feedback = definition.flow_feedback;
  const auto positive = [](float value) { return std::isfinite(value) && value > 0.0F; };
  if (!positive(definition.flow_tolerance)) {
    throw ModelError("the flow tolerance must be finite and positive", ".numerics.flow.tolerance");
  }
  if (!positive(feedback.averaging_radius)) {
    throw ModelError("the averaging radius must be finite and positive",
                     ".flowFeedback.averagingRadius");
  }
  if (!std::isfinite(feedback.hindrance) || feedback.hindrance < 0.0F) {
    throw ModelError("hindrance must be finite and not negative", ".flowFeedback.hindrance");
  }
  if (!positive(feedback.max_volume_fraction) || feedback.max_volume_fraction >= 1.0F) {
    throw ModelError("the largest volume fraction must lie between zero and one",
                     ".flowFeedback.maxVolumeFraction");
  }
  if (!std::isfinite(feedback.coupling_tolerance) || feedback.coupling_tolerance < 0.0F) {
    throw ModelError("the coupling tolerance must be finite and not negative",
                     ".flowFeedback.couplingTolerance");
  }
}

void Model::Impl::set_boundaries(SignalGridSpec& spec, double time) const {
  const auto& media = definition.environment.media();
  std::vector<float> entering;
  std::vector<float> leaving;
  for (const auto& [signal, medium] : media) {
    entering.push_back(medium.inlet.at(time));
    leaving.push_back(medium.outlet);
  }
  if (flow != DeviceFlow::ports) {
    return;
  }
  const auto flows = port_flows(spec);
  const auto blend = media_blend_speed * seconds_per(definition.time_unit);
  const auto in_chamber = std::holds_alternative<Chamber>(definition.environment.device());
  std::array<std::size_t, 6> patch_of_face{};
  for (const auto face : faces) {
    if (spec.boundary(face).kind == GridBoundaryKind::fixed) {
      spec.boundary(face).values = leaving;
    }
  }
  for (const auto& port : stated_ports) {
    auto& boundary = spec.boundary(port.side);
    auto& patch = boundary.patches.at(patch_of_face[static_cast<std::size_t>(port.side)]++);
    // Media enters where the port's flow runs into the device. A port that
    // states a speed says so itself. The inlet medium also stands at a side
    // of a chamber that is an inlet at rest, and diffuses in. The solved flow
    // says it for a port that holds a pressure, which cells may turn around,
    // so the medium outside goes from one to the other gradually.
    const auto index = static_cast<std::size_t>(&port - stated_ports.data());
    const auto held = ports[index].value;
    const auto& flow_through = flows[index];
    double share = 0.0;
    if (port.speed.has_value()) {
      share = held > 0.0F || (in_chamber && held == 0.0F) ? 1.0 : 0.0;
    } else if (flow_through.flux > 0.0) {
      share = std::min(1.0, flow_through.flux / (blend * flow_through.area));
    }
    patch.values.resize(entering.size());
    for (std::size_t signal = 0; signal < entering.size(); ++signal) {
      patch.values[signal] = static_cast<float>(std::lerp(
          static_cast<double>(leaving[signal]), static_cast<double>(entering[signal]), share));
    }
    if (index < port_reservoirs.size() && port_reservoirs[index] < reservoir_levels.size()) {
      // A reservoir stands just outside its ports whichever way they flow.
      const auto& levels = reservoir_levels[port_reservoirs[index]];
      for (std::size_t signal = 0; signal < patch.values.size(); ++signal) {
        patch.values[signal] = static_cast<float>(levels[signal]);
      }
      continue;
    }
    for (const auto& [signal, value] : port.media) {
      const auto index = index_of(symbols.signals, signal.name);
      if (index == symbols.signals.size()) {
        throw ModelError("a port carries signal '" + signal.name +
                         "', which the device does not carry");
      }
      patch.values[index] = value;
    }
  }
}

void Model::Impl::assemble_simulation() {
  const auto& environment = definition.environment;
  const auto with_grid = !symbols.signals.empty();
  const auto spacing =
      environment.spacing().value_or(detail::default_spacing(environment.device()));
  auto projection = detail::project_device(environment.device(), with_grid, spacing,
                                           static_cast<std::uint32_t>(symbols.signals.size()));
  flow = projection.flow;
  ports = projection.ports;
  classify_flow();

  simulation.emplace(SimulationOptions{
      .backend = backend,
      .reserved_capacity = definition.reserved_capacity,
      .species_count = symbols.species.size(),
      .property_count = symbols.properties.size(),
  });
  if (with_grid) {
    auto& spec = projection.grid;
    const auto& media = environment.media();
    spec.advection_scheme = environment.advection();
    spec.solver = environment.solver();
    for (std::size_t signal = 0; signal < media.size(); ++signal) {
      spec.diffusion[signal] = media[signal].second.diffusion;
    }
    set_boundaries(spec, 0.0);
    if (flow == DeviceFlow::ports) {
      const auto driven =
          std::ranges::any_of(ports, [](const FlowPort& port) { return port.value != 0.0F; });
      if (driven) {
        solve_ports(spec, {});
        // The media at each port follow the direction its flow takes.
        set_boundaries(spec, 0.0);
      }
    }
    std::vector<float> levels(spec.level_count(), 0.0F);
    const auto site_count = spec.site_count();
    for (std::size_t signal = 0; signal < media.size(); ++signal) {
      for (std::size_t site = 0; site < site_count; ++site) {
        if (!spec.solid_site(site)) {
          levels[(signal * site_count) + site] = media[signal].second.initial;
        }
      }
    }
    simulation->configure_signal_grid(spec, std::move(levels));
  }
  for (const auto& plane : projection.planes) {
    simulation->add_plane_constraint(plane);
  }
  for (const auto& sphere : projection.spheres) {
    simulation->add_sphere_constraint(sphere);
  }
  for (const auto& box : projection.boxes) {
    simulation->add_box_constraint(box);
  }
  for (const auto& cylinder : projection.cylinders) {
    simulation->add_cylinder_constraint(cylinder);
  }
}

void Model::Impl::adopt(const SimulationCheckpoint& checkpoint) {
  simulation.emplace(checkpoint, backend);
  const auto signal_count = simulation->signal_count();
  if (simulation->species_count() != symbols.species.size() ||
      simulation->property_count() != symbols.properties.size() ||
      signal_count != symbols.signals.size()) {
    throw CheckpointError("checkpoint state does not match the model it records");
  }
  const auto& environment = definition.environment;
  const auto spacing =
      environment.spacing().value_or(detail::default_spacing(environment.device()));
  // A device's flow and ports follow from its geometry, which a projection
  // without a grid does not lay out; the grid the checkpoint holds stands in.
  if (signal_count != 0) {
    const auto laid_out = detail::project_device(environment.device(), true, spacing,
                                                 static_cast<std::uint32_t>(signal_count));
    flow = laid_out.flow;
    ports = laid_out.ports;
    classify_flow();
  }
}

float Model::Impl::division_target(const StrainRules& rules, CellId id, float length) const {
  const auto drawn =
      detail::draw(*rules.division_length,
                   {.seed = definition.seed, .cell = id, .purpose = DrawPurpose::division_length});
  return rules.adds_length ? length + drawn : drawn;
}

void Model::Impl::add_founders() {
  for (std::size_t index = 0; index < definition.strains.size(); ++index) {
    for (const auto& founder : definition.founders[index]) {
      add_founder(index, founder);
    }
  }
}

void Model::Impl::add_founder(std::size_t index, const Founder& founder) {
  const auto& rules = strain(index);
  CellInit cell{
      .position = founder.position,
      .direction = founder.direction,
      .length = founder.length,
      .radius = founder.radius > 0.0F ? founder.radius : rules.radius,
      .growth_rate = 0.0F,
      .cell_type = static_cast<std::int32_t>(index),
      .fixed = founder.fixed,
      .species = {},
      .properties = {},
  };
  const auto id = simulation->add_cell(cell);
  const DrawKey key{.seed = definition.seed, .cell = id, .purpose = DrawPurpose::founder};
  std::vector<float> species(symbols.species.size(), 0.0F);
  for (const auto& [symbol, level] : rules.initial_species) {
    auto draw_key = key;
    draw_key.index = static_cast<std::uint32_t>(2 * index_of(symbols.species, symbol.name));
    species[index_of(symbols.species, symbol.name)] = detail::draw(level, draw_key);
  }
  for (const auto& [symbol, level] : founder.species) {
    species[index_of(symbols.species, symbol.name)] = level;
  }
  if (!species.empty()) {
    simulation->set_species(id, species);
  }
  std::vector<float> properties(symbols.properties.size(), 0.0F);
  for (const auto& [symbol, value] : rules.initial_properties) {
    auto draw_key = key;
    draw_key.index = static_cast<std::uint32_t>(
        2 * (symbols.species.size() + index_of(symbols.properties, symbol.name)));
    properties[index_of(symbols.properties, symbol.name)] = detail::draw(value, draw_key);
  }
  for (const auto& [symbol, value] : founder.properties) {
    properties[index_of(symbols.properties, symbol.name)] = value;
  }
  // A cell starts with a whole number of each kind of molecule.
  const auto count = [&](const Property& property) {
    auto& held = properties[index_of(symbols.properties, property.name)];
    held = std::max(0.0F, std::round(held));
  };
  for (const auto& reaction : rules.reactions) {
    for (const auto& [property, amount] : reaction.changes) {
      count(property);
    }
  }
  std::ranges::for_each(rules.shares, count);
  if (rules.division_length.has_value()) {
    const auto target = division_target(rules, id, founder.length);
    properties[*division_property] = target;
    // A founder longer than the length drawn for it starts at that
    // length, so that it does not divide before it has grown.
    if (!rules.adds_length && founder.length > target) {
      cell.length = std::max(target, 0.0F);
    }
  }
  // Resolve placement only at inoculation. A tilted rod is supported by
  // its lower cap, using the actual length after the founder draw.
  if (std::holds_alternative<Substrate>(definition.environment.device())) {
    const auto half_height =
        cell.radius + 0.5F * cell.length * std::abs(normalized(cell.direction).z);
    cell.position.z = std::max(cell.position.z, half_height);
  }
  if (cell.length != founder.length || cell.position.z != founder.position.z) {
    simulation->set_cell_geometry(id, cell.position, cell.direction, cell.length);
  }
  // A fixed founder is attached at a place drawn evenly from one of its tips
  // to the other. Its strain need not anchor, since it may become one that does.
  if (anchor_property.has_value() && founder.fixed) {
    const auto place = static_cast<float>(
        detail::draw_unit({.seed = definition.seed, .cell = id, .purpose = DrawPurpose::anchor}) -
        0.5);
    const auto anchor = cell.position + (normalized(cell.direction) *
                                         (place * (cell.length + (2.0F * cell.radius))));
    properties[*anchor_property] = anchor.x;
    properties[*anchor_property + 1] = anchor.y;
    properties[*anchor_property + 2] = anchor.z;
  }
  if (!properties.empty()) {
    simulation->set_properties(id, properties);
  }
}

void Model::Impl::apply_inlets() {
  if (!scheduled_inlets || !simulation->has_signal_grid()) {
    return;
  }
  push_boundaries();
}

void Model::Impl::push_boundaries() {
  auto spec = simulation->signal_grid()->spec();
  set_boundaries(spec, simulation->time());
  for (const auto face : faces) {
    const auto& boundary = spec.boundary(face);
    if (boundary.kind != GridBoundaryKind::fixed) {
      continue;
    }
    simulation->set_signal_boundary_values(face, boundary.values);
    for (std::size_t patch = 0; patch < boundary.patches.size(); ++patch) {
      simulation->set_signal_boundary_patch_values(face, patch, boundary.patches[patch].values);
    }
  }
}

void Model::Impl::apply_assignments() {
  if (assigned_species.empty() || simulation->cell_count() == 0) {
    return;
  }
  const auto values = simulation->evaluate_cell_rules(assignments);
  const auto& world = simulation->world();
  const auto species = world.species_state();
  const std::vector<CellId> ids(world.geometry_state().ids.begin(),
                                world.geometry_state().ids.end());
  std::vector<float> levels(species.levels.begin(), species.levels.end());
  const auto width = assigned_species.size();
  for (std::size_t cell = 0; cell < ids.size(); ++cell) {
    const auto row = std::span(levels).subspan(cell * species.species_count, species.species_count);
    for (std::size_t entry = 0; entry < width; ++entry) {
      row[assigned_species[entry]] = values[(cell * width) + entry];
    }
    simulation->set_species(ids[cell], row);
  }
}

void Model::Impl::refresh_medium(std::span<const float> values) {
  if ((degradation_outputs.empty() && !slowed_diffusion) ||
      completed_steps % definition.degradation_interval != 0) {
    return;
  }
  const auto& spec = simulation->signal_grid()->spec();
  const auto site_count = spec.site_count();
  auto cells = deposit_cells(simulation->world());
  const auto cell_count = cells.size();
  const auto width = rules.outputs().size();
  // A channel for each signal that cells degrade, then, where cells slow
  // diffusion, the volume they fill and that volume times their hindrance.
  const auto degraded = degradation_outputs.size();
  const auto channel_count = degraded + (slowed_diffusion ? 2 : 0);
  cells.channel_count = static_cast<std::uint32_t>(channel_count);
  cells.channels.resize(cell_count * channel_count);
  // How much each cell is in touch with the fluid, which both fade with.
  const auto geometry = simulation->world().geometry_state();
  std::vector<float> touch(cell_count);
  for (std::size_t cell = 0; cell < cell_count; ++cell) {
    touch[cell] = detail::fluid_share(
        spec, simulation->constraints(),
        {geometry.position_x[cell], geometry.position_y[cell], geometry.position_z[cell]},
        detail::tent_fade * definition.degradation_radius);
    for (std::size_t channel = 0; channel < degraded; ++channel) {
      cells.channels[(channel * cell_count) + cell] =
          touch[cell] * values[(cell * width) + degradation_outputs[channel].second];
    }
  }
  if (slowed_diffusion) {
    const auto volumes = volumes_per_biomass(cells, simulation->world());
    const auto types = simulation->world().cell_attributes().cell_types;
    for (std::size_t cell = 0; cell < cell_count; ++cell) {
      const auto inside = strain(static_cast<std::size_t>(types[cell])).diffusion_inside;
      const auto volume = touch[cell] * volumes[cell];
      cells.channels[(degraded * cell_count) + cell] = volume;
      cells.channels[((degraded + 1) * cell_count) + cell] =
          volume * static_cast<float>(detail::hindrance(inside));
    }
  }
  const auto deposit =
      simulation->deposit_biomass(spec, cells, {.averaging_radius = definition.degradation_radius});
  if (slowed_diffusion) {
    std::vector<float> share(site_count, 1.0F);
    for (std::size_t site = 0; site < site_count; ++site) {
      share[site] =
          detail::crowded_diffusivity(deposit.channels[((degraded + 1) * site_count) + site],
                                      deposit.channels[(degraded * site_count) + site]);
    }
    simulation->set_diffusion_share(std::move(share));
  }
  if (degradation_outputs.empty()) {
    return;
  }
  SignalGridAffineReaction reaction{
      .source_rates = std::vector<float>(spec.level_count(), 0.0F),
      .loss_rates = std::vector<float>(spec.level_count(), 0.0F),
  };
  for (std::size_t channel = 0; channel < degraded; ++channel) {
    const auto signal = degradation_outputs[channel].first;
    for (std::size_t site = 0; site < site_count; ++site) {
      if (!spec.solid_site(site)) {
        reaction.loss_rates[(signal * site_count) + site] =
            std::max(0.0F, deposit.channels[(channel * site_count) + site]);
      }
    }
  }
  simulation->set_signal_reaction(std::move(reaction));
}

DepositCells Model::Impl::deposit_cells(const WorldState& bodies) const {
  const auto geometry = bodies.geometry_state();
  DepositCells cells;
  cells.positions.reserve(geometry.size());
  for (std::size_t cell = 0; cell < geometry.size(); ++cell) {
    cells.positions.push_back(
        {geometry.position_x[cell], geometry.position_y[cell], geometry.position_z[cell]});
  }
  cells.lengths.reserve(geometry.size());
  const auto compression = bodies.compressions();
  for (std::size_t i = 0; i < geometry.size(); ++i) {
    cells.lengths.push_back(geometry.lengths[i] + compression[i]);
  }
  cells.radii.assign(geometry.radii.begin(), geometry.radii.end());
  return cells;
}

// The volume each cell fills, per unit of the biomass a deposit weighs by.
std::vector<float> Model::Impl::volumes_per_biomass(const DepositCells& cells,
                                                    const WorldState& bodies) const {
  const auto lengths = bodies.geometry_state().lengths;
  std::vector<float> volumes(cells.size());
  for (std::size_t cell = 0; cell < volumes.size(); ++cell) {
    const auto radius = cells.radii[cell];
    volumes[cell] =
        (lengths[cell] + (4.0F * radius / 3.0F)) / (cells.lengths[cell] + (2.0F * radius));
  }
  return volumes;
}

std::vector<float> Model::Impl::steer_cells(float dt) {
  const auto width = motility.outputs().size();
  const auto count = simulation->cell_count();
  if (width == 0 || count == 0) {
    return {};
  }
  const auto values = simulation->evaluate_cell_rules(motility);
  if (tumbling_output.has_value()) {
    const auto& world = simulation->world();
    const std::vector<CellId> ids(world.geometry_state().ids.begin(),
                                  world.geometry_state().ids.end());
    for (std::size_t slot = 0; slot < count; ++slot) {
      const auto rate = static_cast<double>(values[(slot * width) + *tumbling_output]);
      DrawKey key{.seed = definition.seed,
                  .cell = ids[slot],
                  .step = completed_steps,
                  .purpose = DrawPurpose::tumble};
      // The chance that a run ends within the step is one less what is left
      // of runs that end at this rate.
      if (!(detail::draw_unit(key) < -std::expm1(-rate * static_cast<double>(dt)))) {
        continue;
      }
      const auto cell = simulation->cell(ids[slot]);
      if (cell.fixed) {
        continue;
      }
      ++key.index;
      const auto planar = strain(static_cast<std::size_t>(cell.cell_type)).tumbles_in_plane;
      const auto toward = detail::draw_direction(key, planar);
      simulation->set_cell_geometry(cell.id, cell.position,
                                    {static_cast<float>(toward[0]), static_cast<float>(toward[1]),
                                     static_cast<float>(toward[2])},
                                    cell.length);
    }
  }
  std::vector<float> speeds;
  if (swimming_output.has_value()) {
    speeds.resize(count);
    for (std::size_t slot = 0; slot < count; ++slot) {
      speeds[slot] = values[(slot * width) + *swimming_output];
    }
  }
  return speeds;
}

void Model::Impl::react(float dt) {
  const auto count = simulation->cell_count();
  if (reactions.size() == 0 || count == 0) {
    return;
  }
  const auto ids = simulation->world().geometry_state().ids;
  std::vector<std::uint64_t> streams(count);
  for (std::size_t cell = 0; cell < count; ++cell) {
    streams[cell] = detail::draw_bits({.seed = definition.seed,
                                       .cell = ids[cell],
                                       .step = completed_steps,
                                       .purpose = DrawPurpose::reaction});
  }
  simulation->advance_reactions(reactions, streams, dt);
}

void Model::Impl::sample_surroundings(ContactDynamicsParameters& motion, const WorldState& bodies) {
  const auto& feedback = definition.flow_feedback;
  const auto& spec = simulation->signal_grid()->spec();
  auto cells = deposit_cells(bodies);
  const auto count = cells.size();
  motion.crowding.assign(count, 0.0F);
  motion.fluid_velocity.clear();
  if (count == 0) {
    return;
  }
  const detail::FlowGridLayout layout(spec);
  const auto sites = layout.site_count();
  const auto flowing = spec.velocity_field.has_value();
  if (flowing) {
    cells.sample_count = 3;
    cells.samples.resize(3 * sites);
    for (std::size_t site = 0; site < sites; ++site) {
      const auto velocity = detail::site_velocity(spec, layout, site);
      for (std::size_t component = 0; component < 3; ++component) {
        cells.samples[(component * sites) + site] = velocity[component];
      }
    }
  }
  cells.channel_count = 1;
  cells.channels = volumes_per_biomass(cells, bodies);
  const auto deposit =
      simulation->deposit_biomass(spec, cells, {.averaging_radius = feedback.averaging_radius});
  if (flowing) {
    motion.fluid_velocity.resize(count);
    for (std::size_t cell = 0; cell < count; ++cell) {
      motion.fluid_velocity[cell] = {deposit.sampled[cell], deposit.sampled[count + cell],
                                     deposit.sampled[(2 * count) + cell]};
    }
  }
  if (feedback.hindrance == 0.0F) {
    return;
  }
  const std::array<float, 3> origin{spec.origin.x, spec.origin.y, spec.origin.z};
  const std::array<float, 3> spacing{spec.spacing.x, spec.spacing.y, spec.spacing.z};
  const std::array<std::uint32_t, 3> shape{spec.shape.x, spec.shape.y, spec.shape.z};
  for (std::size_t cell = 0; cell < count; ++cell) {
    // The volume fraction of cells at the site nearest this one.
    const std::array<float, 3> position{cells.positions[cell].x, cells.positions[cell].y,
                                        cells.positions[cell].z};
    std::size_t site = 0;
    for (std::size_t axis = 0; axis < 3; ++axis) {
      const auto along = std::round((position[axis] - origin[axis]) / spacing[axis]);
      const auto index =
          static_cast<std::size_t>(std::clamp(along, 0.0F, static_cast<float>(shape[axis] - 1)));
      site = (site * shape[axis]) + index;
    }
    const auto fraction = std::min(deposit.channels[site], feedback.max_volume_fraction);
    const auto open = 1.0F - fraction;
    motion.crowding[cell] = feedback.hindrance * fraction / (open * open * open);
  }
}

void Model::Impl::solve_flow(const FlowDrag& cells) {
  auto solved = simulation->signal_grid()->spec();
  solve_ports(solved, cells);
  simulation->set_velocity_field(std::move(solved.velocity_field));
}

void Model::Impl::solve_ports(SignalGridSpec& spec, const FlowDrag& cells) {
  const auto viscosity = fluid().viscosity;
  // A basis does not depend on what the ports hold, so ports that drive no
  // flow at present are solved with one that does.
  const auto drives = !scheduled_ports || ports_drive(ports);
  auto driving = ports;
  if (!drives) {
    driving.front().value += 1.0F;
  }
  // In shallow flow the wall resistance is 12 mu / H^2. Express its local
  // increment in the same solvent-normalized units as the cell drag.
  auto forcing = cells;
  if (matrix.viscous) {
    const auto index = *matrix.viscous;
    const auto initial = definition.environment.media()[index].second.initial;
    const auto* grid = simulation->signal_grid();
    const auto sites = spec.site_count();
    if (forcing.drag.empty()) forcing.drag.resize(sites);
    for (std::size_t start = 0; start < sites; start += spec.shape.z) {
      double height = 0;
      for (std::size_t j = start; j < start + spec.shape.z; ++j)
        if (!spec.solid_site(j)) height += spec.spacing.z;
      for (std::size_t j = start; j < start + spec.shape.z; ++j) {
        if (spec.solid_site(j)) continue;
        const auto c = grid ? grid->levels()[index * sites + j] : initial;
        forcing.drag[j] +=
            static_cast<float>(12. * matrix.viscosity_increase(c) / (height * height));
      }
    }
  }
  auto solved = simulation->solve_flow(spec, driving,
                                       {.solver = flow_solver,
                                        .viscosity = viscosity,
                                        .relative_tolerance = definition.flow_tolerance,
                                        .max_iterations = definition.flow_max_iterations,
                                        .forcing = std::move(forcing),
                                        .keep_basis = scheduled_ports});
  port_states = std::move(solved.ports);
  port_basis = std::move(solved.basis);
  spec.velocity_field = std::move(solved.field);
  solved_drag = cells;
  if (!drives) {
    combine_ports(spec);
  }
}

void Model::Impl::combine_ports(SignalGridSpec& spec) {
  auto combined = detail::combine_port_flows(port_basis, ports);
  port_states = std::move(combined.ports);
  spec.velocity_field =
      detail::make_velocity_field(spec, detail::FlowGridLayout(spec), combined.velocity);
}

auto Model::Impl::port_flows(const SignalGridSpec& spec) const -> std::vector<PortFlow> {
  std::vector<PortFlow> flows(ports.size());
  if (!spec.velocity_field.has_value()) {
    return flows;
  }
  const detail::FlowGridLayout layout(spec);
  const auto& field = *spec.velocity_field;
  const std::array<std::span<const float>, 3> faces{field.x_faces, field.y_faces, field.z_faces};
  const auto offsets = layout.face_offsets();
  for (std::size_t port = 0; port < ports.size(); ++port) {
    const auto geometry = detail::port_face_geometry(ports[port].face);
    const auto area = static_cast<double>(layout.spacing()[geometry.in_plane[0]]) *
                      layout.spacing()[geometry.in_plane[1]];
    double sum = 0.0;
    std::size_t open = 0;
    detail::for_each_port_face(layout, ports[port], [&](std::size_t face, std::size_t site) {
      if (!spec.solid_site(site)) {
        sum += faces[geometry.component][face - offsets[geometry.component]];
        ++open;
      }
    });
    flows[port] = {.flux = (geometry.upper ? -area : area) * sum,
                   .area = area * static_cast<double>(open)};
  }
  return flows;
}

JsonValue Model::Impl::fluid_json() const {
  std::vector<float> carried;
  for (const auto& port : port_states) {
    carried.insert(carried.end(), {port.pressure, port.flux, port.mean_speed});
  }
  // What each port holds at present, which its schedule gave it at the start
  // of the last step.
  std::vector<float> held;
  for (const auto& port : ports) {
    held.push_back(port.value);
  }
  return JsonValue::object({
      {"ports", detail::floats_to_json(carried)},
      {"held", detail::floats_to_json(held)},
  });
}

void Model::Impl::restore_flow(const JsonValue& held) {
  const auto* steps = held.find("steps_since_solve");
  const auto* exerted = held.find("exerted");
  const auto* moving = held.find("fluid");
  if (held.as_object().size() != 3 || steps == nullptr || !steps->is_integer() ||
      exerted == nullptr || !exerted->is_array() || moving == nullptr || !moving->is_object()) {
    throw CheckpointError("checkpoint model flow is invalid");
  }
  std::vector<float> carried;
  std::vector<float> values;
  try {
    steps_since_flow = std::stoull(steps->as_integer_token());
    solved_deposit = detail::expect_floats(*exerted, detail::JsonPath{});
    const auto* ports_held = moving->find("ports");
    const auto* port_values = moving->find("held");
    if (moving->as_object().size() != 2 || port_values == nullptr || ports_held == nullptr) {
      throw CheckpointError("checkpoint model flow is invalid");
    }
    carried = detail::expect_floats(*ports_held, detail::JsonPath{});
    values = detail::expect_floats(*port_values, detail::JsonPath{});
  } catch (const std::exception&) {
    throw CheckpointError("checkpoint model flow is invalid");
  }
  if ((!carried.empty() && carried.size() != 3 * ports.size()) || values.size() != ports.size() ||
      !std::ranges::all_of(values, [](float value) { return std::isfinite(value); })) {
    throw CheckpointError("checkpoint model flow does not match the model's ports");
  }
  port_states.assign(carried.size() / 3, FlowPortState{});
  for (std::size_t port = 0; port < port_states.size(); ++port) {
    port_states[port] = {.pressure = carried[3 * port],
                         .flux = carried[(3 * port) + 1],
                         .mean_speed = carried[(3 * port) + 2]};
  }
  for (std::size_t port = 0; port < ports.size(); ++port) {
    ports[port].value = values[port];
  }
  if (solved_deposit.empty()) {
    return;
  }
  if (!simulation->has_signal_grid() ||
      solved_deposit.size() != 4 * simulation->signal_grid()->spec().site_count()) {
    throw CheckpointError("checkpoint model flow does not match the model's lattice");
  }
  solved_drag = detail::make_flow_drag(
      simulation->signal_grid()->spec(),
      {.density = {}, .channel_count = 4, .channels = solved_deposit, .sampled = {}},
      fluid().viscosity);
}

void Model::Impl::fill_reservoirs() {
  reservoir_levels.clear();
  for (const auto& reservoir : definition.environment.reservoirs()) {
    std::vector<double> levels(symbols.signals.size(), 0.0);
    for (const auto& [signal, level] : reservoir.initial) {
      levels[index_of(symbols.signals, signal.name)] = level;
    }
    reservoir_levels.push_back(std::move(levels));
  }
}

std::vector<double> Model::Impl::reservoir_overflows(float dt) const {
  const auto& reservoirs = definition.environment.reservoirs();
  std::vector<double> overflows(reservoirs.size(), 0.0);
  if (reservoirs.empty() || !simulation->has_signal_grid()) {
    return overflows;
  }
  const auto& spec = simulation->signal_grid()->spec();
  const detail::FlowGridLayout layout(spec);
  const auto flows = port_flows(spec);
  const auto diffusion = std::ranges::max(spec.diffusion);
  // Per reservoir: the net volume its ports draw per unit of time, the volume
  // they move either way, and a bound on what they take of its contents.
  std::vector<double> drawn(reservoirs.size(), 0.0);
  std::vector<double> moved(reservoirs.size(), 0.0);
  std::vector<double> taken(reservoirs.size(), 0.0);
  for (std::size_t port = 0; port < port_reservoirs.size(); ++port) {
    const auto reservoir = port_reservoirs[port];
    if (reservoir >= reservoirs.size()) {
      continue;
    }
    const auto geometry = detail::port_face_geometry(ports[port].face);
    const auto [flux, area] = flows[port];
    drawn[reservoir] += flux;
    moved[reservoir] += std::abs(flux);
    taken[reservoir] +=
        std::max(flux, 0.0) + (area * static_cast<double>(diffusion) /
                               static_cast<double>(layout.spacing()[geometry.component]));
  }
  for (std::size_t index = 0; index < reservoirs.size(); ++index) {
    const auto& reservoir = reservoirs[index];
    const auto feed = static_cast<double>(reservoir.feed_flow);
    const auto surplus = feed - drawn[index];
    // What the flow solve's tolerance leaves of a balance is no overflow.
    const auto accuracy = 1.0e-4 * (feed + moved[index]);
    if (surplus < -accuracy) {
      throw ModelError("the ports of reservoir '" + reservoir.name +
                       "' draw more liquid than its feed and its other ports bring in");
    }
    if (static_cast<double>(dt) * taken[index] > 0.5 * static_cast<double>(reservoir.volume)) {
      throw ModelError("a step may take up to half of what reservoir '" + reservoir.name +
                       "' holds through its ports; shorten the step");
    }
    overflows[index] = surplus > accuracy ? surplus : 0.0;
  }
  return overflows;
}

void Model::Impl::advance_reservoirs(float dt, std::span<const double> overflows,
                                     const StepReport& report) {
  const auto& reservoirs = definition.environment.reservoirs();
  if (reservoirs.empty() || !report.signals.has_value()) {
    return;
  }
  const auto& spec = simulation->signal_grid()->spec();
  const auto signal_count = symbols.signals.size();
  const auto offsets = signal_boundary_region_offsets(spec);
  const auto& amounts = report.signals->boundary_amounts;
  // The amount of every signal each reservoir's ports carried into the device.
  std::vector<std::vector<double>> taken(reservoirs.size(), std::vector<double>(signal_count));
  std::array<std::size_t, 6> patch_of_face{};
  for (std::size_t port = 0; port < stated_ports.size(); ++port) {
    const auto face = static_cast<std::size_t>(stated_ports[port].side);
    const auto region = offsets[face] + 1 + patch_of_face[face]++;
    const auto reservoir = port_reservoirs[port];
    if (reservoir >= reservoirs.size()) {
      continue;
    }
    for (std::size_t signal = 0; signal < signal_count; ++signal) {
      taken[reservoir][signal] += amounts[(region * signal_count) + signal];
    }
  }
  for (std::size_t index = 0; index < reservoirs.size(); ++index) {
    const auto& reservoir = reservoirs[index];
    const auto volume = static_cast<double>(reservoir.volume);
    std::vector<double> fed(signal_count, 0.0);
    for (const auto& [signal, level] : reservoir.feed) {
      fed[index_of(symbols.signals, signal.name)] = level;
    }
    // The overflow carries off what the feed brings in beyond what the ports
    // draw, so the volume holds.
    const auto kept = std::exp(-overflows[index] * dt / volume);
    for (std::size_t signal = 0; signal < signal_count; ++signal) {
      auto& level = reservoir_levels[index][signal];
      level +=
          ((dt * static_cast<double>(reservoir.feed_flow) * fed[signal]) - taken[index][signal]) /
          volume;
      level *= kept;
    }
  }
}

void Model::Impl::apply_ports() {
  if (!scheduled_ports || !simulation->has_signal_grid()) {
    return;
  }
  const auto time = simulation->time();
  bool changed = false;
  for (std::size_t port = 0; port < ports.size(); ++port) {
    const auto value = detail::port_value(stated_ports[port], time);
    changed = changed || value != ports[port].value;
    ports[port].value = value;
  }
  if (!changed) {
    return;
  }
  // The flow is linear in what the ports hold, so their new values combine
  // the flows already solved.
  auto spec = simulation->signal_grid()->spec();
  if (port_basis.empty() || matrix.viscous) {
    solve_ports(spec, solved_drag);
  } else {
    combine_ports(spec);
  }
  simulation->set_velocity_field(std::move(spec.velocity_field));
  push_boundaries();
}

void Model::Impl::couple_flow(const WorldState& bodies, const ContactDynamicsResult& motion,
                              std::span<const float> swim_speeds, StepReport& report) {
  const auto& feedback = definition.flow_feedback;
  ++steps_since_flow;
  const auto due = steps_since_flow >= definition.flow_resolve_interval;
  if (!due && feedback.coupling_tolerance == 0.0F) {
    return;
  }
  // Each cell deposits its mean drag on the fluid, and that drag times the
  // fluid's velocity at the cell less the force the fluid exerted on it. The
  // fluid feels the drag on its own velocity implicitly, so only the part of
  // a rod's drag that differs along and across its axis waits for the next
  // solve. A deposit carries a channel's value times the cell's biomass, so
  // each is given per unit of biomass.
  auto cells = deposit_cells(bodies);
  const auto count = cells.size();
  if (motion.hydrodynamic_forces.size() != count) {
    throw std::logic_error("the contact step reports a force for every cell");
  }
  cells.channel_count = 4;
  cells.channels.assign(4 * count, 0.0F);
  const auto directions = bodies.geometry_state();
  std::array<double, 3> total{};
  double exerted = 0.0;
  for (std::size_t cell = 0; cell < count; ++cell) {
    const auto radius = cells.radii[cell];
    const auto biomass =
        std::numbers::pi_v<float> * radius * radius * (cells.lengths[cell] + (2.0F * radius));
    const auto& drag = motion.fluid_drags[cell];
    const auto& force = motion.hydrodynamic_forces[cell];
    const auto& moved = motion.center_velocities[cell];
    const std::array<float, 3> axis{directions.direction_x[cell], directions.direction_y[cell],
                                    directions.direction_z[cell]};
    const std::array<float, 3> pushed{force.x, force.y, force.z};
    const std::array<float, 3> velocity{moved.x, moved.y, moved.z};
    // The fluid's velocity at the cell is the cell's own plus what its drag
    // turns the force into, less what the cell swims.
    const auto swum = swim_speeds.empty() ? 0.0F : swim_speeds[cell];
    const auto along = (axis[0] * pushed[0]) + (axis[1] * pushed[1]) + (axis[2] * pushed[2]);
    const auto mean = (drag[0] + (2.0F * drag[1])) / 3.0F;
    cells.channels[cell] = mean / biomass;
    for (std::size_t component = 0; component < 3; ++component) {
      const auto past = (pushed[component] / drag[1]) +
                        (((1.0F / drag[0]) - (1.0F / drag[1])) * along * axis[component]);
      const auto fluid = velocity[component] + past - (swum * axis[component]);
      cells.channels[((component + 1) * count) + cell] =
          ((mean * fluid) - pushed[component]) / biomass;
      total[component] += pushed[component];
    }
    exerted += std::hypot(force.x, force.y, force.z);
  }
  const auto& spec = simulation->signal_grid()->spec();
  auto deposit =
      simulation->deposit_biomass(spec, cells, {.averaging_radius = feedback.averaging_radius});
  if (!due) {
    // How far what the cells exert has moved since the flow was solved.
    double change = 0.0;
    double scale = 0.0;
    for (std::size_t index = 0; index < deposit.channels.size(); ++index) {
      const auto before = index < solved_deposit.size() ? solved_deposit[index] : 0.0F;
      const auto difference = static_cast<double>(deposit.channels[index]) - before;
      change += difference * difference;
      scale += static_cast<double>(deposit.channels[index]) * deposit.channels[index];
    }
    if (change <=
        static_cast<double>(feedback.coupling_tolerance) * feedback.coupling_tolerance * scale) {
      return;
    }
  }

  const auto viscosity = fluid().viscosity;
  const auto drag = detail::make_flow_drag(spec, deposit, viscosity);
  // This is the last stage of a model step. Only a new port solve can
  // replace the (potentially large) flow basis and drag.
  detail::StepRollback previous_flow(flow == DeviceFlow::ports, port_basis, solved_drag);
  solve_flow(drag);
  // What the fluid received from the cells in this solve, against the
  // opposite of what it exerted on them.
  const auto& solved = simulation->signal_grid()->spec();
  const detail::FlowGridLayout layout(solved);
  std::array<double, 3> received{};
  for (std::size_t site = 0; site < layout.site_count(); ++site) {
    const auto after = detail::site_velocity(solved, layout, site);
    for (std::size_t component = 0; component < 3; ++component) {
      received[component] += static_cast<double>(drag.source[site][component]) -
                             (static_cast<double>(drag.drag[site]) * after[component]);
    }
  }
  const auto scale = static_cast<double>(solved.voxel_volume()) * viscosity;
  const auto imbalance =
      std::hypot((scale * received[0]) + total[0], (scale * received[1]) + total[1],
                 (scale * received[2]) + total[2]);
  report.flow_coupling_residual = exerted > 0.0 ? static_cast<float>(imbalance / exerted) : 0.0F;
  report.flow_resolved = true;
  report.ports = port_states;
  solved_deposit = std::move(deposit.channels);
  steps_since_flow = 0;
}

void Model::Impl::settle_daughter(CellId id, const CellSnapshot& parent) {
  const auto daughter = simulation->cell(id);
  const auto& rules = strain(static_cast<std::size_t>(daughter.cell_type));
  const DrawKey key{.seed = definition.seed, .cell = id};
  if (rules.division_length.has_value()) {
    simulation->set_property(id, *division_property, division_target(rules, id, daughter.length));
  }
  auto direction = daughter.direction;
  if (rules.division_axis != DivisionAxis::same) {
    auto axis_key = key;
    axis_key.purpose = DrawPurpose::division_axis;
    direction = detail::daughter_axis(rules.division_axis, parent.direction,
                                      detail::draw_direction(axis_key, rules.jitter == Jitter::xy));
    // A draw along the parent's axis gives no way across it.
    if (norm(direction) == 0.0F) {
      direction = daughter.direction;
    }
  }
  std::array<float, 3> turn{};
  if (rules.jitter != Jitter::none) {
    auto jitter_key = key;
    jitter_key.purpose = DrawPurpose::jitter;
    const std::size_t axes = rules.jitter == Jitter::xyz ? 3 : 2;
    for (std::size_t axis = 0; axis < axes; ++axis) {
      jitter_key.index = static_cast<std::uint32_t>(axis);
      turn[axis] = static_cast<float>((detail::draw_unit(jitter_key) * 2.0e-3) - 1.0e-3);
    }
  }
  if (rules.division_axis != DivisionAxis::same || rules.jitter != Jitter::none) {
    simulation->set_cell_geometry(
        id, daughter.position,
        {direction.x + turn[0], direction.y + turn[1], direction.z + turn[2]}, daughter.length);
  }
  if (!rules.inheritance.empty()) {
    auto levels = parent.species;
    auto inheritance_key = key;
    inheritance_key.purpose = DrawPurpose::inheritance;
    for (const auto& [species, factor] : rules.inheritance) {
      const auto index = index_of(symbols.species, species.name);
      inheritance_key.index = static_cast<std::uint32_t>(2 * index);
      levels[index] = std::max(0.0F, parent.species[index] * detail::draw(factor, inheritance_key));
    }
    simulation->set_species(id, levels);
  }
}

std::vector<ShedParticle> Model::Impl::matrix_to_shed(std::span<const float> values,
                                                      float dt) const {
  std::vector<ShedParticle> shed;
  if (shedding_rules.empty() || values.empty()) {
    return shed;
  }
  const auto& world = simulation->world();
  const auto geometry = world.geometry_state();
  const auto types = world.cell_attributes().cell_types;
  const auto compressions = world.compressions();
  const auto width = rules.outputs().size();
  for (std::size_t item = 0; item < shedding_rules.size(); ++item) {
    const auto& rule = shedding_rules[item];
    for (std::size_t cell = 0; cell < geometry.size(); ++cell) {
      if (static_cast<std::size_t>(types[cell]) != rule.strain) {
        continue;
      }
      const auto share = static_cast<double>(values[(cell * width) + rule.output]) * dt;
      DrawKey key{.seed = definition.seed,
                  .cell = geometry.ids[cell],
                  .step = completed_steps,
                  .purpose = DrawPurpose::shedding,
                  .index = static_cast<std::uint32_t>(item)};
      const auto owed = detail::particles_owed(share, geometry.lengths[cell] + compressions[cell],
                                               geometry.radii[cell], strain(rule.matrix).radius);
      if (!(owed < static_cast<double>(max_particles_shed))) {
        throw std::runtime_error("a cell of strain '" + strain(rule.strain).name +
                                 "' sheds too many particles of matrix in one step");
      }
      const auto count = owed > 0.0 ? detail::particles_shed(owed, detail::draw_unit(key)) : 0;
      for (std::uint64_t particle = 0; particle < count; ++particle) {
        shed.push_back({.cell = geometry.ids[cell],
                        .matrix = rule.matrix,
                        .item = item,
                        .particle = static_cast<std::uint32_t>(particle)});
      }
    }
  }
  return shed;
}

void Model::Impl::shed_matrix(std::vector<ShedParticle> shed) {
  // A place that overlaps a wall is kept with a chance that falls to zero
  // where the particle's center reaches the wall, and else drawn again. A cell
  // with no room beside it sheds nothing.
  for (std::uint32_t attempt = 0; attempt < shedding_attempts && !shed.empty(); ++attempt) {
    std::vector<ShedParticle> blocked;
    for (std::size_t item = 0; item < shedding_rules.size(); ++item) {
      const auto matrix = shedding_rules[item].matrix;
      const auto radius = strain(matrix).radius;
      std::vector<ShedParticle> mine;
      std::ranges::copy_if(shed, std::back_inserter(mine),
                           [&](const ShedParticle& particle) { return particle.item == item; });
      std::vector<Vec3> centers;
      std::vector<double> chances;
      for (const auto& particle : mine) {
        const auto cell = simulation->cell(particle.cell);
        const auto planar = strain(static_cast<std::size_t>(cell.cell_type)).jitter == Jitter::xy;
        // Each place takes four draws, after those of the counts.
        DrawKey key{.seed = definition.seed,
                    .cell = particle.cell,
                    .step = completed_steps,
                    .purpose = DrawPurpose::shedding,
                    .index = static_cast<std::uint32_t>(shedding_rules.size()) +
                             (4 * ((((particle.particle * shedding_attempts) + attempt) *
                                    static_cast<std::uint32_t>(shedding_rules.size())) +
                                   static_cast<std::uint32_t>(item)))};
        const auto height = detail::draw_unit(key);
        auto keeping = key;
        keeping.index += 3;
        chances.push_back(detail::draw_unit(keeping));
        ++key.index;
        centers.push_back(detail::shed_place(cell.position, cell.direction, cell.length,
                                             cell.radius, radius, height,
                                             detail::draw_direction(key, planar)));
      }
      for (std::size_t index = 0; index < mine.size(); ++index) {
        const auto room =
            detail::room_between_walls(simulation->constraints(), centers[index], radius);
        if (chances[index] < room) {
          Founder place;
          place.position = centers[index];
          place.length = 0.0F;
          add_founder(matrix, place);
        } else {
          blocked.push_back(mine[index]);
        }
      }
    }
    shed = std::move(blocked);
  }
}

void Model::Impl::divide(CellId parent_id, detail::BondDivisions& divisions) {
  const auto parent = simulation->cell(parent_id);
  const auto& rules = strain(static_cast<std::size_t>(parent.cell_type));
  const auto fraction =
      rules.division_fraction.has_value()
          ? detail::draw(*rules.division_fraction, {.seed = definition.seed,
                                                    .cell = parent_id,
                                                    .purpose = DrawPurpose::division_fraction})
          : 0.5F;
  const auto [first, second] = simulation->divide(parent_id, fraction, rules.joint_strength > 0.0F);
  if (!bonds.empty()) {
    const auto& world = simulation->world();
    const auto lengths = world.geometry_state().lengths;
    divisions.emplace(parent_id, detail::BondDivision{first, second, parent.length,
                                                      lengths[world.slot_for(first)],
                                                      lengths[world.slot_for(second)]});
  }
  settle_daughter(first, parent);
  settle_daughter(second, parent);
  if (rules.anchors && parent.fixed) {
    const Vec3 anchor{parent.properties[*anchor_property], parent.properties[*anchor_property + 1],
                      parent.properties[*anchor_property + 2]};
    // The first daughter lies behind the split along the parent's axis.
    const auto along = dot(anchor - parent.position, parent.direction);
    const auto split = (simulation->cell(first).length + parent.radius) - (0.5F * parent.length);
    simulation->set_cell_fixed(along <= split ? second : first, false);
  }

  // Each count is doubled and the copies dealt one at a time: the first
  // daughter draws as many as the parent held, without replacement, and the
  // second keeps the rest.
  DrawKey key{.seed = definition.seed, .cell = first, .purpose = DrawPurpose::partition};
  for (const auto& group : rules.partitions) {
    std::vector<std::size_t> indices;
    std::vector<std::uint64_t> remaining;
    std::uint64_t total = 0;
    for (const auto& property : group) {
      const auto index = index_of(symbols.properties, property.name);
      const auto held = std::max(0.0F, std::round(parent.properties[index]));
      indices.push_back(index);
      remaining.push_back(2 * static_cast<std::uint64_t>(held));
      total += static_cast<std::uint64_t>(held);
    }
    std::vector<std::uint64_t> taken(group.size(), 0);
    auto pool = 2 * total;
    for (std::uint64_t dealt = 0; dealt < total; ++dealt, ++key.index, --pool) {
      auto pick = static_cast<std::uint64_t>(detail::draw_unit(key) * static_cast<double>(pool));
      pick = std::min(pick, pool - 1);
      for (std::size_t entry = 0; entry < remaining.size(); ++entry) {
        if (pick < remaining[entry]) {
          --remaining[entry];
          ++taken[entry];
          break;
        }
        pick -= remaining[entry];
      }
    }
    for (std::size_t entry = 0; entry < indices.size(); ++entry) {
      simulation->set_property(first, indices[entry], static_cast<float>(taken[entry]));
      simulation->set_property(second, indices[entry], static_cast<float>(remaining[entry]));
    }
  }

  if (rules.shares.empty() && matrix.pools.empty()) {
    return;
  }
  const auto biomass = [&](CellId id) {
    const auto daughter = simulation->cell(id);
    return static_cast<double>(
        effective_cell_volume(daughter.length + daughter.compression, daughter.radius));
  };
  const auto share = biomass(first) / (biomass(first) + biomass(second));
  matrix.divide(parent_id, first, second, share);
  DrawKey share_key{.seed = definition.seed, .cell = first, .purpose = DrawPurpose::share};
  for (const auto& property : rules.shares) {
    const auto index = index_of(symbols.properties, property.name);
    const auto held =
        static_cast<std::uint64_t>(std::max(0.0F, std::round(parent.properties[index])));
    const auto taken = detail::dealt(held, share, [&] {
      const auto drawn = detail::draw_unit(share_key);
      ++share_key.index;
      return drawn;
    });
    simulation->set_property(first, index, static_cast<float>(taken));
    simulation->set_property(second, index, static_cast<float>(held - taken));
  }
}

void Model::Impl::step(float dt) {
  if (!std::isfinite(dt) || dt < 0.0F) {
    throw std::invalid_argument("time step must be finite and non-negative");
  }
  if (completed_steps == std::numeric_limits<std::uint64_t>::max()) {
    throw std::overflow_error("the model's step counter is exhausted");
  }
  const bool changes_grid = matrix.viscous || scheduled_ports || scheduled_inlets ||
                            !reservoir_levels.empty() || !degradation_outputs.empty() ||
                            slowed_diffusion || definition.flow_resolve_interval != 0;
  detail::SimulationStep step(*simulation, changes_grid);
  auto material = step.protect_material();
  auto* eps = matrix.pools.empty() ? nullptr : &matrix;
  detail::StepRollback coating(eps != nullptr, matrix.pools);
  const bool may_resize = division_output || removal_output;
  const bool may_switch = contact_reach > 0.0F || !condition_transitions.empty();
  auto growth_before = step.protect_growth(may_resize || growth_output);
  auto types_before = step.protect_types(may_resize || may_switch);
  detail::StepRollback controller(true, completed_steps, reservoir_levels, ports, port_states,
                                  steps_since_flow, bonds);
  // Applying a schedule only solves a basis when there is none yet.
  detail::StepRollback first_basis(matrix.viscous || (scheduled_ports && port_basis.empty()),
                                   port_basis, solved_drag);
  // Publish the new report only on success. The previous report may hold
  // large per-cell arrays, so keep it in place throughout the trial.
  StepReport report;
  apply_ports();
  report.ports = port_states;
  const auto overflows = reservoir_overflows(dt);
  apply_inlets();
  if (!reservoir_levels.empty() && simulation->has_signal_grid()) {
    push_boundaries();
  }

  const auto cell_count = simulation->cell_count();
  const auto width = rules.outputs().size();
  std::vector<float> values;
  if (width != 0 && cell_count != 0) {
    values = simulation->evaluate_cell_rules(rules);
  }
  const auto& world = simulation->world();
  const std::vector<CellId> ids(world.geometry_state().ids.begin(),
                                world.geometry_state().ids.end());
  const auto flagged = [&](std::size_t cell, const std::optional<std::size_t>& output) {
    return output.has_value() && values[(cell * width) + *output] != 0.0F;
  };

  if (growth_output.has_value() && cell_count != 0) {
    std::vector<float> growth(cell_count);
    for (std::size_t cell = 0; cell < cell_count; ++cell) {
      growth[cell] = values[(cell * width) + *growth_output];
    }
    simulation->set_growth_rates(growth);
  }
  refresh_medium(values);

  const auto shed = matrix_to_shed(values, dt);

  // Every cell's strain is read as it stood before any cell changed.
  if (may_switch && cell_count != 0) {
    const std::vector<std::int32_t> types(world.cell_attributes().cell_types.begin(),
                                          world.cell_attributes().cell_types.end());
    std::size_t widest = 0;
    for (const auto& entry : definition.strains) {
      widest = std::max(widest, entry.rules().transitions.size());
    }
    // The rate at which each cell changes on contact, by transition.
    std::vector<double> contact_rates(cell_count * widest, 0.0);
    if (contact_reach > 0.0F) {
      const auto graph = simulation->find_cell_contacts(
          detail::capture_margin(world.geometry_state(), contact_reach));
      const auto add = [&](Slot cell, Slot neighbor, float gap) {
        const auto& transitions = strain(static_cast<std::size_t>(types[cell])).transitions;
        const auto& neighbor_name = strain_names[static_cast<std::size_t>(types[neighbor])];
        for (std::size_t transition = 0; transition < transitions.size(); ++transition) {
          const auto& trigger = transitions[transition].second;
          if (std::ranges::find(trigger.neighbors, neighbor_name) != trigger.neighbors.end()) {
            contact_rates[(cell * widest) + transition] +=
                trigger.rate * detail::nearness(gap, trigger.reach);
          }
        }
      };
      auto contacts = graph.contacts();
      while (!contacts.empty()) {
        const auto& contact = detail::take_pair(contacts).front();
        add(contact.first_slot, contact.second_slot, contact.gap);
        add(contact.second_slot, contact.first_slot, contact.gap);
      }
    }
    std::vector<bool> conditioned(cell_count * widest, false);
    for (const auto& entry : condition_transitions) {
      for (std::size_t cell = 0; cell < cell_count; ++cell) {
        if (static_cast<std::size_t>(types[cell]) == entry.strain &&
            values[(cell * width) + entry.output] != 0.0F) {
          conditioned[(cell * widest) + entry.transition] = true;
        }
      }
    }
    for (std::size_t cell = 0; cell < cell_count; ++cell) {
      const auto& transitions = strain(static_cast<std::size_t>(types[cell])).transitions;
      for (std::size_t transition = 0; transition < transitions.size(); ++transition) {
        const auto& target = transitions[transition].first;
        bool fires = conditioned[(cell * widest) + transition];
        if (const auto rate = contact_rates[(cell * widest) + transition]; rate > 0.0) {
          const auto chance = -std::expm1(-rate * dt);
          fires = detail::draw_unit({.seed = definition.seed,
                                     .cell = ids[cell],
                                     .step = completed_steps,
                                     .purpose = DrawPurpose::transition,
                                     .index = static_cast<std::uint32_t>(transition)}) < chance;
        }
        if (fires) {
          simulation->set_cell_type(ids[cell],
                                    static_cast<std::int32_t>(index_of(strain_names, target)));
          ++report.transitions;
          break;
        }
      }
    }
  }

  std::vector<CellId> dividing;
  std::vector<CellId> leaving;
  if (!values.empty()) {
    const auto geometry = world.geometry_state();
    for (std::size_t cell = 0; cell < cell_count; ++cell) {
      if (flagged(cell, removal_output)) {
        leaving.push_back(ids[cell]);
      } else if (flagged(cell, division_output) &&
                 geometry.lengths[cell] >= 2.0F * geometry.radii[cell]) {
        // A cell shorter than its two caps has no room to split.
        dividing.push_back(ids[cell]);
      }
    }
  }
  std::ranges::sort(dividing);
  std::ranges::sort(leaving);
  const bool changes_cells = !dividing.empty() || !leaving.empty() || !shed.empty();
  auto membership = step.protect_membership(changes_cells);
  auto pose = step.protect_pose(changes_cells || dynamics.has_value());
  shed_matrix(shed);
  detail::BondDivisions divisions;
  for (const auto id : dividing) {
    divide(id, divisions);
  }
  if (!divisions.empty()) detail::divide_bonds(bonds, divisions);
  for (const auto id : leaving) {
    matrix.remove(id);
    simulation->remove_cell(id);
  }
  report.divisions = dividing.size();
  report.removals = leaving.size();
  auto counts = step.protect_properties(reactions.size() != 0);
  react(dt);

  ContactDynamicsResult motion;
  const auto start_axes = matrix.start_axes(simulation->world());
  auto mixture = matrix.contact_world(simulation->world(), definition.strains.size());
  const auto& bodies = mixture ? *mixture : simulation->world();
  std::vector<float> swim_speeds;
  if (dynamics.has_value()) {
    // What is given cell by cell belongs to this trial's population.
    auto moving = *dynamics;
    swim_speeds = steer_cells(dt);
    if (mixture) {
      // A final, mechanically neutral type keeps strain cohesion off fragments.
      if (!swim_speeds.empty()) swim_speeds.resize(bodies.size(), 0.f);
      if (!moving.holds.empty()) {
        const auto n = definition.strains.size();
        std::vector<float> holds((n + 1) * (n + 1));
        for (std::size_t i = 0; i < n; ++i)
          std::copy_n(moving.holds.data() + i * n, n, holds.data() + i * (n + 1));
        moving.holds = std::move(holds);
      }
      if (!moving.joint_strengths.empty()) moving.joint_strengths.push_back(0);
    }
    moving.swim_speeds = swim_speeds;
    if (definition.flow_resolve_interval != 0) {
      sample_surroundings(moving, bodies);
    }
    if (matrix.viscous) {
      const auto index = *matrix.viscous;
      for (const auto& contact : detail::fluid_contacts(simulation->signal_grid()->spec(),
                                                        simulation->constraints(), bodies)) {
        const auto c = simulation->signal_grid()->sample(contact.position).at(index);
        const auto viscosity = moving.viscosity * (1 + matrix.viscosity_increase(c));
        if (!(viscosity > 0 && std::isfinite(viscosity)))
          throw ModelError("invalid local EPS viscosity");
        moving.cell_viscosities.push_back(viscosity);
      }
    }
    std::optional<detail::BondStep> trial;
    if (!bond_rules.empty()) {
      trial.emplace(bond_rules, bodies, simulation->constraints(), bonds, moving, matrix);
    }
    motion = step.advance(dt, &moving, eps, mixture ? &*mixture : nullptr);
    if (trial && dt > 0) {
      const auto contacts = simulation->contacts_for(
          bodies, detail::capture_margin(bodies.geometry_state(), trial->reach));
      trial->finish(bodies, contacts, motion.cell_tensions, dt, definition.seed, completed_steps);
    }
    report.contacts = motion.report;
    if (dt > 0.0F) {
      report.axial_loads = std::move(motion.axial_loads);
      const auto nominal = simulation->world().cell_attributes().growth_rates;
      report.loaded_growth_rates.reserve(report.axial_loads.size());
      for (std::size_t slot = 0; slot < report.axial_loads.size(); ++slot) {
        const auto rate = nominal[slot];
        const auto factor =
            rate > 0.0F ? growth_load_factor(dynamics->growth, report.axial_loads[slot]) : 1.0F;
        report.loaded_growth_rates.push_back(rate * factor);
      }
    }
    std::array<double, 3> total{};
    for (const auto& force : motion.hydrodynamic_forces) {
      total[0] += force.x;
      total[1] += force.y;
      total[2] += force.z;
    }
    report.fluid_force = {static_cast<float>(total[0]), static_cast<float>(total[1]),
                          static_cast<float>(total[2])};
  } else {
    std::ignore = step.advance(dt, nullptr, eps);
  }
  if (eps && dt > 0)
    matrix.transfer(simulation->world(), simulation->signal_grid()->spec(),
                    simulation->constraints(), start_axes, dt, definition.seed, completed_steps);
  if (mixture) matrix.prune_bonds(bonds, bond_rules);
  report.cells_in_walls = simulation->cells_in_walls();
  report.signals = simulation->last_signal_solve_report();
  advance_reservoirs(dt, overflows, report);
  for (const auto& levels : reservoir_levels) {
    report.reservoirs.emplace_back(levels.begin(), levels.end());
  }
  ++completed_steps;

  apply_assignments();
  if (definition.flow_resolve_interval != 0 && dt > 0.0F) {
    couple_flow(bodies, motion, swim_speeds, report);
  } else if (matrix.viscous && dt > 0 && flow == DeviceFlow::ports && ports_drive(ports)) {
    solve_flow({});
    report.flow_resolved = true;
    report.ports = port_states;
  }
  static_assert(std::is_nothrow_move_assignable_v<StepReport>);
  last = std::move(report);
}

ModelBuilder::ModelBuilder(std::string name) {
  definition_.name = std::move(name);
}

ModelBuilder& ModelBuilder::on(Backend backend) {
  backend_ = backend;
  return *this;
}

ModelBuilder& ModelBuilder::seed(std::uint64_t seed) {
  definition_.seed = seed;
  return *this;
}

ModelBuilder& ModelBuilder::inside(Environment environment) {
  definition_.environment = std::move(environment);
  return *this;
}

ModelBuilder& ModelBuilder::inoculate(const Strain& strain, std::vector<Founder> founders) {
  definition_.strains.push_back(strain);
  definition_.founders.push_back(std::move(founders));
  return *this;
}

ModelBuilder& ModelBuilder::mechanics(Mechanics mechanics) {
  definition_.mechanics = mechanics;
  return *this;
}

ModelBuilder& ModelBuilder::without_mechanics() {
  definition_.mechanics.reset();
  return *this;
}

ModelBuilder& ModelBuilder::resolving_flow_every(std::uint64_t steps, FlowFeedback feedback) {
  if (steps == 0) {
    throw ModelError("the flow must be re-solved at least every step");
  }
  definition_.flow_resolve_interval = steps;
  definition_.flow_feedback = feedback;
  return *this;
}

ModelBuilder& ModelBuilder::solving_flow_to(float tolerance, std::uint32_t max_iterations) {
  if (!std::isfinite(tolerance) || tolerance <= 0.0F) {
    throw ModelError("the flow tolerance must be finite and positive");
  }
  if (max_iterations == 0) {
    throw ModelError("the flow solve needs at least one iteration");
  }
  definition_.flow_tolerance = tolerance;
  definition_.flow_max_iterations = max_iterations;
  return *this;
}

ModelBuilder& ModelBuilder::refreshing_degradation_every(std::uint64_t steps,
                                                         float averaging_radius) {
  definition_.degradation_interval = steps;
  definition_.degradation_radius = averaging_radius;
  return *this;
}

ModelBuilder& ModelBuilder::reserving(std::size_t cells) {
  definition_.reserved_capacity = cells;
  return *this;
}

ModelBuilder& ModelBuilder::stepping_by(float dt) {
  if (!(std::isfinite(dt) && dt > 0.0F)) {
    throw ModelError("a model's time step must be positive and finite");
  }
  definition_.time_step = dt;
  return *this;
}

ModelBuilder& ModelBuilder::resource_name(std::string name) {
  if (!detail::is_resource_name(name)) {
    throw ModelError(
        "a resource name is lower-case letters, digits, hyphens, and dots, at most "
        "253 characters");
  }
  definition_.resource_name = std::move(name);
  return *this;
}

ModelBuilder& ModelBuilder::describing(std::string description) {
  definition_.description = std::move(description);
  return *this;
}

namespace {

[[nodiscard]] std::string reasons_of(const std::vector<DocumentIssue>& issues) {
  std::string text = "the model is not known to be well posed";
  for (const auto& issue : issues) {
    text += "\n  " + issue.message;
  }
  return text;
}

}  // namespace

IllPosedModelError::IllPosedModelError(std::vector<DocumentIssue> issues)
    : ModelError(reasons_of(issues), issues.empty() ? std::string() : issues.front().path),
      issues_(std::move(issues)) {
}

double seconds_per(TimeUnit unit) noexcept {
  switch (unit) {
    case TimeUnit::second:
      return 1.0;
    case TimeUnit::minute:
      return 60.0;
    case TimeUnit::hour:
      return 3600.0;
  }
  return 60.0;
}

ModelBuilder& ModelBuilder::time_unit(TimeUnit unit) {
  definition_.time_unit = unit;
  return *this;
}

ModelBuilder& ModelBuilder::about(const JsonValue& about) {
  try {
    definition_.about = detail::decode_about(about, detail::JsonPath{});
  } catch (const detail::LocatedJsonError& error) {
    throw ModelError("about" + error.path().substr(1) + ": " + error.reason());
  }
  return *this;
}

ModelBuilder& ModelBuilder::reference(ReferenceSubject subject, std::string name,
                                      std::string qualifier, std::string resource) {
  ModelReference reference{.subject = subject,
                           .name = std::move(name),
                           .qualifier = std::move(qualifier),
                           .resource = std::move(resource)};
  try {
    detail::check_reference(reference, detail::JsonPath{});
  } catch (const detail::LocatedJsonError& error) {
    throw ModelError(error.reason());
  }
  definition_.references.push_back(std::move(reference));
  return *this;
}

Model ModelBuilder::build() const {
  return Model(definition_, backend_);
}

ModelBuilder Model::builder(std::string name) {
  return ModelBuilder(std::move(name));
}

Model::Model(std::unique_ptr<Impl> impl) : impl_(std::move(impl)) {
}

Model::Model(ModelDefinition definition, Backend backend)
    : impl_(std::make_unique<Impl>(std::move(definition), backend)) {
  impl_->build();
}

Model::Model(const RunDefinition& run) : Model(run, run.backend) {
}

Model::Model(const RunDefinition& run, Backend backend)
    : impl_(std::make_unique<Impl>(run_model_definition(run), backend)) {
  impl_->run = run;
  impl_->build();
}

Model Model::load(const std::filesystem::path& path, Backend backend) {
  return restore(load_checkpoint(path), backend);
}

namespace {

// Each reservoir's concentrations as a checkpoint holds them, exactly.
[[nodiscard]] JsonValue reservoirs_json(const std::vector<std::vector<double>>& reservoirs) {
  std::vector<JsonValue> held;
  for (const auto& levels : reservoirs) {
    std::vector<JsonValue> values;
    for (const auto level : levels) {
      values.push_back(JsonValue::number(level));
    }
    held.push_back(JsonValue::array(std::move(values)));
  }
  return JsonValue::array(std::move(held));
}

}  // namespace

Model Model::restore(const CheckpointDocument& document, Backend backend) {
  const auto run = detail::checkpoint_run(document);
  const auto& held = document.model;
  const auto* completed = held.find("completed_steps");
  const auto* reservoirs = held.find("reservoirs");
  const auto* flow = held.find("flow");
  const auto* bonds = held.find("cell_bonds");
  const auto* matrix = held.find("matrix");
  if (completed == nullptr || reservoirs == nullptr || flow == nullptr ||
      held.as_object().size() != (bonds ? 5U : 4U) + (matrix ? 1U : 0U) ||
      !completed->is_integer() || !reservoirs->is_array() || !flow->is_object()) {
    throw CheckpointError(
        "a checkpoint's model holds completed_steps, reservoirs, flow, and definition");
  }
  auto impl = std::make_unique<Impl>(run_model_definition(run), backend);
  impl->run = run;
  impl->validate_definition();
  impl->declare_symbols();
  impl->check_references();
  impl->bond_rules = detail::adhesion_proteins(impl->definition, impl->symbols, backend);
  impl->matrix.configure(impl->definition, backend, impl->bond_rules);
  if (!impl->bond_rules.empty() || !impl->matrix.pools.empty()) impl->check_well_posed();
  impl->adopt(document.simulation);
  // The reservoirs hold what the run left in them.
  for (const auto& reservoir : reservoirs->as_array()) {
    if (!reservoir.is_array()) {
      throw CheckpointError("checkpoint model reservoirs are invalid");
    }
    std::vector<double> levels;
    for (const auto& level : reservoir.as_array()) {
      if (!level.is_number() || !std::isfinite(level.as_number()) || level.as_number() < 0.0) {
        throw CheckpointError("checkpoint model reservoirs are invalid");
      }
      levels.push_back(level.as_number());
    }
    if (levels.size() != impl->symbols.signals.size()) {
      throw CheckpointError("checkpoint model reservoirs do not hold the model's signals");
    }
    impl->reservoir_levels.push_back(std::move(levels));
  }
  if (impl->reservoir_levels.size() != impl->definition.environment.reservoirs().size()) {
    throw CheckpointError("checkpoint model reservoirs do not match the model's");
  }
  impl->compile();
  impl->matrix.restore(matrix, impl->simulation->world());
  const auto mixture =
      impl->matrix.contact_world(impl->simulation->world(), impl->definition.strains.size());
  impl->bonds = detail::restore_bonds(bonds, mixture ? *mixture : impl->simulation->world(),
                                      impl->bond_rules, impl->matrix);
  impl->restore_flow(*flow);
  try {
    impl->completed_steps = std::stoull(completed->as_integer_token());
  } catch (const std::exception&) {
    throw CheckpointError("checkpoint model step count is invalid");
  }
  impl->simulation->validate();
  return Model(std::move(impl));
}

Model::Model(Model&&) noexcept = default;
Model& Model::operator=(Model&&) noexcept = default;
Model::~Model() = default;

void Model::step(float dt) {
  impl_->step(dt);
}

CheckpointDocument Model::checkpoint_document(const JsonValue& provenance) const {
  JsonValue::Object fields{
      {"completed_steps", JsonValue::integer(impl_->completed_steps)},
      {"reservoirs", reservoirs_json(impl_->reservoir_levels)},
      {"flow", JsonValue::object({
                   {"steps_since_solve", JsonValue::integer(impl_->steps_since_flow)},
                   {"exerted", detail::floats_to_json(impl_->solved_deposit)},
                   {"fluid", impl_->fluid_json()},
               })},
      {"definition", run_definition_to_json(run_definition())},
  };
  if (!impl_->matrix.pools.empty())
    fields.push_back({"matrix", impl_->matrix.snapshot(impl_->simulation->world())});
  if (!impl_->bond_rules.empty())
    fields.push_back({"cell_bonds", detail::bonds_json(impl_->bonds)});
  return {
      .simulation = impl_->simulation->checkpoint(),
      .model = JsonValue::object(std::move(fields)),
      .provenance = provenance,
      .source_backend = impl_->simulation->backend_info(),
  };
}

RunOptions run_options(const RunDefinition& run, const std::filesystem::path& directory,
                       const RunOverrides& overrides) {
  RunOptions options{.checkpoint_every = overrides.checkpoint_every.value_or(run.checkpoint_every),
                     .until_cells = overrides.until_cells.has_value() ? overrides.until_cells
                                                                      : run.stop.cell_count,
                     .overwrite = overrides.overwrite,
                     .report_every = overrides.report_every,
                     .provenance = overrides.provenance};
  const auto steps = overrides.steps.has_value() ? overrides.steps : run.stop.steps;
  if (!steps.has_value()) {
    throw ModelError("a step count is required unless the run states stop.steps");
  }
  options.steps = *steps;
  if (!overrides.output.empty()) {
    options.output = overrides.output;
  } else if (!run.output.empty()) {
    options.output =
        directory / std::filesystem::path(std::u8string(run.output.begin(), run.output.end()));
  } else {
    throw ModelError("an output path is required unless the run states one");
  }
  auto dt = overrides.dt.has_value() ? overrides.dt : run.time_step;
  if (!dt.has_value()) {
    dt = run.model.time_step;
  }
  if (!dt.has_value()) {
    throw ModelError("a time step is required unless the model or run states one");
  }
  options.dt = *dt;
  return options;
}

RunDefinition Model::run_definition() const {
  auto run = impl_->run.has_value() ? *impl_->run : run_of(impl_->definition, impl_->backend);
  run.backend = impl_->backend;
  run.backend.experimental_cell_adhesion = false;
  run.backend.experimental_eps = false;
  return run;
}

void Model::save(const std::filesystem::path& path, const JsonValue& provenance) const {
  save_checkpoint(path, checkpoint_document(provenance));
}

RunReport Model::run(const RunOptions& options) {
  if (options.until_cells.has_value() && *options.until_cells == 0) {
    throw std::invalid_argument("the cell-count threshold must be positive");
  }
  if (!std::isfinite(options.dt) || options.dt < 0.0F) {
    throw std::invalid_argument("time step must be finite and non-negative");
  }
  if (!options.provenance.is_object()) {
    throw std::invalid_argument("run provenance must be a JSON object");
  }
  const auto writes = !options.output.empty();
  if (options.checkpoint_every != 0 && !writes) {
    throw std::invalid_argument("periodic checkpoints need an output path");
  }
  std::vector<std::filesystem::path> periodic;
  if (writes) {
    if (!options.output.parent_path().empty()) {
      std::filesystem::create_directories(options.output.parent_path());
    }
    if (options.checkpoint_every != 0) {
      for (auto step = options.checkpoint_every; step <= options.steps;
           step += options.checkpoint_every) {
        periodic.push_back(periodic_path(options.output, step));
        if (step > std::numeric_limits<std::uint64_t>::max() - options.checkpoint_every) {
          break;
        }
      }
    }
    if (!options.overwrite) {
      for (const auto& path : periodic) {
        if (std::filesystem::exists(path)) {
          throw FileError("output already exists: " + path.string());
        }
      }
      if (std::filesystem::exists(options.output)) {
        throw FileError("output already exists: " + options.output.string());
      }
    }
  }
  impl_->simulation->validate();

  const auto reached = [&] {
    return options.until_cells.has_value() && cell_count() >= *options.until_cells;
  };
  const auto record = [&](std::uint64_t completed, const char* status, const char* reason) {
    auto members = options.provenance.as_object();
    std::erase_if(members, [](const JsonMember& member) { return member.key == "run"; });
    members.push_back(
        {"run", JsonValue::object({
                    {"status", JsonValue::string(status)},
                    {"completed_steps", JsonValue::integer(completed)},
                    {"requested_steps", JsonValue::integer(options.steps)},
                    {"dt", JsonValue::number(static_cast<double>(options.dt))},
                    {"stop_reason", reason == nullptr ? JsonValue{} : JsonValue::string(reason)},
                    {"stopping", JsonValue::object({
                                     {"maximum_steps", JsonValue::integer(options.steps)},
                                     {"cell_count", options.until_cells.has_value()
                                                        ? JsonValue::integer(*options.until_cells)
                                                        : JsonValue{}},
                                 })},
                })});
    return JsonValue::object(std::move(members));
  };

  RunReport report;
  report.output = options.output;
  bool stopped = reached();
  bool interrupted = false;
  for (std::uint64_t step = 1; !stopped && step <= options.steps; ++step) {
    if (options.interrupt != nullptr && options.interrupt->load(std::memory_order_relaxed)) {
      interrupted = true;
      break;
    }
    impl_->step(options.dt);
    report.completed_steps = step;
    stopped = reached();
    if (options.report_every != 0 &&
        (step % options.report_every == 0 || step == options.steps || stopped)) {
      std::fprintf(stderr, "step %llu/%llu time=%.9g cells=%zu\n",
                   static_cast<unsigned long long>(step),
                   static_cast<unsigned long long>(options.steps), time(), cell_count());
    }
    if (options.checkpoint_every != 0 && step % options.checkpoint_every == 0) {
      const auto finished = stopped || step == options.steps;
      const auto path = periodic_path(options.output, step);
      save(path, record(step, finished ? "complete" : "running",
                        stopped                 ? "cell_count"
                        : step == options.steps ? "step_limit"
                                                : nullptr));
      report.periodic_checkpoints.push_back(path);
    }
  }
  report.stop_reason = stopped       ? StopReason::cell_count
                       : interrupted ? StopReason::interrupted
                                     : StopReason::step_limit;
  report.time = time();
  report.cell_count = cell_count();
  if (writes) {
    save(options.output, record(report.completed_steps, interrupted ? "interrupted" : "complete",
                                stopped       ? "cell_count"
                                : interrupted ? "interrupted"
                                              : "step_limit"));
  }
  return report;
}

const std::string& Model::name() const noexcept {
  return impl_->definition.name;
}

double Model::time() const noexcept {
  return impl_->simulation->time();
}

std::uint64_t Model::completed_steps() const noexcept {
  return impl_->completed_steps;
}

std::size_t Model::cell_count() const noexcept {
  return impl_->simulation->cell_count();
}

std::size_t Model::cell_count(const Strain& strain) const {
  const auto index = index_of(impl_->strain_names, strain.name());
  if (index == impl_->strain_names.size()) {
    throw ModelError("the model does not inoculate strain '" + strain.name() + "'");
  }
  const auto types = impl_->simulation->world().cell_attributes().cell_types;
  return static_cast<std::size_t>(std::ranges::count(types, static_cast<std::int32_t>(index)));
}

CellRange Model::cells() const noexcept {
  return {this, cell_count()};
}

FieldView Model::operator[](const Signal& signal) const {
  const auto index = index_of(impl_->symbols.signals, signal.name);
  if (index == impl_->symbols.signals.size()) {
    throw ModelError("the model carries no signal '" + signal.name + "'");
  }
  const auto* grid = impl_->simulation->signal_grid();
  const auto site_count = grid->spec().site_count();
  return {grid->spec().shape, grid->levels().subspan(index * site_count, site_count)};
}

const StepReport& Model::last_step() const noexcept {
  return impl_->last;
}

const ModelDefinition& Model::definition() const noexcept {
  return impl_->definition;
}

const SymbolTable& Model::symbols() const noexcept {
  return impl_->symbols;
}

JsonValue Model::matrix_state(const Signal& signal) const {
  if (!impl_->simulation->has_signal_grid()) throw ModelError("no EPS in this model");
  return impl_->matrix.report(impl_->simulation->world(), *impl_->simulation->signal_grid(),
                              signal);
}

std::span<const CellBond> Model::cell_bonds() const noexcept {
  return impl_->bonds;
}

ContactGraph Model::find_cell_contacts() const {
  return impl_->simulation->find_cell_contacts();
}

ExternalContactGraph Model::find_external_contacts() const {
  return impl_->simulation->find_external_contacts();
}

std::vector<Link> Model::links() const {
  return impl_->simulation->links();
}

std::vector<Joint> Model::joints() const {
  return impl_->simulation->joints();
}

std::optional<CellId> Model::lineage_parent(CellId id) const noexcept {
  return impl_->simulation->lineage_parent(id);
}

std::vector<float> Model::sample_signals(Vec3 position) const {
  return impl_->simulation->sample_signals(position);
}

std::vector<float> Model::wall_shear_stress() const {
  const auto* grid = impl_->simulation->signal_grid();
  if (grid == nullptr || !grid->spec().velocity_field.has_value()) {
    throw ModelError("wall shear stress needs a device with a flow");
  }
  if (impl_->flow_solver != FlowSolverKind::resolved) {
    throw ModelError(
        "wall shear stress needs resolved flow: the shallow solver carries no "
        "profile across its gap, whose floor and roof bear 6 viscosity u / H at a "
        "column's mean speed u and height H");
  }
  return microsimulator::wall_shear_stress(grid->spec(), impl_->fluid().viscosity);
}

Simulation& detail::ModelAccess::simulation(Model& model) noexcept {
  return *model.impl_->simulation;
}

const Simulation& detail::ModelAccess::simulation(const Model& model) noexcept {
  return *model.impl_->simulation;
}

namespace {

[[nodiscard]] ChannelMetadata labels_of(const SymbolTable& symbols) {
  const auto labels = [](const std::vector<std::string>& names) {
    return ChannelMetadata::Labels(names.begin(), names.end());
  };
  return {.species = labels(symbols.species), .signals = labels(symbols.signals)};
}

}  // namespace

const detail::MatrixState& detail::ModelAccess::matrix(const Model& model) noexcept {
  return model.impl_->matrix;
}

ChannelMetadata detail::channel_metadata(const Model& model) {
  return labels_of(model.symbols());
}

RunDefinition detail::checkpoint_run(const CheckpointDocument& document) {
  const auto* definition = document.model.find("definition");
  if (definition == nullptr) {
    throw CheckpointError("checkpoint does not hold a model");
  }
  return resolve_document(*definition);
}

ChannelMetadata detail::channel_metadata(const CheckpointDocument& document) {
  return labels_of(ModelAccess::symbols(run_model_definition(checkpoint_run(document))));
}

SymbolTable detail::ModelAccess::symbols(ModelDefinition definition) {
  Model::Impl impl(std::move(definition), Backend::cpu());
  impl.declare_symbols();
  return std::move(impl.symbols);
}

float FieldView::operator()(std::uint32_t x, std::uint32_t y, std::uint32_t z) const {
  if (x >= shape_.x || y >= shape_.y || z >= shape_.z) {
    throw std::out_of_range("field site is outside the lattice");
  }
  return data_[((static_cast<std::size_t>(x) * shape_.y) + y) * shape_.z + z];
}

CellId CellRef::id() const noexcept {
  return detail::ModelAccess::simulation(*model_).world().geometry_state().ids[slot_];
}

Vec3 CellRef::position() const noexcept {
  const auto geometry = detail::ModelAccess::simulation(*model_).world().geometry_state();
  return {geometry.position_x[slot_], geometry.position_y[slot_], geometry.position_z[slot_]};
}

Vec3 CellRef::direction() const noexcept {
  const auto geometry = detail::ModelAccess::simulation(*model_).world().geometry_state();
  return {geometry.direction_x[slot_], geometry.direction_y[slot_], geometry.direction_z[slot_]};
}

float CellRef::length() const noexcept {
  return detail::ModelAccess::simulation(*model_).world().geometry_state().lengths[slot_];
}

float CellRef::radius() const noexcept {
  return detail::ModelAccess::simulation(*model_).world().geometry_state().radii[slot_];
}

float CellRef::growth_rate() const noexcept {
  return detail::ModelAccess::simulation(*model_).world().cell_attributes().growth_rates[slot_];
}

bool CellRef::fixed() const noexcept {
  return detail::ModelAccess::simulation(*model_).world().cell_attributes().fixed[slot_] != 0;
}

const std::string& CellRef::strain() const {
  const auto type =
      detail::ModelAccess::simulation(*model_).world().cell_attributes().cell_types[slot_];
  return model_->impl_->strain_names.at(static_cast<std::size_t>(type));
}

float CellRef::operator[](const Species& species) const {
  const auto& names = model_->symbols().species;
  const auto index = index_of(names, species.name);
  if (index == names.size()) {
    throw ModelError("the model holds no species '" + species.name + "'");
  }
  return detail::ModelAccess::simulation(*model_)
      .world()
      .species_state()
      .levels[(slot_ * names.size()) + index];
}

float CellRef::operator[](const Property& property) const {
  const auto& names = model_->symbols().properties;
  const auto index = index_of(names, property.name);
  if (index == names.size()) {
    throw ModelError("the model holds no property '" + property.name + "'");
  }
  return detail::ModelAccess::simulation(*model_)
      .world()
      .property_state()
      .values[(slot_ * names.size()) + index];
}

}  // namespace microsimulator
