// Tests each backend's kernels against worked examples.
//
// The files under tests/examples/ are written by lean/WriteExamples.lean. Each
// holds examples of one quantity of the model: a grid, its inputs by position,
// and for every value of the answer the exact rational number and a scale for
// the rounding in a computed one. They say nothing of the engine. The table
// below does: which kernel computes the quantity, which input is which of its
// arguments, and how many roundings k the longest path to a value takes. A
// backend passes when, at every value,
//
//   |computed - exact| <= gamma_k * scale,  gamma_k = k u / (1 - k u),
//
// for the unit roundoff u of the arithmetic the backend computes in. For a
// solve the example holds the equations in place of the answer, and the test
// puts the computed answer into them. This is a test on these examples, and no
// proof of the kernels.

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "backend_devices.hpp"
#include "core/flow_depth_system.hpp"
#include "core/flow_grid.hpp"
#include "core/kernel_probe.hpp"
#include "microsimulator/json.hpp"
#include "step_probes.hpp"

#if defined(MICROSIMULATOR_HAS_METAL)
#include "metal/metal_flow.hpp"
#endif
#if defined(MICROSIMULATOR_HAS_CUDA)
#include "cuda/cuda_flow_kernels.hpp"
#endif

namespace {

using microsimulator::BackendKind;
using microsimulator::JsonValue;
using microsimulator::detail::ActiveDepthSystem;
using microsimulator::detail::FlowGridLayout;
using microsimulator::detail::KernelProbe;
using microsimulator::detail::ProbeOutputs;

// What a kernel is handed for one argument: quantities of the example one after
// another, in binary32 or in the binary64 a few kernels take; a one where any
// of them holds a value that is not zero; or a number the examples do not speak
// of. The shallow solver numbers the fluid sites alone, so its operator takes a
// quantity at those, the number of the fluid site across each of a site's six
// faces, and a quantity on each of the six.
struct Input {
  enum class Kind { quantities, wide, any, constant, at_fluid, neighbors, on_six_faces };
  std::string argument;
  std::vector<std::string> quantities;
  Kind kind{Kind::quantities};
  double constant{0.0};
};

Input as(Input::Kind kind, std::string argument, std::vector<std::string> quantities = {}) {
  return {.argument = std::move(argument),
          .quantities = std::move(quantities),
          .kind = kind,
          .constant = 0.0};
}

Input constant(std::string argument, double value) {
  return {.argument = std::move(argument),
          .quantities = {},
          .kind = Input::Kind::constant,
          .constant = value};
}

// A buffer a kernel returns: the answers it holds one after another, and the
// roundings of the longest path to a value of it.
struct Output {
  std::string name;
  std::vector<std::string> answers;
  int roundings;
  // Whether the buffer holds the fluid sites alone.
  bool at_fluid{false};
};

// The precision of the arithmetic, in bits, on each backend. Zero where the
// backend has no kernel of its own, because the host does the work for all.
struct Precision {
  int cpu{53};
  int metal{24};
  int cuda{24};

  [[nodiscard]] int of(BackendKind backend) const {
    return backend == BackendKind::cpu ? cpu : backend == BackendKind::metal ? metal : cuda;
  }
};

constexpr Precision on_the_host{.cpu = 24, .metal = 0, .cuda = 0};
constexpr Precision in_binary32{.cpu = 24, .metal = 24, .cuda = 24};

// The buffers of a port combination, which hold the three ports one after
// another.
const std::vector<Input>& port_inputs() {
  static const std::vector<Input> inputs{
      {"speed", {"states a speed"}},
      {"value", {"stated"}},
      {"signed_areas", {"signed area"}},
      {"pressure_scale", {"unit of pressure"}},
      {"velocities", {"flow of port 0", "flow of port 1", "flow of port 2"}},
      {"pressures", {"pressure of port 0", "pressure of port 1", "pressure of port 2"}},
      {"port_faces", {"faces of port 0", "faces of port 1", "faces of port 2"}},
      {"cells", {"cells push"}},
      {"driven_velocity", {"flow of the cells"}},
      {"driven_pressure", {"pressure of the cells"}}};
  return inputs;
}

// The elimination runs in binary64, whose roundings are lost in those of the
// results to binary32: of a field that was solved for, of the sum, and of what
// is read off the sum.
const std::vector<Output>& port_outputs() {
  static const std::vector<Output> outputs{{"velocity", {"velocity"}, 3},
                                           {"pressure", {"pressure"}, 3},
                                           {"port_pressure", {"pressure of each port"}, 2},
                                           {"port_flux", {"flux of each port"}, 4},
                                           {"port_mean_speed", {"mean speed of each port"}, 4}};
  return outputs;
}

struct KernelOfExamples {
  // The file of tests/examples/.
  std::string file;
  std::string kernel;
  std::vector<Input> inputs;
  std::vector<Output> outputs;
  Precision precision{};
};

// Where the scale of an answer comes from the arithmetic of rounded numbers it
// already counts the roundings, in the order in which the definition is
// written. The factor two leaves room for a kernel that takes its operations in
// another order.
constexpr int counted = 2;

// The tolerance to which the solve is asked to bring its residual.
constexpr double solve_tolerance = 0x1p-20;

// The cells, contacts, and links of a contact substep, and the multipliers it
// is evaluated at.
const std::vector<Input>& contact_inputs() {
  static const std::vector<Input> inputs{{"dt", {"substep"}},
                                         {"surface_friction", {"friction"}},
                                         {"contact_compliance", {"compliance of cells"}},
                                         {"wall_compliance", {"compliance of walls"}},
                                         {"recovery", {"most overlap closed"}},
                                         {"axial_compliance", {"compliance of length"}},
                                         {"free_load", {"free load"}},
                                         {"stall_load", {"stall load"}},
                                         {"centers", {"centers and lengths"}},
                                         {"axes", {"axes and radii"}},
                                         {"fixed_cells", {"held"}},
                                         {"drift", {"fluid"}},
                                         {"drags", {"drags"}},
                                         {"rates", {"growth"}},
                                         {"swim_speeds", {"swimming"}},
                                         {"strains", {"strains"}},
                                         {"holds", {"holds"}},
                                         {"contact_cells", {"contact cells"}},
                                         {"contact_places", {"contact places"}},
                                         {"contact_normals", {"contact normals"}},
                                         {"link_cells", {"link cells"}},
                                         {"link_poles", {"link poles"}},
                                         {"link_anchors", {"link anchors"}},
                                         {"link_compliances", {"link compliances"}},
                                         {"link_capacities", {"link capacities"}},
                                         {"joint_cells", {"joint cells"}},
                                         {"joint_compliances", {"joint compliances"}},
                                         {"multipliers", {"forces"}}};
  return inputs;
}

const std::vector<Output>& contact_outputs() {
  static const std::vector<Output> outputs{
      {"first_force", {"force on the first cell"}, counted},
      {"first_torque", {"torque on the first cell"}, counted},
      {"first_lever", {"lever on the first cell"}, counted},
      {"second_force", {"force on the second cell"}, counted},
      {"second_torque", {"torque on the second cell"}, counted},
      {"second_lever", {"lever on the second cell"}, counted},
      {"offset", {"offset"}, counted},
      {"most_pull", {"most pull"}, counted},
      {"compliance", {"compliance"}, counted},
      {"multipliers", {"limited forces"}, counted},
      {"velocity", {"velocity"}, counted},
      {"angular_velocity", {"turning"}, counted},
      {"load", {"axial load"}, counted},
      {"length_rate", {"rate of length"}, counted},
      {"gaps", {"gap"}, counted},
      {"center", {"center after"}, counted},
      {"length", {"length after"}, counted},
      {"compression", {"compression after"}, counted},
      {"growth", {"growth after"}, counted},
      {"hydro", {"force of the fluid"}, counted},
      {"tension", {"tension"}, counted}};
  return outputs;
}

const std::vector<KernelOfExamples>& kernels() {
  static const std::vector<KernelOfExamples> table{
      {.file = "momentum",
       .kernel = "resolved_flow_momentum",
       .inputs = {{"input", {"velocity"}},
                  {"active", {"carries flow"}},
                  {"exists", {"touches fluid"}},
                  {"face_drag", {"drag"}}},
       .outputs = {{"output", {"A u"}, 10}}},
      {.file = "divergence",
       .kernel = "resolved_flow_divergence",
       .inputs = {{"velocity", {"velocity"}}, {"fluid", {"fluid"}}, {"weight", {"open share"}}},
       .outputs = {{"divergence", {"D W u"}, 5}}},
      {.file = "gradient",
       .kernel = "resolved_flow_gradient",
       .inputs = {{"pressure", {"pressure"}}, {"fluid", {"fluid"}}, {"active", {"carries flow"}}},
       .outputs = {{"gradient", {"G p"}, 2}}},
      {.file = "flow_equations",
       .kernel = "resolved_flow_block_operator",
       .inputs = {{"input", {"velocity", "pressure"}},
                  {"active", {"carries flow"}},
                  {"exists", {"touches fluid"}},
                  {"face_drag", {"drag"}},
                  {"fluid", {"fluid"}},
                  {"continuity_scale", {"scale"}},
                  {"weight", {"open share"}}},
       .outputs = {{"output", {"A u + G p", "c D W u"}, 11}}},
      // The answers of a solve are its unknowns, in the order of the equations.
      {.file = "flow",
       .kernel = "resolved_flow_solve",
       .inputs = {{"fluid", {"fluid"}},
                  {"drag", {"drag"}},
                  {"axis", {"axis"}},
                  constant("relative_tolerance", solve_tolerance)},
       .outputs = {{"velocity", {}, 1}, {"pressure", {}, 1}},
       .precision = in_binary32},
      {.file = "walls",
       .kernel = "resolved_flow_assembly",
       .inputs = {{"obstacles", {"solid"}},
                  {"stated", {"knows its walls"}},
                  {"wall_distance", {"distance to a wall"}},
                  {"drag", {"drag of cells"}},
                  {"open", {"opened"}}},
       .outputs = {{"fluid", {"fluid"}, 0},
                   {"active", {"carries flow"}, 0},
                   {"exists", {"touches fluid"}, 0},
                   {"face_drag", {"drag"}, counted},
                   {"flux_weight", {"share"}, counted}},
       .precision = on_the_host},
      {.file = "force",
       .kernel = "resolved_flow_force",
       .inputs = {{"fluid", {"fluid"}},
                  {"active", {"carries flow"}},
                  {"boundary_pressure", {"held pressure"}},
                  as(Input::Kind::any, "has_known_pressure", {"known pressure"}),
                  {"known_pressure", {"known pressure"}},
                  as(Input::Kind::any, "has_cells",
                     {"push along x", "push along y", "push along z"}),
                  {"source_x", {"push along x"}},
                  {"source_y", {"push along y"}},
                  {"source_z", {"push along z"}}},
       .outputs = {{"force", {"force"}, counted}},
       .precision = on_the_host},
      // A value of the energy passes through the seven roundings of the
      // operator, a product, and at most every addition of a sum over the
      // sites, of which no example has more than 84.
      {.file = "pressure_operator",
       .kernel = "pressure_operator_dot",
       .inputs = {{"input", {"pressure"}},
                  {"diagonal", {"diagonal"}},
                  {"lower", {"below along x", "below along y", "below along z"}},
                  {"upper", {"above along x", "above along y", "above along z"}}},
       .outputs = {{"output", {"P p"}, 7}, {"dot", {"energy"}, 7 + 1 + 83}}},
      // Metal computes in pairs of binary32 numbers, which hold 45 bits.
      {.file = "pressure_operator",
       .kernel = "depth_flow_operator",
       .inputs = {as(Input::Kind::at_fluid, "input", {"pressure"}),
                  as(Input::Kind::at_fluid, "boundary_conductance", {"given up at the edge"}),
                  as(Input::Kind::neighbors, "neighbors"),
                  as(Input::Kind::on_six_faces, "conductance", {"mobility"})},
       .outputs = {{"output", {"P p"}, 10, true}},
       .precision = {.cpu = 53, .metal = 45, .cuda = 53}},
      {.file = "shallow_velocity",
       .kernel = "depth_flow_velocity",
       .inputs = {as(Input::Kind::wide, "pressure", {"pressure"}),
                  {"mobility", {"mobility"}},
                  {"face_conductance", {"inward conductance of the edge"}},
                  {"face_pressure", {"held pressure"}}},
       .outputs = {{"velocity", {"velocity"}, counted}},
       .precision = in_binary32},
      // One combines flows that were kept, the other solves for them anew.
      {.file = "ports",
       .kernel = "port_flow_combination",
       .inputs = port_inputs(),
       .outputs = port_outputs(),
       .precision = on_the_host},
      {.file = "ports",
       .kernel = "port_superposition",
       .inputs = port_inputs(),
       .outputs = port_outputs(),
       .precision = on_the_host},
      {.file = "drift",
       .kernel = "drift_rates",
       .inputs = {{"centers", {"centers and lengths"}},
                  {"axes", {"axes and radii"}},
                  {"fixed_cells", {"held"}},
                  {"solid", {"solid"}},
                  as(Input::Kind::any, "obstacles", {"solid"}),
                  {"faces", {"velocity"}},
                  {"origin_x", {"first site, x"}},
                  {"origin_y", {"first site, y"}},
                  {"origin_z", {"first site, z"}},
                  {"dt", {"step"}}},
       .outputs = {{"rates", {"velocity and angular velocity"}, counted}},
       .precision = in_binary32},
      {.file = "contact_substep",
       .kernel = "contact_substep",
       .inputs = contact_inputs(),
       .outputs = contact_outputs(),
       .precision = in_binary32},
      {.file = "contact_substep",
       .kernel = "contact_substep_by_steps",
       .inputs = contact_inputs(),
       .outputs = contact_outputs(),
       .precision = in_binary32},
      {.file = "link_anchor",
       .kernel = "link_binding",
       .inputs = {{"held", {"links held"}},
                  {"added", {"links added"}},
                  {"anchor", {"anchor"}},
                  {"end", {"end of the pole"}}},
       .outputs = {{"count", {"links"}, 0}, {"anchor", {"anchor after"}, counted}},
       .precision = on_the_host},
      {.file = "division",
       .kernel = "cell_division",
       .inputs = {{"center", {"center"}},
                  {"axis", {"axis"}},
                  {"length", {"length"}},
                  {"radius", {"radius"}},
                  {"fraction", {"fraction"}},
                  {"way", {"way"}},
                  {"draws", {"draws"}}},
       .outputs = {{"lengths", {"lengths"}, counted},
                   {"centers", {"centers"}, counted},
                   {"axes", {"axes"}, counted}},
       .precision = on_the_host},
      {.file = "crowding",
       .kernel = "crowded_diffusivity",
       .inputs = {{"inside", {"diffusivity inside"}}, {"fraction", {"volume fraction"}}},
       .outputs = {{"share", {"share"}, counted}},
       .precision = on_the_host},
      {.file = "shedding",
       .kernel = "matrix_shedding",
       .inputs = {{"center", {"center"}},
                  {"axis", {"axis"}},
                  {"length", {"length"}},
                  {"radius", {"radius"}},
                  {"particle_radius", {"particle radius"}},
                  {"share", {"share shed"}},
                  {"draw", {"count draw"}},
                  {"height", {"height draw"}},
                  {"way", {"way draw"}}},
       .outputs = {{"count", {"count"}, 0}, {"place", {"place"}, counted}},
       .precision = on_the_host},
      {.file = "reactions",
       .kernel = "reactions",
       .inputs = {{"counts", {"counts"}},
                  {"streams", {"streams"}},
                  {"constants", {"constants"}},
                  {"molecules", {"molecules"}},
                  {"changes", {"changes"}},
                  {"dt", {"step"}}},
       .outputs = {{"counts", {"counts after"}, 0}},
       .precision = in_binary32},
      {.file = "sharing",
       .kernel = "sharing",
       .inputs = {{"biomass", {"biomass"}}, {"draws", {"draws"}}},
       .outputs = {{"first", {"first"}, 0}, {"second", {"second"}, 0}},
       .precision = on_the_host},
      {.file = "growth",
       .kernel = "cell_growth",
       .inputs = {{"lengths", {"lengths"}},
                  {"compressions", {"compressions"}},
                  {"growth_rates", {"growth rates"}},
                  {"radii", {"radii"}},
                  {"dt", {"step"}}},
       .outputs = {{"lengths", {"lengths after"}, counted}},
       .precision = on_the_host},
      {.file = "wall_shear",
       .kernel = "wall_shear",
       .inputs = {{"velocity", {"velocity"}},
                  {"fluid", {"fluid"}},
                  {"viscosity", {"viscosity"}},
                  {"reach", {"distance to a solid"}}},
       .outputs = {{"shear", {"wall shear"}, counted}},
       .precision = on_the_host},
      {.file = "dilution",
       .kernel = "dilution",
       .inputs = {{"lengths", {"lengths"}}, {"added", {"added"}}, {"radii", {"radii"}}},
       .outputs = {{"dilution", {"dilution"}, counted}},
       .precision = on_the_host},
      // The answer solves the equations of a step, and its error is at most the
      // residual the solve leaves, which is measured in the largest size of an
      // equation. Evaluating a residual rounds a conductance (three), a
      // diffusive flux (four), the increment of the limiter (five) and its
      // product with a velocity over a spacing (three), the nine additions of
      // three axes, and the reaction and the step (six). The solve stops at a
      // root mean square of two roundings of the right-hand side and four of
      // the first residual, and over the 60 sites of the larger example no
      // residual is more than eight times that.
      {.file = "transport",
       .kernel = "transport_step",
       .inputs = {{"obstacles", {"solid"}},
                  {"velocity", {"velocity"}},
                  {"levels", {"concentration before"}},
                  {"source_rates", {"source"}},
                  {"loss_rates", {"loss rate"}},
                  {"diffusion", {"diffusivity"}},
                  {"diffusion_share", {"share of the diffusivity"}},
                  {"open", {"open to reservoirs"}},
                  {"reservoirs", {"reservoirs"}},
                  {"limited", {"limited"}},
                  {"dt", {"step"}}},
       .outputs = {{"levels", {"concentration after"}, 3 + 4 + 5 + 3 + 9 + 6 + (8 * (2 + 4))}},
       .precision = in_binary32},
      {.file = "transport",
       .kernel = "transport_step_by_sweeps",
       .inputs = {{"obstacles", {"solid"}},
                  {"velocity", {"velocity"}},
                  {"levels", {"concentration before"}},
                  {"source_rates", {"source"}},
                  {"loss_rates", {"loss rate"}},
                  {"diffusion", {"diffusivity"}},
                  {"diffusion_share", {"share of the diffusivity"}},
                  {"open", {"open to reservoirs"}},
                  {"reservoirs", {"reservoirs"}},
                  {"limited", {"limited"}},
                  {"dt", {"step"}}},
       .outputs = {{"levels", {"concentration after"}, 3 + 4 + 5 + 3 + 9 + 6 + (8 * (2 + 4))}},
       .precision = in_binary32},
  };
  return table;
}

const JsonValue& member(const JsonValue& object, const std::string& key) {
  const auto* value = object.find(key);
  if (value == nullptr) {
    throw std::runtime_error("the example has no member " + key);
  }
  return *value;
}

// An exact rational as the unevaluated sum hi + lo of two binary64 numbers: hi
// the quotient p / q rounded to nearest, and lo the remainder p - hi q, which
// is a binary64 number, over q. The sum is within about 2^-106 of p / q, so a
// value computed in binary64 is compared with the exact one and not with its
// rounding.
struct Exact {
  double hi{0.0};
  double lo{0.0};
};

double integer(const std::string& digits) {
  const auto value = std::stoll(digits);
  if (std::abs(value) > (std::int64_t{1} << 53)) {
    throw std::runtime_error(digits + " is too large for binary64 to hold exactly");
  }
  return static_cast<double>(value);
}

Exact rational(const JsonValue& value) {
  const auto& text = value.as_string();
  const auto slash = text.find('/');
  const double p = integer(text.substr(0, slash));
  const double q = slash == std::string::npos ? 1.0 : integer(text.substr(slash + 1));
  const double hi = p / q;
  return {.hi = hi, .lo = std::fma(-hi, q, p) / q};
}

// Appends a quantity to a buffer in the engine's own layout: a number, a list
// of numbers, the sites, or the faces of the three components.
void append(const FlowGridLayout& layout, const JsonValue& quantity, std::vector<Exact>& buffer) {
  const auto start = buffer.size();
  const auto place = [&](const JsonValue& values, const auto& index) {
    for (std::uint32_t x = 0; x < values.as_array().size(); ++x) {
      const auto& plane = values.as_array()[x].as_array();
      for (std::uint32_t y = 0; y < plane.size(); ++y) {
        const auto& row = plane[y].as_array();
        for (std::uint32_t z = 0; z < row.size(); ++z) {
          buffer.at(start + index(x, y, z)) = rational(row[z]);
        }
      }
    }
  };
  if (quantity.is_array() &&
      (quantity.as_array().empty() || !quantity.as_array().front().is_array())) {
    for (const auto& value : quantity.as_array()) {
      buffer.push_back(rational(value));
    }
  } else if (quantity.is_array()) {
    buffer.resize(start + layout.site_count());
    place(quantity, [&](auto x, auto y, auto z) { return layout.site_index(x, y, z); });
  } else if (quantity.is_object()) {
    buffer.resize(start + layout.total_face_count());
    const std::array<std::string, 3> names{"x", "y", "z"};
    for (std::size_t component = 0; component < 3; ++component) {
      place(member(quantity, names[component]),
            [&](auto x, auto y, auto z) { return layout.face_index(component, x, y, z); });
    }
  } else {
    buffer.push_back(rational(quantity));
  }
}

// The indices of the fluid sites, in order.
std::vector<std::size_t> fluid_sites(const FlowGridLayout& layout, const JsonValue& inputs) {
  std::vector<Exact> fluid;
  append(layout, member(inputs, "fluid"), fluid);
  std::vector<std::size_t> sites;
  for (std::size_t site = 0; site < fluid.size(); ++site) {
    if (fluid[site].hi != 0.0) {
      sites.push_back(site);
    }
  }
  return sites;
}

// What the shallow solver's operator is handed for the six faces of each fluid
// site, the lower and the upper one along each axis: the number of the fluid
// site across a face that carries flow, or the value on that face.
std::vector<double> six_faces(const FlowGridLayout& layout, const JsonValue& inputs,
                              const Input& input) {
  const auto sites = fluid_sites(layout, inputs);
  std::vector<double> number(layout.site_count(), -1.0);
  for (std::size_t index = 0; index < sites.size(); ++index) {
    number[sites[index]] = static_cast<double>(index);
  }
  std::vector<Exact> carries;
  append(layout, member(inputs, "carries flow"), carries);
  std::vector<Exact> value;
  for (const auto& name : input.quantities) {
    append(layout, member(inputs, name), value);
  }
  const double none = input.kind == Input::Kind::neighbors
                          ? static_cast<double>(ActiveDepthSystem::no_neighbor)
                          : 0.0;
  std::vector<double> buffer(6 * sites.size(), none);
  for (std::size_t face = 0; face < carries.size(); ++face) {
    const auto [component, coordinate] = layout.face_coordinates(face);
    const auto lower = layout.adjacent_site(component, coordinate, -1);
    const auto upper = layout.adjacent_site(component, coordinate, 1);
    if (carries[face].hi == 0.0 || !lower || !upper || number[*lower] < 0.0 ||
        number[*upper] < 0.0) {
      continue;
    }
    const auto below = static_cast<std::size_t>(number[*lower]);
    const auto above = static_cast<std::size_t>(number[*upper]);
    const bool named = input.kind == Input::Kind::neighbors;
    buffer[(6 * below) + (2 * component) + 1] = named ? number[*upper] : value[face].hi;
    buffer[(6 * above) + (2 * component)] = named ? number[*lower] : value[face].hi;
  }
  return buffer;
}

// A kernel's input. It has to be exact in the precision in which it is handed
// over for the kernel to be asked what the example answers.
std::vector<double> input_buffer(const FlowGridLayout& layout, const JsonValue& inputs,
                                 const Input& input) {
  if (input.kind == Input::Kind::constant) {
    return {input.constant};
  }
  if (input.kind == Input::Kind::neighbors || input.kind == Input::Kind::on_six_faces) {
    return six_faces(layout, inputs, input);
  }
  std::vector<Exact> exact;
  for (const auto& name : input.quantities) {
    append(layout, member(inputs, name), exact);
  }
  std::vector<double> values;
  for (const auto& value : exact) {
    if (value.lo != 0.0 || (input.kind != Input::Kind::wide &&
                            static_cast<double>(static_cast<float>(value.hi)) != value.hi)) {
      throw std::runtime_error("an input to " + input.argument + " is not exact");
    }
    values.push_back(value.hi);
  }
  if (input.kind == Input::Kind::any) {
    const bool any = std::any_of(values.begin(), values.end(), [](double v) { return v != 0.0; });
    return {any ? 1.0 : 0.0};
  }
  if (input.kind == Input::Kind::at_fluid) {
    std::vector<double> chosen;
    for (const auto site : fluid_sites(layout, inputs)) {
      chosen.push_back(values.at(site));
    }
    return chosen;
  }
  return values;
}

microsimulator::SignalGridSpec grid_spec(const JsonValue& example) {
  const auto& shape = member(example, "shape").as_array();
  const auto& spacing = member(example, "spacing").as_array();
  const auto sites = [&](std::size_t axis) {
    return static_cast<std::uint32_t>(std::stoul(shape.at(axis).as_integer_token()));
  };
  const auto h = [&](std::size_t axis) {
    return static_cast<float>(rational(spacing.at(axis)).hi);
  };
  microsimulator::SignalGridSpec spec;
  spec.signal_count = 1;
  spec.shape = {.x = sites(0), .y = sites(1), .z = sites(2)};
  spec.spacing = {h(0), h(1), h(2)};
  spec.diffusion = {0.0F};
  return spec;
}

ProbeOutputs run_probe(BackendKind backend, [[maybe_unused]] std::uint32_t device_index,
                       const KernelProbe& probe) {
  if (microsimulator::test::is_step_probe(probe.kernel)) {
    const auto compute = microsimulator::make_compute_backend(backend, device_index);
    return microsimulator::test::probe_step(*compute, probe);
  }
#if defined(MICROSIMULATOR_HAS_METAL)
  if (backend == BackendKind::metal) {
    microsimulator::metal::FlowSolver solver(device_index);
    return solver.probe(probe);
  }
#endif
#if defined(MICROSIMULATOR_HAS_CUDA)
  if (backend == BackendKind::cuda) {
    return microsimulator::cuda::probe_flow_kernel(device_index, probe);
  }
#endif
  if (backend != BackendKind::cpu) {
    throw std::logic_error("a backend device is enumerated that this test was not built for");
  }
  return microsimulator::detail::probe_cpu_flow_kernel(probe);
}

std::string backend_name(BackendKind backend) {
  return backend == BackendKind::cpu ? "cpu" : backend == BackendKind::metal ? "metal" : "cuda";
}

// The error |computed - (hi + lo)|, with computed - hi split exactly into a
// sum and its rounding error (Knuth's TwoSum).
double error_of(double computed, const Exact& exact) {
  const double sum = computed - exact.hi;
  const double virtual_hi = sum - computed;
  const double rest = (computed - (sum - virtual_hi)) + (-exact.hi - virtual_hi);
  return std::abs(sum + (rest - exact.lo));
}

// What the comparisons of one kernel on one backend came to.
struct Tally {
  std::size_t values{0};
  std::size_t failures{0};
  // The largest error, as a share of its tolerance.
  double worst{0.0};

  void compare(const std::string& what, double computed, double exact, double error,
               double tolerance) {
    ++values;
    if (!(error <= tolerance)) {
      if (++failures <= 5) {
        std::cerr << "  " << what << ": computed " << computed << ", exact " << exact << ", error "
                  << error << ", tolerance " << tolerance << '\n';
      }
    } else if (tolerance > 0.0) {
      worst = std::max(worst, error / tolerance);
    }
  }
};

// Compares every value of the answers with the exact one.
void compare_answers(const KernelOfExamples& entry, const JsonValue& example,
                     const FlowGridLayout& layout, const ProbeOutputs& computed, int precision,
                     Tally& tally) {
  for (const auto& output : entry.outputs) {
    std::vector<Exact> exact;
    std::vector<Exact> scale;
    for (const auto& name : output.answers) {
      const auto& answer = member(member(example, "answers"), name);
      append(layout, member(answer, "exact"), exact);
      append(layout, member(answer, "scale"), scale);
    }
    if (output.at_fluid) {
      std::vector<Exact> kept;
      std::vector<Exact> kept_scale;
      for (const auto site : fluid_sites(layout, member(example, "inputs"))) {
        kept.push_back(exact.at(site));
        kept_scale.push_back(scale.at(site));
      }
      exact = std::move(kept);
      scale = std::move(kept_scale);
    }
    const auto& values = computed.at(output.name);
    if (values.size() != exact.size()) {
      throw std::runtime_error(entry.kernel + " returned a buffer of the wrong size");
    }
    const double scaled = output.roundings * std::ldexp(1.0, -precision);
    const double gamma = scaled / (1.0 - scaled);
    for (std::size_t index = 0; index < exact.size(); ++index) {
      tally.compare(
          member(example, "name").as_string() + ", " + output.name + " " + std::to_string(index),
          values[index], exact[index].hi, error_of(values[index], exact[index]),
          gamma * scale[index].hi);
    }
  }
}

// The index of an unknown among the faces and then the sites, from its place:
// "x 1 0 2" for a face of the x component, "site 1 0 2" for a site.
std::size_t unknown_index(const FlowGridLayout& layout, const std::string& place) {
  std::istringstream words(place);
  std::string kind;
  std::uint32_t x = 0;
  std::uint32_t y = 0;
  std::uint32_t z = 0;
  words >> kind >> x >> y >> z;
  if (kind == "site") {
    return layout.total_face_count() + layout.site_index(x, y, z);
  }
  return layout.face_index(static_cast<std::size_t>(kind.at(0) - 'x'), x, y, z);
}

// Puts the answers of a solve into the equations it solves. A solve stops when
// the length of the residual b - M x is within its tolerance of that of b, and
// then rounds x to binary32, which moves M x by at most a rounding of |M| |x|.
void compare_residual(const KernelOfExamples& entry, const JsonValue& example,
                      const FlowGridLayout& layout, const ProbeOutputs& computed, int precision,
                      Tally& tally) {
  std::vector<double> unknowns;
  for (const auto& output : entry.outputs) {
    const auto& values = computed.at(output.name);
    unknowns.insert(unknowns.end(), values.begin(), values.end());
  }
  double residual = 0.0;
  double right_side = 0.0;
  double size = 0.0;
  for (const auto& equation : member(example, "equations").as_array()) {
    const double right = rational(member(equation, "right")).hi;
    double rest = right;
    double terms = 0.0;
    for (const auto& [place, coefficient] : member(equation, "terms").as_object()) {
      const double term = rational(coefficient).hi * unknowns.at(unknown_index(layout, place));
      rest -= term;
      terms += std::abs(term);
    }
    residual += rest * rest;
    right_side += right * right;
    size += terms * terms;
  }
  const double tolerance =
      solve_tolerance * std::sqrt(right_side) + std::ldexp(1.0, -precision) * std::sqrt(size);
  tally.compare(member(example, "name").as_string() + ", the residual", std::sqrt(residual), 0.0,
                std::sqrt(residual), tolerance);
}

// Runs the examples of one kernel on every backend that has it.
bool run(const std::filesystem::path& directory, const KernelOfExamples& entry) {
  std::ifstream file(directory / (entry.file + ".json"));
  if (!file) {
    throw std::runtime_error("there are no examples of " + entry.file);
  }
  std::stringstream text;
  text << file.rdbuf();
  const auto examples = microsimulator::parse_json(text.str());
  bool passed = true;
  microsimulator::test::for_each_backend_device(
      [&](BackendKind backend, std::uint32_t device_index) {
        const int precision = entry.precision.of(backend);
        if (precision == 0) {
          return;
        }
        Tally tally;
        for (const auto& example : examples.as_array()) {
          KernelProbe probe{.kernel = entry.kernel, .spec = grid_spec(example), .inputs = {}};
          const FlowGridLayout layout(probe.spec);
          for (const auto& input : entry.inputs) {
            probe.inputs.emplace(input.argument,
                                 input_buffer(layout, member(example, "inputs"), input));
          }
          const auto computed = run_probe(backend, device_index, probe);
          if (example.find("equations") != nullptr) {
            compare_residual(entry, example, layout, computed, precision, tally);
          } else {
            compare_answers(entry, example, layout, computed, precision, tally);
          }
        }
        std::cout << entry.kernel << ", " << backend_name(backend) << ' ' << device_index << ": "
                  << examples.as_array().size() << " examples, " << tally.values << " values, "
                  << tally.failures << " outside the tolerance, largest error " << tally.worst
                  << " of it\n";
        passed = passed && tally.failures == 0;
      });
  return passed;
}

}  // namespace

int main(int argc, char** argv) {
  if (argc != 2) {
    std::cerr << "usage: microsimulator_worked_examples_test <tests/examples directory>\n";
    return 2;
  }
  try {
    bool passed = true;
    for (const auto& entry : kernels()) {
      passed = run(argv[1], entry) && passed;
    }
    for (const auto& file : std::filesystem::directory_iterator(argv[1])) {
      const auto read = [&](const auto& entry) { return entry.file == file.path().stem(); };
      if (std::none_of(kernels().begin(), kernels().end(), read)) {
        std::cerr << file.path() << " is read by no kernel's entry\n";
        passed = false;
      }
    }
    return passed ? EXIT_SUCCESS : EXIT_FAILURE;
  } catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return EXIT_FAILURE;
  }
}
