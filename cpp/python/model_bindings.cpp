#include <nanobind/nanobind.h>
#include <nanobind/ndarray.h>
#include <nanobind/stl/array.h>
#include <nanobind/stl/filesystem.h>
#include <nanobind/stl/optional.h>
#include <nanobind/stl/pair.h>
#include <nanobind/stl/string.h>
#include <nanobind/stl/vector.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <vector>

#include "json_convert.hpp"
#include "microsimulator/checkpoint_file.hpp"
#include "microsimulator/model.hpp"
#include "microsimulator/names.hpp"
#include "microsimulator/session.h"
#include "native_call.hpp"

namespace nb = nanobind;
using namespace nb::literals;

namespace {

namespace ms = microsimulator;

using Triple = std::array<float, 3>;

[[nodiscard]] ms::Vec3 vec3(const Triple& value) {
  return {value[0], value[1], value[2]};
}

[[nodiscard]] Triple triple(const ms::Vec3& value) {
  return {value.x, value.y, value.z};
}

// A new NumPy array holding a copy of the values, in the given shape.
template <typename Value, std::size_t Dimensions>
[[nodiscard]] nb::object array_of(std::span<const Value> values,
                                  std::array<std::size_t, Dimensions> shape) {
  auto* data = new Value[std::max<std::size_t>(values.size(), 1)];
  std::memcpy(data, values.data(), values.size_bytes());
  const nb::capsule owner(data, [](void* held) noexcept { delete[] static_cast<Value*>(held); });
  return nb::cast(nb::ndarray<nb::numpy, Value>(data, Dimensions, shape.data(), owner));
}

[[nodiscard]] std::vector<ms::Species> species_list(const std::vector<ms::Species>& values) {
  return values;
}

// Binds the arithmetic a symbol or expression offers. Each operator lifts
// its operands to expressions, so a signal, a species, a property, a cell
// terminal, and a number mix freely.
template <typename Class>
void def_arithmetic(nb::class_<Class>& bound) {
  const auto binary = [&bound](const char* name, const char* reflected, ms::RateOp operation) {
    bound.def(
        name,
        [operation](const Class& self, const ms::Expr& other) {
          return ms::Expr::binary(operation, ms::Expr(self), other);
        },
        nb::is_operator());
    if (reflected != nullptr) {
      bound.def(
          reflected,
          [operation](const Class& self, const ms::Expr& other) {
            return ms::Expr::binary(operation, other, ms::Expr(self));
          },
          nb::is_operator());
    }
  };
  binary("__add__", "__radd__", ms::RateOp::add);
  binary("__sub__", "__rsub__", ms::RateOp::subtract);
  binary("__mul__", "__rmul__", ms::RateOp::multiply);
  binary("__truediv__", "__rtruediv__", ms::RateOp::divide);
  binary("__pow__", "__rpow__", ms::RateOp::power);
  binary("__lt__", nullptr, ms::RateOp::less);
  binary("__le__", nullptr, ms::RateOp::less_equal);
  binary("__gt__", nullptr, ms::RateOp::greater);
  binary("__ge__", nullptr, ms::RateOp::greater_equal);
  binary("__eq__", nullptr, ms::RateOp::equal);
  bound.def(
      "__ne__", [](const Class& self, const ms::Expr& other) { return ms::Expr(self) != other; },
      nb::is_operator());
  bound.def("__neg__", [](const Class& self) { return -ms::Expr(self); });
  bound.def(
      "__and__", [](const Class& self, const ms::Expr& other) { return ms::Expr(self) && other; },
      nb::is_operator());
  bound.def(
      "__or__", [](const Class& self, const ms::Expr& other) { return ms::Expr(self) || other; },
      nb::is_operator());
  bound.def(
      "__rand__", [](const Class& self, const ms::Expr& other) { return other && ms::Expr(self); },
      nb::is_operator());
  bound.def(
      "__ror__", [](const Class& self, const ms::Expr& other) { return other || ms::Expr(self); },
      nb::is_operator());
  bound.def("__invert__", [](const Class& self) { return !ms::Expr(self); });
  bound.def("__bool__", [](const Class&) -> bool {
    throw nb::type_error("an expression has no truth value; combine conditions with & and |");
  });
  bound.def("__hash__", [](nb::handle self) {
    return static_cast<Py_hash_t>(reinterpret_cast<std::uintptr_t>(self.ptr()) >> 4U);
  });
}

// Binds the verbs every device shares.
template <typename Device>
void def_environment_verbs(nb::class_<Device>& bound) {
  bound.def(
      "flowing", [](const Device& self, float speed) { return self.flowing(speed); },
      "mean_speed"_a);
  bound.def(
      "carrying",
      [](const Device& self, const ms::Signal& signal, const ms::Medium& medium) {
        return self.carrying(signal, medium);
      },
      "signal"_a, "medium"_a = ms::Medium{});
  bound.def(
      "removing_cells_where",
      [](const Device& self, const ms::Expr& condition) {
        return self.removing_cells_where(condition);
      },
      "condition"_a);
  bound.def(
      "resolved_at",
      [](const Device& self, const Triple& spacing) { return self.resolved_at(vec3(spacing)); },
      "spacing"_a);
  bound.def(
      "with_fluid",
      [](const Device& self, const ms::Fluid& fluid) { return self.with_fluid(fluid); }, "fluid"_a);
  bound.def(
      "with_surface",
      [](const Device& self, const ms::Surface& surface) { return self.with_surface(surface); },
      "surface"_a);
  bound.def(
      "with_reservoir",
      [](const Device& self, const ms::Reservoir& reservoir) {
        return self.with_reservoir(reservoir);
      },
      "reservoir"_a);
}

template <typename Symbol>
[[nodiscard]] std::vector<std::pair<Symbol, float>> named_levels(nb::handle values) {
  std::vector<std::pair<Symbol, float>> result;
  if (values.is_none()) {
    return result;
  }
  if (!nb::isinstance<nb::dict>(values)) {
    throw nb::type_error("levels are given as a dict from symbol to number");
  }
  for (const auto [key, value] : nb::borrow<nb::dict>(values)) {
    if (!nb::isinstance<Symbol>(key) ||
        !(nb::isinstance<nb::float_>(value) || nb::isinstance<nb::int_>(value))) {
      throw nb::type_error("levels are given as a dict from symbol to number");
    }
    result.emplace_back(nb::cast<Symbol>(key), nb::cast<float>(value));
  }
  return result;
}

[[nodiscard]] ms::InletSchedule inlet_of(nb::handle value) {
  if (nb::isinstance<ms::InletSchedule>(value)) {
    return nb::cast<ms::InletSchedule>(value);
  }
  if (!nb::isinstance<nb::float_>(value) && !nb::isinstance<nb::int_>(value)) {
    throw nb::type_error("an inlet is a concentration or an InletSchedule");
  }
  return {nb::cast<float>(value)};
}

}  // namespace

void bind_model(nb::module_& module) {
  nb::exception<ms::ModelError>(module, "ModelError", PyExc_ValueError);

  nb::class_<ms::Backend>(module, "Backend")
      .def(
          "__init__",
          [](ms::Backend* self, ms::BackendKind kind, std::uint32_t device_index) {
            new (self) ms::Backend{.kind = kind, .device_index = device_index};
          },
          "kind"_a = ms::BackendKind::cpu, "device_index"_a = 0)
      .def_rw("kind", &ms::Backend::kind)
      .def_rw("device_index", &ms::Backend::device_index)
      .def(
          "__eq__", [](const ms::Backend& self, const ms::Backend& other) { return self == other; },
          nb::is_operator())
      .def("__repr__", [](const ms::Backend& self) {
        return "Backend(" + std::string(ms::backend_kind_name(self.kind)) + ", " +
               std::to_string(self.device_index) + ")";
      });
  module.def("cpu", [] { return ms::Backend::cpu(); });
  module.def("metal", &ms::Backend::metal, "device_index"_a = 0);
  module.def("cuda", &ms::Backend::cuda, "device_index"_a = 0);

  auto signal = nb::class_<ms::Signal>(module, "Signal");
  signal
      .def(
          "__init__",
          [](ms::Signal* self, std::string name) { new (self) ms::Signal{std::move(name)}; },
          "name"_a)
      .def_ro("name", &ms::Signal::name)
      .def("__repr__", [](const ms::Signal& self) { return "Signal('" + self.name + "')"; });
  auto species = nb::class_<ms::Species>(module, "Species");
  species
      .def(
          "__init__",
          [](ms::Species* self, std::string name) { new (self) ms::Species{std::move(name)}; },
          "name"_a)
      .def_ro("name", &ms::Species::name)
      .def("__repr__", [](const ms::Species& self) { return "Species('" + self.name + "')"; });
  auto property = nb::class_<ms::Property>(module, "Property");
  property
      .def(
          "__init__",
          [](ms::Property* self, std::string name) { new (self) ms::Property{std::move(name)}; },
          "name"_a)
      .def_ro("name", &ms::Property::name)
      .def("__repr__", [](const ms::Property& self) { return "Property('" + self.name + "')"; });

  auto expression = nb::class_<ms::Expr>(module, "Expr");
  expression.def(nb::init_implicit<double>())
      .def(nb::init_implicit<std::int64_t>())
      .def(nb::init_implicit<ms::Signal>())
      .def(nb::init_implicit<ms::Species>())
      .def(nb::init_implicit<ms::Property>())
      .def("__repr__", [](const ms::Expr& self) { return ms::to_string(self); })
      .def("to_json",
           [](const ms::Expr& self) { return ms::python::from_json(ms::expression_to_json(self)); })
      .def_static(
          "from_json",
          [](nb::handle value) { return ms::expression_from_json(ms::python::to_json(value)); },
          "value"_a);
  def_arithmetic(expression);
  def_arithmetic(signal);
  def_arithmetic(species);
  def_arithmetic(property);

  auto cell = module.def_submodule("cell", "What a cell knows about itself, as expressions.");
  cell.attr("x") = ms::Expr(ms::cell::x);
  cell.attr("y") = ms::Expr(ms::cell::y);
  cell.attr("z") = ms::Expr(ms::cell::z);
  cell.attr("length") = ms::Expr(ms::cell::length);
  cell.attr("radius") = ms::Expr(ms::cell::radius);
  cell.attr("growth_rate") = ms::Expr(ms::cell::growth_rate);
  cell.attr("type") = ms::Expr(ms::cell::type);
  cell.attr("volume") = ms::Expr(ms::cell::volume);
  cell.attr("surface_area") = ms::Expr(ms::cell::surface_area);
  cell.attr("volume_change_rate") = ms::Expr(ms::cell::volume_change_rate);

  module.def("max", [](const ms::Expr& a, const ms::Expr& b) { return max(a, b); });
  module.def("min", [](const ms::Expr& a, const ms::Expr& b) { return min(a, b); });
  module.def("pow", [](const ms::Expr& a, const ms::Expr& b) { return pow(a, b); });
  module.def("exp", [](const ms::Expr& a) { return exp(a); });
  module.def("log", [](const ms::Expr& a) { return log(a); });
  module.def("abs", [](const ms::Expr& a) { return abs(a); });
  module.def(
      "select",
      [](const ms::Expr& condition, const ms::Expr& when_true, const ms::Expr& when_false) {
        return select(condition, when_true, when_false);
      },
      "condition"_a, "when_true"_a, "when_false"_a);
  module.def(
      "monod",
      [](const ms::Signal& nutrient, float rate, float half) {
        return ms::monod(nutrient, {.rate = rate, .half = half});
      },
      "signal"_a, "rate"_a = 1.0F, "half"_a = 1.0F);
  module.def("growth_yield", &ms::growth_yield, "yield_"_a);

  nb::class_<ms::Distribution>(module, "Distribution")
      .def(nb::init_implicit<float>())
      .def("at_least", &ms::Distribution::at_least, "bound"_a)
      .def("at_most", &ms::Distribution::at_most, "bound"_a);
  module.def("uniform", &ms::uniform, "lower"_a, "upper"_a);
  module.def("normal", &ms::normal, "mean"_a, "deviation"_a);
  module.def("noisy", &ms::noisy, "lower"_a, "upper"_a);

  nb::class_<ms::DivisionOrientation>(module, "DivisionOrientation");
  module.def("exact_orientation", &ms::exact_orientation);
  module.def(
      "planar_turn",
      [](ms::Distribution angle, const Triple& axis) { return ms::planar_turn(angle, vec3(axis)); },
      "angle"_a, "axis"_a);
  module.def("isotropic_turn", &ms::isotropic_turn, "angle"_a);

  nb::enum_<ms::Jitter>(module, "Jitter")
      .value("NONE", ms::Jitter::none)
      .value("XY", ms::Jitter::xy)
      .value("XYZ", ms::Jitter::xyz);

  nb::class_<ms::Trigger>(module, "Trigger");
  auto strain = nb::class_<ms::Strain>(module, "Strain");
  module.def(
      "on_contact_with",
      [](const std::vector<ms::Strain>& neighbors, float probability) {
        std::vector<std::string> names;
        for (const auto& neighbor : neighbors) {
          names.push_back(neighbor.name());
        }
        return ms::on_contact_with(std::move(names), probability);
      },
      "neighbors"_a, "probability"_a);
  module.def("when", [](const ms::Expr& condition) { return ms::when(condition); }, "condition"_a);

  // Each verb returns the strain it was called on, so verbs chain.
  const auto verb = nb::rv_policy::reference;
  strain.def(nb::init<std::string>(), "name"_a)
      .def_prop_ro("name", &ms::Strain::name)
      .def("__repr__", [](const ms::Strain& self) { return "Strain('" + self.name() + "')"; })
      .def(
          "grows",
          [](ms::Strain& self, const ms::Expr& rate) -> ms::Strain& { return self.grows(rate); },
          "rate"_a, verb)
      .def(
          "expresses",
          [](ms::Strain& self, const ms::Species& what, const ms::Expr& rate) -> ms::Strain& {
            return self.expresses(what, rate);
          },
          "species"_a, "rate"_a, verb)
      .def(
          "secretes",
          [](ms::Strain& self, const ms::Signal& what, const ms::Expr& rate) -> ms::Strain& {
            return self.secretes(what, rate);
          },
          "signal"_a, "rate"_a, verb)
      .def(
          "consumes",
          [](ms::Strain& self, const ms::Signal& what, const ms::Expr& rate) -> ms::Strain& {
            return self.consumes(what, rate);
          },
          "signal"_a, "rate"_a, verb)
      .def(
          "degrades",
          [](ms::Strain& self, const ms::Signal& what, const ms::Expr& rate) -> ms::Strain& {
            return self.degrades(what, rate);
          },
          "signal"_a, "rate"_a, verb)
      .def(
          "reports",
          [](ms::Strain& self, const ms::Species& what, const ms::Expr& value) -> ms::Strain& {
            return self.reports(what, value);
          },
          "species"_a, "value"_a, verb)
      .def("division_orientation", &ms::Strain::division_orientation, "orientation"_a, verb)
      .def(
          "divides_at",
          [](ms::Strain& self, const ms::Distribution& length, std::optional<ms::Jitter> jitter)
              -> ms::Strain& { return self.divides_at(length, jitter); },
          "length"_a, "jitter"_a = nb::none(), verb)
      .def(
          "divides_after_adding",
          [](ms::Strain& self, const ms::Distribution& length, std::optional<ms::Jitter> jitter)
              -> ms::Strain& { return self.divides_after_adding(length, jitter); },
          "length"_a, "jitter"_a = nb::none(), verb)
      .def(
          "divides_when",
          [](ms::Strain& self, const ms::Expr& condition, std::optional<ms::Jitter> jitter)
              -> ms::Strain& { return self.divides_when(condition, jitter); },
          "condition"_a, "jitter"_a = nb::none(), verb)
      .def(
          "inheriting",
          [](ms::Strain& self, const std::vector<ms::Species>& what,
             const ms::Distribution& factor) -> ms::Strain& {
            for (const auto& entry : species_list(what)) {
              self.inheriting({entry}, factor);
            }
            return self;
          },
          "species"_a, "factor"_a, verb)
      .def(
          "partitioning",
          [](ms::Strain& self, const std::vector<ms::Property>& counts) -> ms::Strain& {
            if (counts.empty()) {
              throw ms::ModelError("a partition needs at least one property");
            }
            auto rules = self.rules();
            rules.partitions.push_back(counts);
            self = ms::Strain::from_rules(std::move(rules));
            return self;
          },
          "counts"_a, verb)
      .def(
          "anchoring", [](ms::Strain& self) -> ms::Strain& { return self.anchoring(); }, verb)
      .def(
          "dies_when",
          [](ms::Strain& self, const ms::Expr& condition) -> ms::Strain& {
            return self.dies_when(condition);
          },
          "condition"_a, verb)
      .def(
          "becomes",
          [](ms::Strain& self, const ms::Strain& other, const ms::Trigger& trigger) -> ms::Strain& {
            return self.becomes(other, trigger);
          },
          "other"_a, "trigger"_a, verb)
      .def(
          "with_radius",
          [](ms::Strain& self, float radius) -> ms::Strain& { return self.with_radius(radius); },
          "radius"_a, verb)
      .def(
          "starting_with",
          [](ms::Strain& self, nb::handle what, const ms::Distribution& value) -> ms::Strain& {
            if (nb::isinstance<ms::Species>(what)) {
              return self.starting_with(nb::cast<ms::Species>(what), value);
            }
            if (!nb::isinstance<ms::Property>(what)) {
              throw nb::type_error("a strain starts with a level of a Species or a Property");
            }
            return self.starting_with(nb::cast<ms::Property>(what), value);
          },
          "symbol"_a, "value"_a, verb);

  nb::class_<ms::InletSchedule>(module, "InletSchedule")
      .def(
          "__init__",
          [](ms::InletSchedule* self, float initial, std::vector<float> times,
             std::vector<float> values, bool ramp) {
            new (self) ms::InletSchedule(initial, std::move(times), std::move(values), ramp);
          },
          "initial"_a = 0.0F, "times"_a = std::vector<float>{}, "values"_a = std::vector<float>{},
          "ramp"_a = false)
      .def("at", &ms::InletSchedule::at, "time"_a);
  module.def("pulse", &ms::pulse, "baseline"_a, "pulse"_a, "start"_a, "end"_a);

  nb::class_<ms::Medium>(module, "Medium")
      .def(
          "__init__",
          [](ms::Medium* self, float diffusion, nb::handle inlet, float outlet, float initial) {
            new (self) ms::Medium{.diffusion = diffusion,
                                  .inlet = inlet_of(inlet),
                                  .outlet = outlet,
                                  .initial = initial};
          },
          "diffusion"_a = 0.0F, "inlet"_a = 0.0F, "outlet"_a = 0.0F, "initial"_a = 0.0F);

  nb::class_<ms::Lattice>(module, "Lattice")
      .def(
          "__init__",
          [](ms::Lattice* self, const Triple& origin, const std::array<std::uint32_t, 3>& shape,
             const Triple& spacing) {
            new (self) ms::Lattice{.origin = vec3(origin),
                                   .shape = {.x = shape[0], .y = shape[1], .z = shape[2]},
                                   .spacing = vec3(spacing)};
          },
          "origin"_a, "shape"_a, "spacing"_a = Triple{1.0F, 1.0F, 1.0F});

  nb::class_<ms::Surface>(module, "Surface")
      .def(
          "__init__",
          [](ms::Surface* self, float friction, const ms::Adhesion& adhesion) {
            new (self) ms::Surface{.friction = friction, .adhesion = adhesion};
          },
          "friction"_a = ms::Surface{}.friction, "adhesion"_a = ms::Adhesion{})
      .def_ro("friction", &ms::Surface::friction)
      .def_ro("adhesion", &ms::Surface::adhesion);

  nb::class_<ms::Fluid>(module, "Fluid")
      .def(
          "__init__",
          [](ms::Fluid* self, float viscosity, float density) {
            new (self) ms::Fluid{.viscosity = viscosity, .density = density};
          },
          "viscosity"_a = ms::Fluid{}.viscosity, "density"_a = ms::Fluid{}.density)
      .def_ro("viscosity", &ms::Fluid::viscosity)
      .def_ro("density", &ms::Fluid::density);

  nb::class_<ms::Reservoir>(module, "Reservoir")
      .def(
          "__init__",
          [](ms::Reservoir* self, std::string name, float volume, nb::handle initial,
             float feed_flow, nb::handle feed) {
            new (self) ms::Reservoir{.name = std::move(name),
                                     .volume = volume,
                                     .initial = named_levels<ms::Signal>(initial),
                                     .feed_flow = feed_flow,
                                     .feed = named_levels<ms::Signal>(feed)};
          },
          "name"_a, "volume"_a, "initial"_a = nb::none(), "feed_flow"_a = 0.0F,
          "feed"_a = nb::none())
      .def_ro("name", &ms::Reservoir::name)
      .def_ro("volume", &ms::Reservoir::volume)
      .def_ro("feed_flow", &ms::Reservoir::feed_flow);

  auto environment = nb::class_<ms::Environment>(module, "Environment");
  const auto env_verb = nb::rv_policy::reference;
  environment.def(nb::init<>())
      .def(nb::init_implicit<ms::TrapChannel>())
      .def(nb::init_implicit<ms::BiopixelTrap>())
      .def(nb::init_implicit<ms::Layout>())
      .def(nb::init_implicit<ms::Dish>())
      .def(nb::init_implicit<ms::Chamber>())
      .def(nb::init_implicit<ms::Substrate>())
      .def(
          "flowing",
          [](ms::Environment& self, float speed) -> ms::Environment& {
            return self.flowing(speed);
          },
          "mean_speed"_a, env_verb)
      .def(
          "carrying",
          [](ms::Environment& self, const ms::Signal& what,
             const ms::Medium& medium) -> ms::Environment& { return self.carrying(what, medium); },
          "signal"_a, "medium"_a = ms::Medium{}, env_verb)
      .def(
          "removing_cells_where",
          [](ms::Environment& self, const ms::Expr& condition) -> ms::Environment& {
            return self.removing_cells_where(condition);
          },
          "condition"_a, env_verb)
      .def(
          "washing_out_beyond",
          [](ms::Environment& self, float distance) -> ms::Environment& {
            return self.washing_out_beyond(distance);
          },
          "distance"_a, env_verb)
      .def(
          "resolved_at",
          [](ms::Environment& self, const Triple& spacing) -> ms::Environment& {
            return self.resolved_at(vec3(spacing));
          },
          "spacing"_a, env_verb)
      .def(
          "integrating",
          [](ms::Environment& self, ms::SignalIntegrationKind kind) -> ms::Environment& {
            return self.integrating(kind);
          },
          "kind"_a, env_verb)
      .def(
          "advecting",
          [](ms::Environment& self, ms::SignalAdvectionKind scheme) -> ms::Environment& {
            return self.advecting(scheme);
          },
          "scheme"_a, env_verb)
      .def(
          "solving",
          [](ms::Environment& self, const ms::SignalSolveParameters& parameters)
              -> ms::Environment& { return self.solving(parameters); },
          "parameters"_a, env_verb)
      .def(
          "with_fluid",
          [](ms::Environment& self, const ms::Fluid& fluid) -> ms::Environment& {
            return self.with_fluid(fluid);
          },
          "fluid"_a, env_verb)
      .def(
          "with_surface",
          [](ms::Environment& self, const ms::Surface& surface) -> ms::Environment& {
            return self.with_surface(surface);
          },
          "surface"_a, env_verb)
      .def(
          "with_reservoir",
          [](ms::Environment& self, const ms::Reservoir& reservoir) -> ms::Environment& {
            return self.with_reservoir(reservoir);
          },
          "reservoir"_a, env_verb);

  auto substrate = nb::class_<ms::Substrate>(module, "Substrate");
  substrate.def(nb::init<>());
  def_environment_verbs(substrate);

  auto trap = nb::class_<ms::TrapChannel>(module, "TrapChannel");
  trap.def(
          "__init__",
          [](ms::TrapChannel* self, const Triple& size, float channel_width, float channel_length,
             float wall_thickness) {
            new (self) ms::TrapChannel{.trap = vec3(size),
                                       .channel_width = channel_width,
                                       .channel_length = channel_length,
                                       .wall_thickness = wall_thickness};
          },
          "trap"_a = Triple{40.0F, 20.0F, 1.5F}, "channel_width"_a = 20.0F,
          "channel_length"_a = 0.0F, "wall_thickness"_a = 2.0F)
      .def(
          "washing_out_beyond",
          [](const ms::TrapChannel& self, float distance) {
            return self.washing_out_beyond(distance);
          },
          "distance"_a);
  def_environment_verbs(trap);

  auto biopixel = nb::class_<ms::BiopixelTrap>(module, "BiopixelTrap");
  biopixel
      .def(
          "__init__",
          [](ms::BiopixelTrap* self, float trap_depth, float trap_width, float trap_height,
             float channel_width, float channel_height, float channel_length,
             float wall_thickness) {
            new (self) ms::BiopixelTrap{.trap_depth = trap_depth,
                                        .trap_width = trap_width,
                                        .trap_height = trap_height,
                                        .channel_width = channel_width,
                                        .channel_height = channel_height,
                                        .channel_length = channel_length,
                                        .wall_thickness = wall_thickness};
          },
          "trap_depth"_a = 85.0F, "trap_width"_a = 100.0F, "trap_height"_a = 1.65F,
          "channel_width"_a = 100.0F, "channel_height"_a = 10.0F, "channel_length"_a = 300.0F,
          "wall_thickness"_a = 10.0F)
      .def(
          "washing_out_beyond",
          [](const ms::BiopixelTrap& self, float distance) {
            return self.washing_out_beyond(distance);
          },
          "distance"_a);
  def_environment_verbs(biopixel);

  nb::class_<ms::PortSchedule>(module, "PortSchedule")
      .def(
          "__init__",
          [](ms::PortSchedule* self, std::vector<float> times, std::vector<float> values,
             bool ramp) {
            ms::PortSchedule schedule{
                .times = std::move(times), .values = std::move(values), .ramp = ramp};
            schedule.validate();
            new (self) ms::PortSchedule(std::move(schedule));
          },
          "times"_a = std::vector<float>{}, "values"_a = std::vector<float>{}, "ramp"_a = false)
      .def_ro("times", &ms::PortSchedule::times)
      .def_ro("values", &ms::PortSchedule::values)
      .def_ro("ramp", &ms::PortSchedule::ramp);

  nb::class_<ms::LayoutPort>(module, "LayoutPort")
      .def(
          "__init__",
          [](ms::LayoutPort* self, ms::GridFace side, float low, float high,
             std::optional<float> speed, float pressure, const ms::PortSchedule& schedule,
             std::optional<std::string> reservoir, nb::handle media) {
            new (self) ms::LayoutPort{.side = side,
                                      .low = low,
                                      .high = high,
                                      .speed = speed,
                                      .pressure = pressure,
                                      .schedule = schedule,
                                      .reservoir = std::move(reservoir),
                                      .media = named_levels<ms::Signal>(media)};
          },
          "side"_a, "low"_a, "high"_a, "speed"_a = std::optional<float>{}, "pressure"_a = 0.0F,
          "schedule"_a = ms::PortSchedule{}, "reservoir"_a = std::optional<std::string>{},
          "media"_a = nb::none());

  auto layout = nb::class_<ms::Layout>(module, "Layout");
  layout.def(
      "__init__",
      [](ms::Layout* self, const std::vector<std::pair<Triple, Triple>>& boxes,
         const std::array<float, 2>& size, ms::GridFace inlet, float wall_thickness,
         std::vector<ms::LayoutPort> ports, bool resolved_flow, float flow_tolerance) {
        std::vector<ms::FluidBox> fluid;
        for (const auto& [low, high] : boxes) {
          fluid.push_back({.low = vec3(low), .high = vec3(high)});
        }
        new (self) ms::Layout{.boxes = std::move(fluid),
                              .size = size,
                              .inlet = inlet,
                              .wall_thickness = wall_thickness,
                              .ports = std::move(ports),
                              .resolved_flow = resolved_flow,
                              .flow_tolerance = flow_tolerance};
      },
      "boxes"_a, "size"_a, "inlet"_a = ms::GridFace::y_lower, "wall_thickness"_a = 10.0F,
      "ports"_a = std::vector<ms::LayoutPort>{}, "resolved_flow"_a = false,
      "flow_tolerance"_a = 1.0e-6F);
  def_environment_verbs(layout);

  auto dish = nb::class_<ms::Dish>(module, "Dish");
  dish.def(
      "__init__",
      [](ms::Dish* self, float radius, float height, const Triple& center) {
        new (self) ms::Dish{.radius = radius, .height = height, .center = vec3(center)};
      },
      "radius"_a = 30.0F, "height"_a = 2.0F, "center"_a = Triple{0.0F, 0.0F, 0.0F});
  def_environment_verbs(dish);

  auto chamber = nb::class_<ms::Chamber>(module, "Chamber");
  chamber.def(
      "__init__",
      [](ms::Chamber* self, std::vector<ms::PlaneConstraintInit> planes,
         std::vector<ms::SphereConstraintInit> spheres, std::vector<ms::BoxConstraintInit> boxes,
         std::vector<ms::CylinderConstraintInit> cylinders, std::optional<ms::Lattice> lattice,
         bool walls_block_signals, bool y_flow_faces) {
        new (self) ms::Chamber{.planes = std::move(planes),
                               .spheres = std::move(spheres),
                               .boxes = std::move(boxes),
                               .cylinders = std::move(cylinders),
                               .lattice = std::move(lattice),
                               .walls_block_signals = walls_block_signals,
                               .y_flow_faces = y_flow_faces};
      },
      "planes"_a = std::vector<ms::PlaneConstraintInit>{},
      "spheres"_a = std::vector<ms::SphereConstraintInit>{},
      "boxes"_a = std::vector<ms::BoxConstraintInit>{},
      "cylinders"_a = std::vector<ms::CylinderConstraintInit>{},
      "lattice"_a = std::optional<ms::Lattice>{}, "walls_block_signals"_a = false,
      "y_flow_faces"_a = false);
  def_environment_verbs(chamber);

  nb::class_<ms::Founder>(module, "Founder")
      .def(
          "__init__",
          [](ms::Founder* self, const Triple& position, const Triple& direction, float length,
             float radius, bool fixed, nb::handle species_levels, nb::handle properties) {
            new (self) ms::Founder{.position = vec3(position),
                                   .direction = vec3(direction),
                                   .length = length,
                                   .radius = radius,
                                   .fixed = fixed,
                                   .species = named_levels<ms::Species>(species_levels),
                                   .properties = named_levels<ms::Property>(properties)};
          },
          "position"_a = Triple{0.0F, 0.0F, 0.0F}, "direction"_a = Triple{1.0F, 0.0F, 0.0F},
          "length"_a = 3.5F, "radius"_a = 0.0F, "fixed"_a = false, "species"_a = nb::none(),
          "properties"_a = nb::none());

  module.def("linear_load", &ms::linear_load, "stall_load"_a, "free_load"_a = 0.0F);
  module.def("exponential_load", &ms::exponential_load, "sensitivity"_a);

  nb::class_<ms::Mechanics>(module, "Mechanics")
      .def(
          "__init__",
          [](ms::Mechanics* self, float contact_stiffness, float wall_stiffness,
             float axial_stiffness, float overlap_tolerance, float candidate_margin,
             float max_overlap_recovery, float max_growth_fraction, std::uint32_t max_iterations,
             std::uint32_t max_refinements, std::uint32_t max_step_halvings,
             const ms::GrowthLoadResponse& load, float contact_parallel_sine_threshold,
             float contact_degeneracy_epsilon, float constraint_degeneracy_epsilon,
             float pair_resistance, float roof_modulus, float roof_poisson_ratio,
             float roof_footprint, float roof_friction) {
            new (self) ms::Mechanics{
                .contact_stiffness = contact_stiffness,
                .wall_stiffness = wall_stiffness,
                .axial_stiffness = axial_stiffness,
                .overlap_tolerance = overlap_tolerance,
                .candidate_margin = candidate_margin,
                .max_overlap_recovery = max_overlap_recovery,
                .max_growth_fraction = max_growth_fraction,
                .max_iterations = max_iterations,
                .max_refinements = max_refinements,
                .max_step_halvings = max_step_halvings,
                .load = load,
                .contact_parallel_sine_threshold = contact_parallel_sine_threshold,
                .contact_degeneracy_epsilon = contact_degeneracy_epsilon,
                .constraint_degeneracy_epsilon = constraint_degeneracy_epsilon,
                .pair_resistance = pair_resistance,
                .roof_modulus = roof_modulus,
                .roof_poisson_ratio = roof_poisson_ratio,
                .roof_footprint = roof_footprint,
                .roof_friction = roof_friction,
            };
          },
          nb::kw_only(), "contact_stiffness"_a = 1.0e4F, "wall_stiffness"_a = 2.0e4F,
          "axial_stiffness"_a = 1.0e6F, "overlap_tolerance"_a = 1.0e-3F,
          "candidate_margin"_a = 0.1F, "max_overlap_recovery"_a = 0.05F,
          "max_growth_fraction"_a = 0.25F, "max_iterations"_a = 20000, "max_refinements"_a = 10,
          "max_step_halvings"_a = 12, "load"_a = ms::GrowthLoadResponse{},
          "contact_parallel_sine_threshold"_a = 0.1F, "contact_degeneracy_epsilon"_a = 1.0e-6F,
          "constraint_degeneracy_epsilon"_a = 1.0e-6F, "pair_resistance"_a = 0.0F,
          "roof_modulus"_a = 0.0F, "roof_poisson_ratio"_a = 0.5F, "roof_footprint"_a = 0.25F,
          "roof_friction"_a = 0.0F);

  nb::class_<ms::FlowFeedback>(module, "FlowFeedback")
      .def(
          "__init__",
          [](ms::FlowFeedback* self, float averaging_radius, float hindrance,
             float max_volume_fraction, float coupling_tolerance, float tolerance,
             std::uint32_t max_iterations) {
            new (self) ms::FlowFeedback{.averaging_radius = averaging_radius,
                                        .hindrance = hindrance,
                                        .max_volume_fraction = max_volume_fraction,
                                        .coupling_tolerance = coupling_tolerance,
                                        .tolerance = tolerance,
                                        .max_iterations = max_iterations};
          },
          nb::kw_only(), "averaging_radius"_a = 4.0F, "hindrance"_a = 10.0F,
          "max_volume_fraction"_a = 0.9F, "coupling_tolerance"_a = 0.0F, "tolerance"_a = 1.0e-6F,
          "max_iterations"_a = 50'000);

  nb::enum_<ms::StopReason>(module, "StopReason")
      .value("STEP_LIMIT", ms::StopReason::step_limit)
      .value("CELL_COUNT", ms::StopReason::cell_count)
      .value("INTERRUPTED", ms::StopReason::interrupted);

  nb::class_<ms::RunReport>(module, "RunReport")
      .def_ro("completed_steps", &ms::RunReport::completed_steps)
      .def_ro("stop_reason", &ms::RunReport::stop_reason)
      .def_ro("time", &ms::RunReport::time)
      .def_ro("cell_count", &ms::RunReport::cell_count)
      .def_ro("output", &ms::RunReport::output)
      .def_ro("periodic_checkpoints", &ms::RunReport::periodic_checkpoints);

  nb::class_<ms::InheritedSpring>(module, "InheritedSpring")
      .def_ro("daughter_id", &ms::InheritedSpring::daughter_id)
      .def_ro("pole", &ms::InheritedSpring::pole)
      .def_ro("surface", &ms::InheritedSpring::surface)
      .def_ro("face", &ms::InheritedSpring::face)
      .def_ro("count", &ms::InheritedSpring::count)
      .def_prop_ro("anchor", [](const ms::InheritedSpring& e) { return triple(e.anchor); })
      .def_prop_ro("displacement",
                   [](const ms::InheritedSpring& e) { return triple(e.displacement); })
      .def_ro("energy_change", &ms::InheritedSpring::energy_change);
  nb::class_<ms::DivisionEvent>(module, "DivisionEvent")
      .def_ro("split_time", &ms::DivisionEvent::split_time)
      .def_prop_ro("parent_position",
                   [](const ms::DivisionEvent& e) { return triple(e.parent_position); })
      .def_ro("parent_length", &ms::DivisionEvent::parent_length)
      .def_ro("radius", &ms::DivisionEvent::radius)
      .def_prop_ro("placed_positions",
                   [](const ms::DivisionEvent& e) {
                     return std::array{triple(e.placed_positions[0]),
                                       triple(e.placed_positions[1])};
                   })
      .def_ro("placed_lengths", &ms::DivisionEvent::placed_lengths)
      .def_prop_ro("final_positions",
                   [](const ms::DivisionEvent& e) {
                     return std::array{triple(e.final_positions[0]), triple(e.final_positions[1])};
                   })
      .def_ro("final_lengths", &ms::DivisionEvent::final_lengths)
      .def_ro("inherited_springs", &ms::DivisionEvent::inherited_springs)
      .def_ro("parent_id", &ms::DivisionEvent::parent_id)
      .def_prop_ro("parent_direction",
                   [](const ms::DivisionEvent& e) { return triple(e.parent_direction); })
      .def_ro("daughter_ids", &ms::DivisionEvent::daughter_ids)
      .def_prop_ro("placed_directions",
                   [](const ms::DivisionEvent& e) {
                     return std::array{triple(e.placed_directions[0]),
                                       triple(e.placed_directions[1])};
                   })
      .def_prop_ro("final_directions", [](const ms::DivisionEvent& e) {
        return std::array{triple(e.final_directions[0]), triple(e.final_directions[1])};
      });
  nb::class_<ms::StepReport>(module, "StepReport")
      .def_ro("roof_displacements", &ms::StepReport::roof_displacements)
      .def_ro("roof_forces", &ms::StepReport::roof_forces)
      .def_ro("division_events", &ms::StepReport::division_events)
      .def_ro("divisions", &ms::StepReport::divisions)
      .def_ro("removals", &ms::StepReport::removals)
      .def_ro("transitions", &ms::StepReport::transitions)
      .def_ro("flow_resolved", &ms::StepReport::flow_resolved)
      .def_ro("flow_coupling_residual", &ms::StepReport::flow_coupling_residual)
      .def_ro("fluid_force", &ms::StepReport::fluid_force)
      .def_ro("ports", &ms::StepReport::ports)
      .def_ro("reservoirs", &ms::StepReport::reservoirs)
      .def_ro("contacts", &ms::StepReport::contacts)
      .def_ro("signals", &ms::StepReport::signals);

  auto builder = nb::class_<ms::ModelBuilder>(module, "ModelBuilder");
  const auto build_verb = nb::rv_policy::reference;
  builder.def(nb::init<std::string>(), "name"_a)
      .def("division_orientation", &ms::ModelBuilder::division_orientation, "orientation"_a,
           build_verb)
      .def(
          "on",
          [](ms::ModelBuilder& self, const ms::Backend& backend) -> ms::ModelBuilder& {
            return self.on(backend);
          },
          "backend"_a, build_verb)
      .def(
          "seed",
          [](ms::ModelBuilder& self, std::uint64_t seed) -> ms::ModelBuilder& {
            return self.seed(seed);
          },
          "seed"_a, build_verb)
      .def(
          "inside",
          [](ms::ModelBuilder& self, const ms::Environment& where) -> ms::ModelBuilder& {
            return self.inside(where);
          },
          "environment"_a, build_verb)
      .def(
          "inoculate",
          [](ms::ModelBuilder& self, const ms::Strain& what, std::vector<ms::Founder> founders)
              -> ms::ModelBuilder& { return self.inoculate(what, std::move(founders)); },
          "strain"_a, "founders"_a = std::vector<ms::Founder>{}, build_verb)
      .def(
          "mechanics",
          [](ms::ModelBuilder& self, const ms::Mechanics& mechanics) -> ms::ModelBuilder& {
            return self.mechanics(mechanics);
          },
          "mechanics"_a, build_verb)
      .def(
          "without_mechanics",
          [](ms::ModelBuilder& self) -> ms::ModelBuilder& { return self.without_mechanics(); },
          build_verb)
      .def(
          "resolving_flow_every",
          [](ms::ModelBuilder& self, std::uint64_t steps, const ms::FlowFeedback& feedback)
              -> ms::ModelBuilder& { return self.resolving_flow_every(steps, feedback); },
          "steps"_a, "feedback"_a = ms::FlowFeedback{}, build_verb)
      .def(
          "refreshing_degradation_every",
          [](ms::ModelBuilder& self, std::uint64_t steps, float radius) -> ms::ModelBuilder& {
            return self.refreshing_degradation_every(steps, radius);
          },
          "steps"_a, "averaging_radius"_a = 4.0F, build_verb)
      .def(
          "reserving",
          [](ms::ModelBuilder& self, std::size_t cells) -> ms::ModelBuilder& {
            return self.reserving(cells);
          },
          "cells"_a, build_verb)
      .def(
          "stepping_by",
          [](ms::ModelBuilder& self, float dt) -> ms::ModelBuilder& {
            return self.stepping_by(dt);
          },
          "dt"_a, build_verb)
      .def(
          "resource_name",
          [](ms::ModelBuilder& self, std::string name) -> ms::ModelBuilder& {
            return self.resource_name(std::move(name));
          },
          "name"_a, build_verb)
      .def(
          "describing",
          [](ms::ModelBuilder& self, std::string description) -> ms::ModelBuilder& {
            return self.describing(std::move(description));
          },
          "description"_a, build_verb)
      .def(
          "time_unit",
          [](ms::ModelBuilder& self, const std::string& unit) -> ms::ModelBuilder& {
            if (unit == "s") {
              return self.time_unit(ms::TimeUnit::second);
            }
            if (unit == "min") {
              return self.time_unit(ms::TimeUnit::minute);
            }
            if (unit == "h") {
              return self.time_unit(ms::TimeUnit::hour);
            }
            throw ms::ModelError("a time unit is 's', 'min', or 'h'");
          },
          "unit"_a, build_verb)
      .def(
          "about",
          [](ms::ModelBuilder& self, nb::handle about) -> ms::ModelBuilder& {
            return self.about(ms::python::to_json(about));
          },
          "about"_a, build_verb)
      .def(
          "reference",
          [](ms::ModelBuilder& self, const std::string& subject, std::string name,
             std::string qualifier, std::string resource) -> ms::ModelBuilder& {
            constexpr std::array<std::string_view, 5> subjects{"Model", "Strain", "Signal",
                                                               "Species", "Property"};
            const auto found = std::ranges::find(subjects, std::string_view(subject));
            if (found == subjects.end()) {
              throw ms::ModelError(
                  "a reference is about a Model, Strain, Signal, Species, or Property");
            }
            return self.reference(static_cast<ms::ReferenceSubject>(found - subjects.begin()),
                                  std::move(name), std::move(qualifier), std::move(resource));
          },
          "subject"_a, "name"_a, "qualifier"_a, "resource"_a, build_verb)
      .def("build", [](const ms::ModelBuilder& self) {
        const nb::gil_scoped_release release;
        return self.build();
      });

  using ms::python::BusyObjects;
  using ms::python::ReleasedCall;
  const auto column = [](const ms::Model& model, std::span<const float> values) {
    BusyObjects::require_idle(&model);
    return array_of<float, 1>(values, {values.size()});
  };
  nb::class_<ms::Model>(module, "Model")
      .def_static("builder", &ms::Model::builder, "name"_a)
      .def_static(
          "load",
          [](const std::filesystem::path& path, const ms::Backend& backend) {
            const nb::gil_scoped_release release;
            return ms::Model::load(path, backend);
          },
          "path"_a, "backend"_a = ms::Backend{})
      .def_static(
          "from_definition",
          [](nb::handle document, const std::optional<ms::Backend>& backend) {
            const auto run = ms::resolve_document(ms::python::to_json(document));
            const nb::gil_scoped_release release;
            return backend.has_value() ? ms::Model(run, *backend) : ms::Model(run);
          },
          "document"_a, "backend"_a = nb::none())
      .def(
          "step",
          [](ms::Model& model, float dt) {
            const ReleasedCall call(&model);
            model.step(dt);
          },
          "dt"_a)
      .def(
          "run",
          [](ms::Model& model, std::uint64_t steps, float dt,
             const std::optional<std::filesystem::path>& output, std::uint64_t checkpoint_every,
             std::optional<std::uint64_t> until_cells, bool overwrite, std::uint64_t report_every,
             nb::handle provenance) {
            ms::RunOptions options{.steps = steps,
                                   .dt = dt,
                                   .output = output.value_or(std::filesystem::path{}),
                                   .checkpoint_every = checkpoint_every,
                                   .until_cells = until_cells,
                                   .overwrite = overwrite,
                                   .report_every = report_every};
            if (!provenance.is_none()) {
              options.provenance = ms::python::to_json(provenance);
            }
            const ReleasedCall call(&model);
            return model.run(options);
          },
          "steps"_a, "dt"_a, "output"_a = std::optional<std::filesystem::path>{},
          "checkpoint_every"_a = 0, "until_cells"_a = std::optional<std::uint64_t>{},
          "overwrite"_a = false, "report_every"_a = 0, "provenance"_a = nb::none())
      .def(
          "run_document",
          [](ms::Model& model, nb::handle document,
             const std::optional<std::filesystem::path>& directory,
             std::optional<std::uint64_t> steps, std::optional<float> dt,
             const std::optional<std::filesystem::path>& output,
             std::optional<std::uint64_t> checkpoint_every,
             std::optional<std::uint64_t> until_cells, bool overwrite, std::uint64_t report_every,
             nb::handle provenance) {
            ms::RunOverrides overrides{.steps = steps,
                                       .dt = dt,
                                       .output = output.value_or(std::filesystem::path{}),
                                       .checkpoint_every = checkpoint_every,
                                       .until_cells = until_cells,
                                       .overwrite = overwrite,
                                       .report_every = report_every};
            if (!provenance.is_none()) {
              overrides.provenance = ms::python::to_json(provenance);
            }
            BusyObjects::require_idle(&model);
            // With no document, nothing is stated but the model and its time step.
            const auto run = document.is_none()
                                 ? ms::run_of(model.definition(), model.run_definition().backend)
                                 : ms::resolve_document(ms::python::to_json(document));
            const auto options =
                ms::run_options(run, directory.value_or(std::filesystem::path{}), overrides);
            const ReleasedCall call(&model);
            return model.run(options);
          },
          "document"_a = nb::none(), "directory"_a = std::optional<std::filesystem::path>{},
          nb::kw_only(), "steps"_a = std::optional<std::uint64_t>{},
          "dt"_a = std::optional<float>{}, "output"_a = std::optional<std::filesystem::path>{},
          "checkpoint_every"_a = std::optional<std::uint64_t>{},
          "until_cells"_a = std::optional<std::uint64_t>{}, "overwrite"_a = false,
          "report_every"_a = 0, "provenance"_a = nb::none())
      .def(
          "save",
          [](ms::Model& model, const std::filesystem::path& path, nb::handle provenance) {
            const auto recorded =
                provenance.is_none() ? ms::JsonValue::object({}) : ms::python::to_json(provenance);
            const ReleasedCall call(&model);
            model.save(path, recorded);
          },
          "path"_a, "provenance"_a = nb::none())
      .def_prop_ro("name",
                   [](const ms::Model& model) {
                     BusyObjects::require_idle(&model);
                     return model.name();
                   })
      .def_prop_ro("time",
                   [](const ms::Model& model) {
                     BusyObjects::require_idle(&model);
                     return model.time();
                   })
      .def_prop_ro("completed_steps",
                   [](const ms::Model& model) {
                     BusyObjects::require_idle(&model);
                     return model.completed_steps();
                   })
      .def_prop_ro("cell_count",
                   [](const ms::Model& model) {
                     BusyObjects::require_idle(&model);
                     return model.cell_count();
                   })
      .def(
          "count",
          [](const ms::Model& model, const ms::Strain& which) {
            BusyObjects::require_idle(&model);
            return model.cell_count(which);
          },
          "strain"_a)
      .def_prop_ro("last_step",
                   [](const ms::Model& model) {
                     BusyObjects::require_idle(&model);
                     return model.last_step();
                   })
      .def_prop_ro("backend",
                   [](const ms::Model& model) {
                     BusyObjects::require_idle(&model);
                     return model.simulation().backend_info();
                   })
      .def_prop_ro("strain_names",
                   [](const ms::Model& model) {
                     std::vector<std::string> names;
                     for (const auto& entry : model.definition().strains) {
                       names.push_back(entry.name());
                     }
                     return names;
                   })
      .def_prop_ro("species_names", [](const ms::Model& model) { return model.symbols().species; })
      .def_prop_ro("signal_names", [](const ms::Model& model) { return model.symbols().signals; })
      .def_prop_ro("property_names",
                   [](const ms::Model& model) { return model.symbols().properties; })
      .def_prop_ro("channel_metadata",
                   [](const ms::Model& model) {
                     BusyObjects::require_idle(&model);
                     return model.checkpoint_document().channel_metadata;
                   })
      .def_prop_ro("definition",
                   [](const ms::Model& model) {
                     return ms::python::from_json(ms::model_definition_to_json(model.definition()));
                   })
      .def_prop_ro(
          "run_definition",
          [](const ms::Model& model) {
            return ms::python::from_json(ms::run_definition_to_json(model.run_definition()));
          })
      .def_prop_ro(
          "simulation",
          [](ms::Model& model) -> ms::Simulation& {
            BusyObjects::require_idle(&model);
            return model.simulation();
          },
          nb::rv_policy::reference_internal)
      .def("ids",
           [](const ms::Model& model) {
             BusyObjects::require_idle(&model);
             const auto ids = model.simulation().world().geometry_state().ids;
             return array_of<ms::CellId, 1>(ids, {ids.size()});
           })
      .def("positions",
           [](const ms::Model& model) {
             BusyObjects::require_idle(&model);
             const auto geometry = model.simulation().world().geometry_state();
             std::vector<float> packed(geometry.size() * 3);
             for (std::size_t cell = 0; cell < geometry.size(); ++cell) {
               packed[cell * 3] = geometry.position_x[cell];
               packed[(cell * 3) + 1] = geometry.position_y[cell];
               packed[(cell * 3) + 2] = geometry.position_z[cell];
             }
             return array_of<float, 2>(packed, {geometry.size(), 3});
           })
      .def("directions",
           [](const ms::Model& model) {
             BusyObjects::require_idle(&model);
             const auto geometry = model.simulation().world().geometry_state();
             std::vector<float> packed(geometry.size() * 3);
             for (std::size_t cell = 0; cell < geometry.size(); ++cell) {
               packed[cell * 3] = geometry.direction_x[cell];
               packed[(cell * 3) + 1] = geometry.direction_y[cell];
               packed[(cell * 3) + 2] = geometry.direction_z[cell];
             }
             return array_of<float, 2>(packed, {geometry.size(), 3});
           })
      .def("lengths",
           [column](const ms::Model& model) {
             return column(model, model.simulation().world().geometry_state().lengths);
           })
      .def("radii",
           [column](const ms::Model& model) {
             return column(model, model.simulation().world().geometry_state().radii);
           })
      .def("growth_rates",
           [column](const ms::Model& model) {
             return column(model, model.simulation().world().cell_attributes().growth_rates);
           })
      .def("strains",
           [](const ms::Model& model) {
             BusyObjects::require_idle(&model);
             const auto types = model.simulation().world().cell_attributes().cell_types;
             return array_of<std::int32_t, 1>(types, {types.size()});
           })
      .def(
          "levels",
          [](const ms::Model& model, nb::handle what) {
            BusyObjects::require_idle(&model);
            const auto& world = model.simulation().world();
            const auto pick = [&](std::span<const float> table, std::size_t width,
                                  std::size_t index) {
              std::vector<float> values(world.size());
              for (std::size_t cell = 0; cell < values.size(); ++cell) {
                values[cell] = table[(cell * width) + index];
              }
              return array_of<float, 1>(values, {values.size()});
            };
            const auto find = [](const std::vector<std::string>& names, const std::string& name,
                                 const char* kind) {
              for (std::size_t index = 0; index < names.size(); ++index) {
                if (names[index] == name) {
                  return index;
                }
              }
              throw ms::ModelError(std::string("the model holds no ") + kind + " '" + name + "'");
            };
            if (nb::isinstance<ms::Species>(what)) {
              const auto& names = model.symbols().species;
              return pick(world.species_state().levels, names.size(),
                          find(names, nb::cast<ms::Species>(what).name, "species"));
            }
            if (!nb::isinstance<ms::Property>(what)) {
              throw nb::type_error("levels are those of a Species or a Property");
            }
            const auto& names = model.symbols().properties;
            return pick(world.property_state().values, names.size(),
                        find(names, nb::cast<ms::Property>(what).name, "property"));
          },
          "symbol"_a)
      .def(
          "field",
          [](const ms::Model& model, const ms::Signal& which) {
            BusyObjects::require_idle(&model);
            const auto view = model[which];
            const auto shape = view.shape();
            return array_of<float, 3>(view.data(), {shape.x, shape.y, shape.z});
          },
          "signal"_a);

  module.attr("MODEL_CONTROLLER_KIND") = std::string(ms::model_controller_kind);
  module.attr("API_VERSION") = std::string(ms::document_api_version);
  // The library version, which is also the version documents record as their producer.
  module.attr("__version__") = std::string(ms_version());

  nb::class_<ms::DocumentIssue>(module, "DocumentIssue")
      .def_ro("path", &ms::DocumentIssue::path)
      .def_ro("message", &ms::DocumentIssue::message)
      .def("__repr__", [](const ms::DocumentIssue& issue) {
        return "DocumentIssue(path='" + issue.path + "', message='" + issue.message + "')";
      });
  module.def(
      "compact_document",
      [](nb::handle document) {
        return ms::python::from_json(ms::compact_document(ms::python::to_json(document)));
      },
      "document"_a);
  module.def(
      "normalize_document",
      [](nb::handle document) {
        return ms::python::from_json(ms::normalize_document(ms::python::to_json(document)));
      },
      "document"_a);
  module.def(
      "resolve_document",
      [](nb::handle document) {
        return ms::python::from_json(
            ms::run_definition_to_json(ms::resolve_document(ms::python::to_json(document))));
      },
      "document"_a);
  module.def(
      "validate_document",
      [](nb::handle document) {
        const auto held = ms::python::to_json(document);
        const nb::gil_scoped_release release;
        return ms::validate_document(held);
      },
      "document"_a);
  module.def(
      "read_document",
      [](const std::filesystem::path& path) {
        return ms::python::from_json(ms::read_document(path));
      },
      "path"_a);
  module.def(
      "write_document",
      [](const std::filesystem::path& path, nb::handle document) {
        ms::write_document(path, ms::python::to_json(document));
      },
      "path"_a, "document"_a);
}
