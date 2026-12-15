#include "microsimulator/environment.hpp"

#include <algorithm>
#include <cmath>
#include <span>
#include <stdexcept>
#include <utility>

namespace microsimulator {

InletSchedule::InletSchedule(float initial, std::vector<float> times, std::vector<float> values,
                             bool ramp)
    : initial(initial), times(std::move(times)), values(std::move(values)), ramp(ramp) {
  validate();
}

void InletSchedule::validate() const {
  if (times.size() != values.size()) {
    throw ModelError("an inlet schedule needs one concentration per time");
  }
  for (std::size_t index = 0; index < times.size(); ++index) {
    if (!std::isfinite(times[index]) || (index != 0 && times[index] <= times[index - 1])) {
      throw ModelError("inlet schedule times must be finite and strictly increasing");
    }
  }
  const auto valid = [](float value) { return std::isfinite(value) && value >= 0.0F; };
  if (!valid(initial) || !std::ranges::all_of(values, valid)) {
    throw ModelError("inlet schedule concentrations must be finite and non-negative");
  }
}

namespace {

// The value of a schedule at a time: `initial` until the first listed time,
// then each listed value from its time, joined by lines where it ramps.
[[nodiscard]] float scheduled(float initial, std::span<const float> times,
                              std::span<const float> values, bool ramp, double time) {
  if (!std::isfinite(time)) {
    throw std::invalid_argument("schedule time must be finite");
  }
  const auto passed = static_cast<std::size_t>(
      std::ranges::upper_bound(
          times, time,
          [](double moment, float change) { return moment < static_cast<double>(change); }) -
      times.begin());
  if (passed == 0) {
    return initial;
  }
  const auto current = values[passed - 1];
  if (!ramp || passed == times.size()) {
    return current;
  }
  const auto begin = static_cast<double>(times[passed - 1]);
  const auto finish = static_cast<double>(times[passed]);
  const auto fraction = (time - begin) / (finish - begin);
  return static_cast<float>(static_cast<double>(current) +
                            (static_cast<double>(values[passed]) - static_cast<double>(current)) *
                                fraction);
}

}  // namespace

float InletSchedule::at(double time) const {
  return scheduled(initial, times, values, ramp, time);
}

void PortSchedule::validate() const {
  if (times.size() != values.size()) {
    throw ModelError("a port schedule needs one value per time");
  }
  for (std::size_t index = 0; index < times.size(); ++index) {
    if (!std::isfinite(times[index]) || (index != 0 && times[index] <= times[index - 1])) {
      throw ModelError("port schedule times must be finite and strictly increasing");
    }
    if (!std::isfinite(values[index])) {
      throw ModelError("port schedule values must be finite");
    }
  }
}

InletSchedule pulse(float baseline, float pulse, float start, float end) {
  return {baseline, {start, end}, {pulse, baseline}};
}

Environment::Environment(Substrate device) : device_(device) {
}

Environment::Environment(Chamber device) : device_(std::move(device)) {
}

Environment::Environment(TrapChannel device) : device_(device) {
}

Environment::Environment(BiopixelTrap device) : device_(device) {
}

Environment::Environment(Layout device) : device_(std::move(device)) {
}

Environment::Environment(Dish device) : device_(device) {
}

Environment& Environment::flowing(float mean_speed) {
  if (!std::isfinite(mean_speed)) {
    throw ModelError("a device's flow speed must be finite");
  }
  flow_speed_ = mean_speed;
  return *this;
}

Environment& Environment::with_surface(Surface surface) {
  if (!std::isfinite(surface.friction) || surface.friction < 0.0F) {
    throw ModelError("a surface needs a finite, non-negative friction");
  }
  try {
    validate_adhesion(surface.adhesion);
  } catch (const std::invalid_argument& error) {
    throw ModelError(error.what());
  }
  surface_ = surface;
  return *this;
}

Environment& Environment::with_fluid(Fluid fluid) {
  if (!std::isfinite(fluid.viscosity) || fluid.viscosity <= 0.0F) {
    throw ModelError("a fluid needs a finite, positive viscosity");
  }
  if (!std::isfinite(fluid.density) || fluid.density < 0.0F) {
    throw ModelError("a fluid needs a finite, non-negative density");
  }
  fluid_ = fluid;
  return *this;
}

Environment& Environment::with_reservoir(Reservoir reservoir) {
  if (reservoir.name.empty()) {
    throw ModelError("a reservoir needs a name");
  }
  if (!std::isfinite(reservoir.volume) || reservoir.volume <= 0.0F) {
    throw ModelError("reservoir '" + reservoir.name + "' needs a finite positive volume");
  }
  if (!std::isfinite(reservoir.feed_flow) || reservoir.feed_flow < 0.0F) {
    throw ModelError("reservoir '" + reservoir.name + "' needs a finite, non-negative feed flow");
  }
  for (const auto* levels : {&reservoir.initial, &reservoir.feed}) {
    for (const auto& [signal, level] : *levels) {
      if (!std::isfinite(level) || level < 0.0F) {
        throw ModelError("reservoir '" + reservoir.name +
                         "' needs finite, non-negative concentrations");
      }
    }
  }
  for (auto& held : reservoirs_) {
    if (held.name == reservoir.name) {
      held = std::move(reservoir);
      return *this;
    }
  }
  reservoirs_.push_back(std::move(reservoir));
  return *this;
}

namespace detail {

float port_value(const LayoutPort& port, double time) {
  return scheduled(port.speed.value_or(port.pressure), port.schedule.times, port.schedule.values,
                   port.schedule.ramp, time);
}

FluidUnits fluid_units(const Fluid& fluid, double seconds_per_time) {
  // One Pa·s is one pN·s/µm², and one kg/m³ is 1e-12 pN·s²/µm⁴.
  return {
      .viscosity = static_cast<float>(static_cast<double>(fluid.viscosity) / seconds_per_time),
      .density = static_cast<float>(1.0e-12 * static_cast<double>(fluid.density) /
                                    (seconds_per_time * seconds_per_time)),
  };
}

}  // namespace detail

Environment& Environment::carrying(const Signal& signal, Medium medium) {
  if (signal.name.empty()) {
    throw ModelError("a signal needs a name");
  }
  if (!std::isfinite(medium.diffusion) || medium.diffusion < 0.0F) {
    throw ModelError("signal '" + signal.name + "' needs a finite, non-negative diffusion");
  }
  const auto valid = [](float value) { return std::isfinite(value) && value >= 0.0F; };
  if (!valid(medium.outlet) || !valid(medium.initial)) {
    throw ModelError("signal '" + signal.name + "' needs finite, non-negative concentrations");
  }
  medium.inlet.validate();
  for (auto& [existing, held] : media_) {
    if (existing.name == signal.name) {
      held = std::move(medium);
      return *this;
    }
  }
  media_.emplace_back(signal, std::move(medium));
  return *this;
}

Environment& Environment::removing_cells_where(Expr condition) {
  removal_ = removal_.has_value() ? (*removal_ || condition) : std::move(condition);
  return *this;
}

Environment& Environment::washing_out_beyond(float distance) {
  if (!std::isfinite(distance) || distance <= 0.0F) {
    throw ModelError("a washout distance must be positive and finite");
  }
  return removing_cells_where(abs(cell::y) > distance);
}

Environment& Environment::resolved_at(Vec3 spacing) {
  const auto valid = [](float value) { return std::isfinite(value) && value > 0.0F; };
  if (!valid(spacing.x) || !valid(spacing.y) || !valid(spacing.z)) {
    throw ModelError("lattice spacing must be positive and finite");
  }
  spacing_ = spacing;
  return *this;
}

Environment& Environment::integrating(SignalIntegrationKind kind) {
  integration_ = kind;
  return *this;
}

Environment& Environment::advecting(SignalAdvectionKind scheme) {
  advection_ = scheme;
  return *this;
}

Environment& Environment::solving(SignalSolveParameters parameters) {
  parameters.validate();
  solver_ = parameters;
  return *this;
}

#define MICROSIMULATOR_ENVIRONMENT_VERBS(Device)                            \
  Environment Device::flowing(float mean_speed) const {                     \
    return Environment(*this).flowing(mean_speed);                          \
  }                                                                         \
  Environment Device::carrying(const Signal& signal, Medium medium) const { \
    return Environment(*this).carrying(signal, std::move(medium));          \
  }                                                                         \
  Environment Device::removing_cells_where(Expr condition) const {          \
    return Environment(*this).removing_cells_where(std::move(condition));   \
  }                                                                         \
  Environment Device::resolved_at(Vec3 spacing) const {                     \
    return Environment(*this).resolved_at(spacing);                         \
  }                                                                         \
  Environment Device::with_fluid(Fluid fluid) const {                       \
    return Environment(*this).with_fluid(fluid);                            \
  }                                                                         \
  Environment Device::with_surface(Surface surface) const {                 \
    return Environment(*this).with_surface(surface);                        \
  }                                                                         \
  Environment Device::with_reservoir(Reservoir reservoir) const {           \
    return Environment(*this).with_reservoir(std::move(reservoir));         \
  }

MICROSIMULATOR_ENVIRONMENT_VERBS(TrapChannel)
MICROSIMULATOR_ENVIRONMENT_VERBS(BiopixelTrap)
MICROSIMULATOR_ENVIRONMENT_VERBS(Layout)
MICROSIMULATOR_ENVIRONMENT_VERBS(Dish)
MICROSIMULATOR_ENVIRONMENT_VERBS(Chamber)
MICROSIMULATOR_ENVIRONMENT_VERBS(Substrate)

#undef MICROSIMULATOR_ENVIRONMENT_VERBS

Environment TrapChannel::washing_out_beyond(float distance) const {
  return Environment(*this).washing_out_beyond(distance);
}

Environment BiopixelTrap::washing_out_beyond(float distance) const {
  return Environment(*this).washing_out_beyond(distance);
}

}  // namespace microsimulator
