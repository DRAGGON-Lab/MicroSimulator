#pragma once

#include <array>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

#include "microsimulator/constraints.hpp"
#include "microsimulator/contact_dynamics.hpp"
#include "microsimulator/expression.hpp"
#include "microsimulator/flow.hpp"
#include "microsimulator/signals.hpp"
#include "microsimulator/types.hpp"

namespace microsimulator {

// The concentration of one signal in the media entering a device, as a
// function of model time. It holds `initial` until `times[0]` and `values[i]`
// from `times[i]`. With `ramp` it varies linearly from each listed value to
// the next and holds the last one afterwards.
struct InletSchedule {
  float initial{0.0F};
  std::vector<float> times;
  std::vector<float> values;
  bool ramp{false};

  InletSchedule() = default;
  // Media of constant composition.
  InletSchedule(float constant)  // NOLINT(google-explicit-constructor)
      : initial(constant) {
  }
  InletSchedule(float initial, std::vector<float> times, std::vector<float> values,
                bool ramp = false);

  [[nodiscard]] float at(double time) const;
  [[nodiscard]] bool constant() const noexcept {
    return times.empty();
  }
  // Throws ModelError unless the times are finite and increasing, there is
  // one value per time, and every concentration is finite and non-negative.
  void validate() const;
};

// `baseline`, replaced by `pulse` from `start` until `end`.
[[nodiscard]] InletSchedule pulse(float baseline, float pulse, float start, float end);

// How the medium carries one signal.
struct Medium {
  float diffusion{0.0F};
  // The concentration entering with the media, where the device has an inlet.
  InletSchedule inlet{};
  // The concentration held just outside the device's outlet.
  float outlet{0.0F};
  // The concentration the fluid starts at.
  float initial{0.0F};
};

// The liquid a device carries. Its viscosity sets the pressures and the wall
// stresses of a flow at a given speed.
struct Fluid {
  // Dynamic viscosity in Pa·s. The default is water at 20 °C.
  float viscosity{1.0e-3F};
  // Density in kg/m³. Zero leaves inertia out of the flow.
  float density{0.0F};

  [[nodiscard]] bool operator==(const Fluid&) const = default;
};

// A well-mixed volume of liquid outside a device, behind one or more of its
// ports. What its ports carry out of the device enters it, and what they
// carry in leaves it, so the device can deplete it or feed it back. A feed
// brings liquid of a stated composition in at `feed_flow`, and an overflow
// carries off whatever the feed and the ports bring in beyond its volume,
// which therefore stays constant. A reservoir with a feed is a chemostat,
// and one whose ports return what they take is a recirculation loop.
struct Reservoir {
  std::string name;
  // In length cubed.
  float volume{0.0F};
  // The concentration of each named signal the reservoir starts with. A
  // signal not named starts at zero.
  std::vector<std::pair<Signal, float>> initial;
  // The volume the feed brings in per unit of time, and the concentration of
  // each named signal in it.
  float feed_flow{0.0F};
  std::vector<std::pair<Signal, float>> feed;
};

// The lattice of sites a device's signals live on.
struct Lattice {
  Vec3 origin{};
  GridShape shape{};
  Vec3 spacing{1.0F, 1.0F, 1.0F};
};

class Environment;

// What a device's walls, floor, and roof are to a cell they press on.
struct Surface {
  // The friction of a surface on a cell it presses on, in T/µm² for model
  // time T: a force per unit speed, per unit of the cell's length, and per
  // unit of the force the surface presses with. A wall presses on a cell
  // that overlaps it, as a floor and a roof closer together than a cell is
  // wide do. Zero is a surface that only keeps cells out.
  float friction{0.0F};
  // How the poles of cells stick to the surface. Its rates are per unit of
  // model time, and a model draws its binding and letting go from its own
  // seed.
  Adhesion adhesion{};

  [[nodiscard]] bool operator==(const Surface&) const = default;
};

// The verbs every device shares. Each returns the environment the device
// makes with one more thing said about it.
#define MICROSIMULATOR_ENVIRONMENT_VERBS                                              \
  [[nodiscard]] Environment flowing(float mean_speed) const;                          \
  [[nodiscard]] Environment carrying(const Signal& signal, Medium medium = {}) const; \
  [[nodiscard]] Environment removing_cells_where(Expr condition) const;               \
  [[nodiscard]] Environment resolved_at(Vec3 spacing) const;                          \
  [[nodiscard]] Environment with_fluid(Fluid fluid) const;                            \
  [[nodiscard]] Environment with_surface(Surface surface) const;                      \
  [[nodiscard]] Environment with_reservoir(Reservoir reservoir) const;

// An open-sided cell trap beside a straight flow channel.
//
// The trap is `trap.x` deep, `trap.y` wide, and `trap.z` high, centered on
// the x axis with its open face at x = 0 and its back wall at x = trap.x. The
// channel runs along y between x = -channel_width and x = 0, at the trap's
// height, and media flows along +y. Solid blocks seal the trap's other three
// sides.
struct TrapChannel {
  Vec3 trap{40.0F, 20.0F, 1.5F};
  float channel_width{20.0F};
  // Zero stands for six trap widths.
  float channel_length{0.0F};
  float wall_thickness{2.0F};

  MICROSIMULATOR_ENVIRONMENT_VERBS
  // Removes cells carried further than this along the channel from the trap.
  [[nodiscard]] Environment washing_out_beyond(float distance) const;
  [[nodiscard]] float length() const noexcept {
    return channel_length > 0.0F ? channel_length : 6.0F * trap.y;
  }
};

// One trap of a biopixel array: a shallow monolayer cavity beside a tall
// channel. The cavity spans 0 to `trap_depth` in x with its open face at
// x = 0, `trap_width` in y, and `trap_height` in z above the floor at z = 0.
// The channel runs along y between x = -channel_width and x = 0 at the full
// `channel_height`. The default trap is the 100 by 85 by 1.65 micrometer
// region of Prindle et al. (Nature 481, 39-44, 2012).
struct BiopixelTrap {
  float trap_depth{85.0F};
  float trap_width{100.0F};
  float trap_height{1.65F};
  float channel_width{100.0F};
  float channel_height{10.0F};
  float channel_length{300.0F};
  float wall_thickness{10.0F};

  MICROSIMULATOR_ENVIRONMENT_VERBS
  [[nodiscard]] Environment washing_out_beyond(float distance) const;
};

// How the speed a port carries, or the pressure it holds, changes over model
// time. The port has its stated value until `times[0]` and `values[i]` from
// `times[i]`. With `ramp` it varies linearly from each listed value to the
// next and holds the last one afterwards.
struct PortSchedule {
  std::vector<float> times;
  std::vector<float> values;
  bool ramp{false};

  [[nodiscard]] bool constant() const noexcept {
    return times.empty();
  }
  // Throws ModelError unless the times are finite and increasing and there
  // is one finite value per time.
  void validate() const;
  [[nodiscard]] bool operator==(const PortSchedule&) const = default;
};

// An opening in one side of a layout, through which media enters or leaves.
// `low` and `high` bound it along its side: along y on an x side and along x
// on a y side. With a `speed` it carries that mean speed, positive into the
// device; without one it holds `pressure`, in Pa. `schedule` changes
// whichever of the two the port states over time.
struct LayoutPort {
  GridFace side{GridFace::y_lower};
  float low{0.0F};
  float high{0.0F};
  std::optional<float> speed;
  float pressure{0.0F};
  PortSchedule schedule{};
  // The reservoir the port opens onto, by name. The media just outside the
  // port are then the reservoir's, whichever way the port flows, and what
  // the port carries enters or leaves the reservoir.
  std::optional<std::string> reservoir;
  // The concentration of each named signal in the media just outside the
  // port. A signal not named takes its medium's inlet where the port's flow
  // runs inward and its outlet elsewhere.
  std::vector<std::pair<Signal, float>> media;
};

// One box of fluid in a layout, from its low corner to its high corner.
struct FluidBox {
  Vec3 low{};
  Vec3 high{};
};

// Fluid drawn as boxes standing on a common floor at z = 0, such as a window
// of a chip design. The window spans 0 to size[0] in x and 0 to size[1] in
// y. Where boxes overlap the fluid is as high as the tallest. With ports,
// media enters and leaves through them and the rest of every side is wall.
// Without ports, media enters through the whole `inlet` face and leaves
// through the face opposite.
struct Layout {
  std::vector<FluidBox> boxes;
  std::array<float, 2> size{0.0F, 0.0F};
  GridFace inlet{GridFace::y_lower};
  float wall_thickness{10.0F};
  std::vector<LayoutPort> ports;
  // Solves the resolved Stokes flow through the ports in place of the
  // shallow depth-averaged flow.
  bool resolved_flow{false};
  float flow_tolerance{1.0e-6F};

  MICROSIMULATOR_ENVIRONMENT_VERBS
};

// A substrate at z = 0 with open space above. This is the model default.
// An explicit empty Chamber instead gives cells unbounded 3D space.
struct Substrate {
  MICROSIMULATOR_ENVIRONMENT_VERBS
};

// A round dish: a cylinder about the z axis that holds the cells inside it.
struct Dish {
  float radius{30.0F};
  float height{2.0F};
  Vec3 center{};

  MICROSIMULATOR_ENVIRONMENT_VERBS
};

// Walls stated one by one, around an optional lattice for signals. Cells go
// wherever the walls let them, and the lattice's faces are closed unless a
// boundary says otherwise.
struct Chamber {
  std::vector<PlaneConstraintInit> planes;
  std::vector<SphereConstraintInit> spheres;
  std::vector<BoxConstraintInit> boxes;
  std::vector<CylinderConstraintInit> cylinders;
  std::optional<Lattice> lattice;
  // Lattice sites inside a box or cylinder that keeps cells out are solid.
  bool walls_block_signals{false};
  // The lower and upper y faces hold the inlet and outlet concentrations of
  // each medium, and flow runs between them.
  bool y_flow_faces{false};

  MICROSIMULATOR_ENVIRONMENT_VERBS
};

#undef MICROSIMULATOR_ENVIRONMENT_VERBS

using Device = std::variant<Chamber, TrapChannel, BiopixelTrap, Layout, Dish, Substrate>;

// Where a model's cells live: a device, the media it carries, and how fast
// the media flows.
class Environment {
 public:
  Environment() = default;
  Environment(Substrate device);     // NOLINT(google-explicit-constructor)
  Environment(Chamber device);       // NOLINT(google-explicit-constructor)
  Environment(TrapChannel device);   // NOLINT(google-explicit-constructor)
  Environment(BiopixelTrap device);  // NOLINT(google-explicit-constructor)
  Environment(Layout device);        // NOLINT(google-explicit-constructor)
  Environment(Dish device);          // NOLINT(google-explicit-constructor)

  // Media flows through the device at this mean speed, in model units.
  Environment& flowing(float mean_speed);
  // The medium carries a signal. Signals take the order they are named in.
  Environment& carrying(const Signal& signal, Medium medium = {});
  // Cells for which the condition is not zero leave the model.
  Environment& removing_cells_where(Expr condition);
  // Cells further than this from the origin along y, the axis a trap's
  // channel runs along, leave the model.
  Environment& washing_out_beyond(float distance);
  // The spacing of the lattice the signals live on. A device has a default
  // that puts two sites through its shallowest fluid.
  Environment& resolved_at(Vec3 spacing);
  Environment& integrating(SignalIntegrationKind kind);
  // How a face's advective flux takes its concentration.
  Environment& advecting(SignalAdvectionKind scheme);
  Environment& solving(SignalSolveParameters parameters);
  // The liquid the device carries.
  Environment& with_fluid(Fluid fluid);
  // What the device's walls are to a cell they press on.
  Environment& with_surface(Surface surface);
  // A reservoir that ports of the device may open onto. A reservoir of a
  // name already held replaces it.
  Environment& with_reservoir(Reservoir reservoir);

  [[nodiscard]] const std::vector<Reservoir>& reservoirs() const noexcept {
    return reservoirs_;
  }

  [[nodiscard]] const Fluid& fluid() const noexcept {
    return fluid_;
  }
  [[nodiscard]] const Surface& surface() const noexcept {
    return surface_;
  }
  [[nodiscard]] const Device& device() const noexcept {
    return device_;
  }
  [[nodiscard]] float flow_speed() const noexcept {
    return flow_speed_;
  }
  [[nodiscard]] const std::vector<std::pair<Signal, Medium>>& media() const noexcept {
    return media_;
  }
  [[nodiscard]] const std::optional<Expr>& removal() const noexcept {
    return removal_;
  }
  [[nodiscard]] const std::optional<Vec3>& spacing() const noexcept {
    return spacing_;
  }
  [[nodiscard]] SignalIntegrationKind integration() const noexcept {
    return integration_;
  }
  [[nodiscard]] SignalAdvectionKind advection() const noexcept {
    return advection_;
  }
  [[nodiscard]] const SignalSolveParameters& solver() const noexcept {
    return solver_;
  }

 private:
  Device device_{Substrate{}};
  Fluid fluid_{};
  Surface surface_{};
  std::vector<Reservoir> reservoirs_;
  float flow_speed_{0.0F};
  std::vector<std::pair<Signal, Medium>> media_;
  std::optional<Expr> removal_;
  std::optional<Vec3> spacing_;
  SignalIntegrationKind integration_{SignalIntegrationKind::backward_euler};
  SignalAdvectionKind advection_{SignalAdvectionKind::upwind};
  SignalSolveParameters solver_{};
};

// The relative mobility of shallow flow through a grid's fluid: for each
// site, the square of its column's gap height over the tallest gap, and zero
// at a solid site.
[[nodiscard]] std::vector<float> gap_mobility(const SignalGridSpec& spec);

namespace detail {

// A fluid in the engine's units, for a model whose time unit lasts
// `seconds_per_time` seconds. With lengths in µm and forces in pN, viscosity
// is in pN·T/µm² and density in pN·T²/µm⁴, and pressures come out in Pa.
struct FluidUnits {
  float viscosity{0.0F};
  float density{0.0F};
};
[[nodiscard]] FluidUnits fluid_units(const Fluid& fluid, double seconds_per_time);

// The mean speed a port carries, or the pressure it holds, at a model time.
[[nodiscard]] float port_value(const LayoutPort& port, double time);

// How media moves through a projected device.
enum class DeviceFlow : std::uint8_t {
  // Nothing drives the fluid.
  none,
  // Media runs from one whole face to the face opposite.
  axis,
  // Media runs through ports.
  ports,
};

// A device laid out as the engine takes it: walls for mechanics, and for a
// device that carries signals a grid with its obstacle mask and the kinds of
// its boundaries. Boundary values, patches' values, diffusion, and the
// velocity field are the model's to fill in.
struct DeviceProjection {
  std::vector<PlaneConstraintInit> planes;
  std::vector<SphereConstraintInit> spheres;
  std::vector<BoxConstraintInit> boxes;
  std::vector<CylinderConstraintInit> cylinders;

  // The lattice, its obstacles, and its boundary kinds. Each port has one
  // patch on its face, in the order of the ports on that face.
  SignalGridSpec grid;

  DeviceFlow flow{DeviceFlow::none};
  // For axis flow: the axis, and the face media enters through.
  FlowAxis axis{FlowAxis::y};
  GridFace inlet{GridFace::y_lower};
  // For port flow: one per port of the layout, in its order.
  std::vector<FlowPort> ports;
};

// The lattice spacing a device takes when its environment states none.
[[nodiscard]] Vec3 default_spacing(const Device& device);

// Lays out a device's walls. With `with_grid` it also lays out the lattice
// at the given spacing, for `signal_count` signals. Throws ModelError for a
// device whose dimensions cannot be built.
[[nodiscard]] DeviceProjection project_device(const Device& device, bool with_grid, Vec3 spacing,
                                              std::uint32_t signal_count);

}  // namespace detail

}  // namespace microsimulator
