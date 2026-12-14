#include <nanobind/nanobind.h>
#include <nanobind/ndarray.h>
#include <nanobind/stl/array.h>
#include <nanobind/stl/optional.h>
#include <nanobind/stl/pair.h>
#include <nanobind/stl/string.h>
#include <nanobind/stl/vector.h>

#include "microsimulator/simulation.hpp"
#include "microsimulator/threads.hpp"
#include "native_call.hpp"

namespace nb = nanobind;
using namespace nb::literals;
void bind_occupancy(nb::module_& module);
void bind_serialization(nb::module_& module);
void bind_model(nb::module_& module);
void bind_session(nb::module_& module);
void bind_design(nb::module_& module);
void bind_masks(nb::module_& module);
void bind_replay(nb::module_& module);
void bind_analysis(nb::module_& module);
void bind_sbml(nb::module_& module);

NB_MODULE(_core, module) {
  module.doc() = "MicroSimulator native simulation core";

  module.def("backend_device_count", &microsimulator::backend_device_count, "backend"_a);
  module.def(
      "signal_boundary_region_offsets",
      [](const microsimulator::SignalGridSpec& spec) {
        const auto offsets = microsimulator::signal_boundary_region_offsets(spec);
        return std::vector<std::size_t>(offsets.begin(), offsets.end());
      },
      "spec"_a);
  module.def("signal_boundary_region_count", &microsimulator::signal_boundary_region_count,
             "spec"_a);
  module.def("backend_available", &microsimulator::backend_available, "backend"_a,
             "device_index"_a = 0);
  module.def("cpu_thread_count", &microsimulator::cpu_thread_count,
             "Threads that native CPU work is spread over. Results do not depend on it.");
  module.def(
      "set_cpu_thread_count",
      [](std::size_t count) {
        // The change waits for native work on another thread, which may need
        // the interpreter to finish.
        const nb::gil_scoped_release release;
        microsimulator::set_cpu_thread_count(count);
      },
      "count"_a, "Sets the native CPU thread count. Zero restores the default.");

  nb::enum_<microsimulator::BackendKind>(module, "BackendKind")
      .value("CPU", microsimulator::BackendKind::cpu)
      .value("METAL", microsimulator::BackendKind::metal)
      .value("CUDA", microsimulator::BackendKind::cuda);

  bind_occupancy(module);

  nb::enum_<microsimulator::BackendFeature>(module, "BackendFeature")
      .value("GROWTH", microsimulator::BackendFeature::growth)
      .value("SPECIES", microsimulator::BackendFeature::species)
      .value("CELL_CONTACTS", microsimulator::BackendFeature::cell_contacts)
      .value("EXTERNAL_CONSTRAINTS", microsimulator::BackendFeature::external_constraints)
      .value("SIGNALS", microsimulator::BackendFeature::signals)
      .value("COUPLED_RATES", microsimulator::BackendFeature::coupled_rates)
      .value("DEPTH_AVERAGED_FLOW", microsimulator::BackendFeature::depth_averaged_flow)
      .value("RESOLVED_FLOW", microsimulator::BackendFeature::resolved_flow)
      .value("CONTACT_DYNAMICS", microsimulator::BackendFeature::contact_dynamics);

  nb::enum_<microsimulator::FlowAxis>(module, "FlowAxis")
      .value("X", microsimulator::FlowAxis::x)
      .value("Y", microsimulator::FlowAxis::y)
      .value("Z", microsimulator::FlowAxis::z);

  nb::enum_<microsimulator::GridBoundaryKind>(module, "GridBoundaryKind")
      .value("NO_FLUX", microsimulator::GridBoundaryKind::no_flux)
      .value("PERIODIC", microsimulator::GridBoundaryKind::periodic)
      .value("FIXED", microsimulator::GridBoundaryKind::fixed);
  nb::enum_<microsimulator::GridFace>(module, "GridFace")
      .value("X_LOWER", microsimulator::GridFace::x_lower)
      .value("X_UPPER", microsimulator::GridFace::x_upper)
      .value("Y_LOWER", microsimulator::GridFace::y_lower)
      .value("Y_UPPER", microsimulator::GridFace::y_upper)
      .value("Z_LOWER", microsimulator::GridFace::z_lower)
      .value("Z_UPPER", microsimulator::GridFace::z_upper);

  nb::enum_<microsimulator::SignalAdvectionKind>(module, "SignalAdvectionKind")
      .value("UPWIND", microsimulator::SignalAdvectionKind::upwind)
      .value("VAN_LEER", microsimulator::SignalAdvectionKind::van_leer);

  nb::enum_<microsimulator::SignalIntegrationKind>(module, "SignalIntegrationKind")
      .value("FORWARD_EULER", microsimulator::SignalIntegrationKind::forward_euler)
      .value("CRANK_NICOLSON", microsimulator::SignalIntegrationKind::crank_nicolson)
      .value("BACKWARD_EULER", microsimulator::SignalIntegrationKind::backward_euler);

  nb::enum_<microsimulator::RateOp>(module, "RateOp")
      .value("CONSTANT", microsimulator::RateOp::constant)
      .value("SPECIES", microsimulator::RateOp::species)
      .value("POSITION_X", microsimulator::RateOp::position_x)
      .value("POSITION_Y", microsimulator::RateOp::position_y)
      .value("POSITION_Z", microsimulator::RateOp::position_z)
      .value("CELL_LENGTH", microsimulator::RateOp::cell_length)
      .value("CELL_RADIUS", microsimulator::RateOp::cell_radius)
      .value("GROWTH_RATE", microsimulator::RateOp::growth_rate)
      .value("CELL_TYPE", microsimulator::RateOp::cell_type)
      .value("CELL_VOLUME", microsimulator::RateOp::cell_volume)
      .value("CELL_VOLUME_CHANGE_RATE", microsimulator::RateOp::cell_volume_change_rate)
      .value("CELL_SURFACE_AREA", microsimulator::RateOp::cell_surface_area)
      .value("ADD", microsimulator::RateOp::add)
      .value("SUBTRACT", microsimulator::RateOp::subtract)
      .value("MULTIPLY", microsimulator::RateOp::multiply)
      .value("DIVIDE", microsimulator::RateOp::divide)
      .value("POWER", microsimulator::RateOp::power)
      .value("MINIMUM", microsimulator::RateOp::minimum)
      .value("MAXIMUM", microsimulator::RateOp::maximum)
      .value("NEGATE", microsimulator::RateOp::negate)
      .value("EXPONENTIAL", microsimulator::RateOp::exponential)
      .value("LOGARITHM", microsimulator::RateOp::logarithm)
      .value("LESS", microsimulator::RateOp::less)
      .value("LESS_EQUAL", microsimulator::RateOp::less_equal)
      .value("GREATER", microsimulator::RateOp::greater)
      .value("GREATER_EQUAL", microsimulator::RateOp::greater_equal)
      .value("EQUAL", microsimulator::RateOp::equal)
      .value("SELECT", microsimulator::RateOp::select)
      .value("SIGNAL", microsimulator::RateOp::signal);

  nb::enum_<microsimulator::ConstraintRegion>(module, "ConstraintRegion")
      .value("OUTSIDE", microsimulator::ConstraintRegion::outside)
      .value("INSIDE", microsimulator::ConstraintRegion::inside);
  module.attr("SphereRegion") = module.attr("ConstraintRegion");

  nb::enum_<microsimulator::ExternalConstraintKind>(module, "ExternalConstraintKind")
      .value("PLANE", microsimulator::ExternalConstraintKind::plane)
      .value("SPHERE", microsimulator::ExternalConstraintKind::sphere)
      .value("BOX", microsimulator::ExternalConstraintKind::box)
      .value("CYLINDER", microsimulator::ExternalConstraintKind::cylinder);

  nb::enum_<microsimulator::RodContactLocation>(module, "RodContactLocation")
      .value("NEGATIVE", microsimulator::RodContactLocation::negative)
      .value("POSITIVE", microsimulator::RodContactLocation::positive)
      .value("INTERIOR", microsimulator::RodContactLocation::interior);
  module.attr("RodEndpoint") = module.attr("RodContactLocation");

  nb::enum_<microsimulator::GrowthLoadLaw>(module, "GrowthLoadLaw")
      .value("NONE", microsimulator::GrowthLoadLaw::none)
      .value("EXPONENTIAL", microsimulator::GrowthLoadLaw::exponential)
      .value("LINEAR", microsimulator::GrowthLoadLaw::linear);

  nb::class_<microsimulator::Vec3>(module, "Vec3")
      .def(nb::init<float, float, float>(), "x"_a = 0.0F, "y"_a = 0.0F, "z"_a = 0.0F)
      .def_rw("x", &microsimulator::Vec3::x)
      .def_rw("y", &microsimulator::Vec3::y)
      .def_rw("z", &microsimulator::Vec3::z);

  nb::class_<microsimulator::BackendInfo>(module, "BackendInfo")
      .def_ro("kind", &microsimulator::BackendInfo::kind)
      .def_ro("name", &microsimulator::BackendInfo::name)
      .def_ro("device", &microsimulator::BackendInfo::device)
      .def_ro("device_index", &microsimulator::BackendInfo::device_index)
      .def_ro("native", &microsimulator::BackendInfo::native);

  nb::class_<microsimulator::GridFacePatch>(module, "GridFacePatch")
      .def(nb::init<>())
      .def(
          "__init__",
          [](microsimulator::GridFacePatch* patch, std::array<std::uint32_t, 2> begin,
             std::array<std::uint32_t, 2> end) {
            new (patch) microsimulator::GridFacePatch{.begin = begin, .end = end};
          },
          "begin"_a, "end"_a)
      .def_rw("begin", &microsimulator::GridFacePatch::begin)
      .def_rw("end", &microsimulator::GridFacePatch::end);

  nb::class_<microsimulator::GridBoundaryPatch>(module, "GridBoundaryPatch")
      .def(nb::init<>())
      .def(
          "__init__",
          [](microsimulator::GridBoundaryPatch* patch, const microsimulator::GridFacePatch& region,
             std::vector<float> values) {
            new (patch)
                microsimulator::GridBoundaryPatch{.region = region, .values = std::move(values)};
          },
          "region"_a, "values"_a)
      .def_rw("region", &microsimulator::GridBoundaryPatch::region)
      .def_rw("values", &microsimulator::GridBoundaryPatch::values);

  nb::class_<microsimulator::GridBoundary>(module, "GridBoundary")
      .def(nb::init<>())
      .def_rw("kind", &microsimulator::GridBoundary::kind)
      .def_rw("values", &microsimulator::GridBoundary::values)
      .def_rw("patches", &microsimulator::GridBoundary::patches)
      .def("validate", &microsimulator::GridBoundary::validate, "signal_count"_a);

  nb::class_<microsimulator::GridShape>(module, "GridShape")
      .def(nb::init<>())
      .def_rw("x", &microsimulator::GridShape::x)
      .def_rw("y", &microsimulator::GridShape::y)
      .def_rw("z", &microsimulator::GridShape::z);

  nb::class_<microsimulator::SignalSolveParameters>(module, "SignalSolveParameters")
      .def(
          "__init__",
          [](microsimulator::SignalSolveParameters* self, std::uint32_t max_iterations,
             float absolute_tolerance, float relative_tolerance) {
            new (self)
                microsimulator::SignalSolveParameters{.max_iterations = max_iterations,
                                                      .absolute_tolerance = absolute_tolerance,
                                                      .relative_tolerance = relative_tolerance};
          },
          "max_iterations"_a = microsimulator::SignalSolveParameters{}.max_iterations,
          "absolute_tolerance"_a = microsimulator::SignalSolveParameters{}.absolute_tolerance,
          "relative_tolerance"_a = microsimulator::SignalSolveParameters{}.relative_tolerance)
      .def_rw("max_iterations", &microsimulator::SignalSolveParameters::max_iterations)
      .def_rw("absolute_tolerance", &microsimulator::SignalSolveParameters::absolute_tolerance)
      .def_rw("relative_tolerance", &microsimulator::SignalSolveParameters::relative_tolerance)
      .def("validate", &microsimulator::SignalSolveParameters::validate);

  nb::class_<microsimulator::SignalSolveReport>(module, "SignalSolveReport")
      .def_ro("converged", &microsimulator::SignalSolveReport::converged)
      .def_ro("iterations", &microsimulator::SignalSolveReport::iterations)
      .def_ro("residual_rms", &microsimulator::SignalSolveReport::residual_rms)
      .def_ro("boundary_amounts", &microsimulator::SignalSolveReport::boundary_amounts);

  nb::class_<microsimulator::SignalGridAffineReaction>(module, "SignalGridAffineReaction")
      .def(nb::init<>())
      .def_rw("source_rates", &microsimulator::SignalGridAffineReaction::source_rates)
      .def_rw("loss_rates", &microsimulator::SignalGridAffineReaction::loss_rates)
      .def("validate", &microsimulator::SignalGridAffineReaction::validate, "level_count"_a);

  nb::class_<microsimulator::SignalGridVelocityField>(module, "SignalGridVelocityField")
      .def(nb::init<>())
      .def_rw("x_faces", &microsimulator::SignalGridVelocityField::x_faces)
      .def_rw("y_faces", &microsimulator::SignalGridVelocityField::y_faces)
      .def_rw("z_faces", &microsimulator::SignalGridVelocityField::z_faces);

  nb::enum_<microsimulator::FlowPortKind>(module, "FlowPortKind")
      .value("SPEED", microsimulator::FlowPortKind::speed)
      .value("PRESSURE", microsimulator::FlowPortKind::pressure);

  nb::class_<microsimulator::FlowPort>(module, "FlowPort")
      .def(nb::init<>())
      .def(
          "__init__",
          [](microsimulator::FlowPort* port, microsimulator::GridFace face,
             const microsimulator::GridFacePatch& patch, microsimulator::FlowPortKind kind,
             float value) {
            new (port) microsimulator::FlowPort{
                .face = face, .patch = patch, .kind = kind, .value = value};
          },
          "face"_a, "patch"_a, "kind"_a, "value"_a)
      .def_rw("face", &microsimulator::FlowPort::face)
      .def_rw("patch", &microsimulator::FlowPort::patch)
      .def_rw("kind", &microsimulator::FlowPort::kind)
      .def_rw("value", &microsimulator::FlowPort::value);

  nb::class_<microsimulator::FlowDrag>(module, "FlowDrag")
      .def(nb::init<>())
      .def_rw("drag", &microsimulator::FlowDrag::drag)
      .def_rw("source", &microsimulator::FlowDrag::source);

  nb::class_<microsimulator::FlowPortState>(module, "FlowPortState")
      .def_ro("pressure", &microsimulator::FlowPortState::pressure)
      .def_ro("flux", &microsimulator::FlowPortState::flux)
      .def_ro("mean_speed", &microsimulator::FlowPortState::mean_speed);

  nb::class_<microsimulator::DepthAveragedPortFlowParameters>(module,
                                                              "DepthAveragedPortFlowParameters")
      .def(nb::init<>())
      .def_rw("relative_tolerance",
              &microsimulator::DepthAveragedPortFlowParameters::relative_tolerance)
      .def_rw("max_iterations", &microsimulator::DepthAveragedPortFlowParameters::max_iterations)
      .def_rw("viscosity", &microsimulator::DepthAveragedPortFlowParameters::viscosity)
      .def_rw("cells", &microsimulator::DepthAveragedPortFlowParameters::cells)
      .def("validate", &microsimulator::DepthAveragedPortFlowParameters::validate);

  nb::class_<microsimulator::DepthAveragedPortFlowReport>(module, "DepthAveragedPortFlowReport")
      .def_ro("solves", &microsimulator::DepthAveragedPortFlowReport::solves)
      .def_ro("iterations", &microsimulator::DepthAveragedPortFlowReport::iterations)
      .def_ro("relative_residual", &microsimulator::DepthAveragedPortFlowReport::relative_residual)
      .def_ro("max_speed", &microsimulator::DepthAveragedPortFlowReport::max_speed);

  nb::class_<microsimulator::DepthAveragedPortFlowResult>(module, "DepthAveragedPortFlowResult")
      .def_ro("field", &microsimulator::DepthAveragedPortFlowResult::field)
      .def_ro("pressure", &microsimulator::DepthAveragedPortFlowResult::pressure)
      .def_ro("report", &microsimulator::DepthAveragedPortFlowResult::report)
      .def_ro("ports", &microsimulator::DepthAveragedPortFlowResult::ports);

  nb::class_<microsimulator::ResolvedPortFlowParameters>(module, "ResolvedPortFlowParameters")
      .def(nb::init<>())
      .def_rw("relative_tolerance", &microsimulator::ResolvedPortFlowParameters::relative_tolerance)
      .def_rw("max_outer_iterations",
              &microsimulator::ResolvedPortFlowParameters::max_outer_iterations)
      .def_rw("inner_relative_tolerance",
              &microsimulator::ResolvedPortFlowParameters::inner_relative_tolerance)
      .def_rw("max_inner_iterations",
              &microsimulator::ResolvedPortFlowParameters::max_inner_iterations)
      .def_rw("viscosity", &microsimulator::ResolvedPortFlowParameters::viscosity)
      .def_rw("cells", &microsimulator::ResolvedPortFlowParameters::cells)
      .def("validate", &microsimulator::ResolvedPortFlowParameters::validate);

  nb::class_<microsimulator::ResolvedPortFlowReport>(module, "ResolvedPortFlowReport")
      .def_ro("solves", &microsimulator::ResolvedPortFlowReport::solves)
      .def_ro("outer_iterations", &microsimulator::ResolvedPortFlowReport::outer_iterations)
      .def_ro("inner_iterations", &microsimulator::ResolvedPortFlowReport::inner_iterations)
      .def_ro("relative_residual", &microsimulator::ResolvedPortFlowReport::relative_residual)
      .def_ro("momentum_relative_residual",
              &microsimulator::ResolvedPortFlowReport::momentum_relative_residual)
      .def_ro("divergence_rms", &microsimulator::ResolvedPortFlowReport::divergence_rms)
      .def_ro("max_speed", &microsimulator::ResolvedPortFlowReport::max_speed)
      .def_ro("min_gap_voxels", &microsimulator::ResolvedPortFlowReport::min_gap_voxels);

  nb::class_<microsimulator::ResolvedPortFlowResult>(module, "ResolvedPortFlowResult")
      .def_ro("field", &microsimulator::ResolvedPortFlowResult::field)
      .def_ro("pressure", &microsimulator::ResolvedPortFlowResult::pressure)
      .def_ro("report", &microsimulator::ResolvedPortFlowResult::report)
      .def_ro("ports", &microsimulator::ResolvedPortFlowResult::ports);

  nb::class_<microsimulator::FlowState>(module, "FlowState")
      .def(nb::init<>())
      .def_rw("velocity", &microsimulator::FlowState::velocity)
      .def_rw("previous_velocity", &microsimulator::FlowState::previous_velocity)
      .def_rw("time_step", &microsimulator::FlowState::time_step)
      .def_rw("time", &microsimulator::FlowState::time);

  nb::class_<microsimulator::InertialFlowParameters>(module, "InertialFlowParameters")
      .def(nb::init<>())
      .def_rw("density", &microsimulator::InertialFlowParameters::density)
      .def_rw("viscosity", &microsimulator::InertialFlowParameters::viscosity)
      .def_rw("duration", &microsimulator::InertialFlowParameters::duration)
      .def_rw("time_step", &microsimulator::InertialFlowParameters::time_step)
      .def_rw("courant", &microsimulator::InertialFlowParameters::courant)
      .def_rw("steady_tolerance", &microsimulator::InertialFlowParameters::steady_tolerance)
      .def_rw("max_steps", &microsimulator::InertialFlowParameters::max_steps)
      .def_rw("relative_tolerance", &microsimulator::InertialFlowParameters::relative_tolerance)
      .def_rw("max_outer_iterations", &microsimulator::InertialFlowParameters::max_outer_iterations)
      .def_rw("inner_relative_tolerance",
              &microsimulator::InertialFlowParameters::inner_relative_tolerance)
      .def_rw("max_inner_iterations", &microsimulator::InertialFlowParameters::max_inner_iterations)
      .def_rw("cells", &microsimulator::InertialFlowParameters::cells)
      .def("validate", &microsimulator::InertialFlowParameters::validate);

  nb::class_<microsimulator::InertialFlowReport>(module, "InertialFlowReport")
      .def_ro("steps", &microsimulator::InertialFlowReport::steps)
      .def_ro("solves", &microsimulator::InertialFlowReport::solves)
      .def_ro("outer_iterations", &microsimulator::InertialFlowReport::outer_iterations)
      .def_ro("inner_iterations", &microsimulator::InertialFlowReport::inner_iterations)
      .def_ro("relative_residual", &microsimulator::InertialFlowReport::relative_residual)
      .def_ro("momentum_relative_residual",
              &microsimulator::InertialFlowReport::momentum_relative_residual)
      .def_ro("divergence_rms", &microsimulator::InertialFlowReport::divergence_rms)
      .def_ro("max_speed", &microsimulator::InertialFlowReport::max_speed)
      .def_ro("time_step", &microsimulator::InertialFlowReport::time_step)
      .def_ro("change", &microsimulator::InertialFlowReport::change)
      .def_ro("steady", &microsimulator::InertialFlowReport::steady);

  nb::class_<microsimulator::InertialFlowResult>(module, "InertialFlowResult")
      .def_ro("field", &microsimulator::InertialFlowResult::field)
      .def_ro("pressure", &microsimulator::InertialFlowResult::pressure)
      .def_ro("state", &microsimulator::InertialFlowResult::state)
      .def_ro("report", &microsimulator::InertialFlowResult::report)
      .def_ro("ports", &microsimulator::InertialFlowResult::ports);

  nb::class_<microsimulator::DepthAveragedFlowParameters>(module, "DepthAveragedFlowParameters")
      .def(nb::init<>())
      .def_rw("mean_inlet_speed", &microsimulator::DepthAveragedFlowParameters::mean_inlet_speed)
      .def_rw("axis", &microsimulator::DepthAveragedFlowParameters::axis)
      .def_rw("relative_tolerance",
              &microsimulator::DepthAveragedFlowParameters::relative_tolerance)
      .def_rw("max_iterations", &microsimulator::DepthAveragedFlowParameters::max_iterations)
      .def_rw("viscosity", &microsimulator::DepthAveragedFlowParameters::viscosity)
      .def_rw("cells", &microsimulator::DepthAveragedFlowParameters::cells)
      .def("validate", &microsimulator::DepthAveragedFlowParameters::validate);

  nb::class_<microsimulator::DepthAveragedFlowReport>(module, "DepthAveragedFlowReport")
      .def_ro("iterations", &microsimulator::DepthAveragedFlowReport::iterations)
      .def_prop_ro("residual",
                   [](const microsimulator::DepthAveragedFlowReport& report) {
                     return report.relative_residual;
                   })
      .def_ro("relative_residual", &microsimulator::DepthAveragedFlowReport::relative_residual)
      .def_ro("mean_inlet_speed", &microsimulator::DepthAveragedFlowReport::mean_inlet_speed)
      .def_ro("max_speed", &microsimulator::DepthAveragedFlowReport::max_speed);

  nb::class_<microsimulator::DepthAveragedFlowResult>(module, "DepthAveragedFlowResult")
      .def_ro("field", &microsimulator::DepthAveragedFlowResult::field)
      .def_ro("pressure", &microsimulator::DepthAveragedFlowResult::pressure)
      .def_ro("report", &microsimulator::DepthAveragedFlowResult::report);

  nb::class_<microsimulator::DepositCells>(module, "DepositCells")
      .def(nb::init<>())
      .def_rw("positions", &microsimulator::DepositCells::positions)
      .def_rw("lengths", &microsimulator::DepositCells::lengths)
      .def_rw("radii", &microsimulator::DepositCells::radii)
      .def_rw("channel_count", &microsimulator::DepositCells::channel_count)
      .def_rw("channels", &microsimulator::DepositCells::channels)
      .def("__len__", &microsimulator::DepositCells::size)
      .def("validate", &microsimulator::DepositCells::validate);

  nb::class_<microsimulator::BiomassDepositParameters>(module, "BiomassDepositParameters")
      .def(nb::init<>())
      .def_rw("averaging_radius", &microsimulator::BiomassDepositParameters::averaging_radius)
      .def("validate", &microsimulator::BiomassDepositParameters::validate);

  // The deposit's fields are read-only NumPy views of its own storage.
  using FloatView = nb::ndarray<nb::numpy, const float, nb::ndim<1>>;
  nb::class_<microsimulator::BiomassDeposit>(module, "BiomassDeposit")
      .def_prop_ro(
          "density",
          [](const microsimulator::BiomassDeposit& deposit) {
            return FloatView(deposit.density.data(), {deposit.density.size()}, nb::handle());
          },
          nb::rv_policy::reference_internal)
      .def_ro("channel_count", &microsimulator::BiomassDeposit::channel_count)
      .def_prop_ro(
          "channels",
          [](const microsimulator::BiomassDeposit& deposit) {
            return FloatView(deposit.channels.data(), {deposit.channels.size()}, nb::handle());
          },
          nb::rv_policy::reference_internal);

  nb::class_<microsimulator::ResolvedFlowParameters>(module, "ResolvedFlowParameters")
      .def(nb::init<>())
      .def_rw("mean_inlet_speed", &microsimulator::ResolvedFlowParameters::mean_inlet_speed)
      .def_rw("axis", &microsimulator::ResolvedFlowParameters::axis)
      .def_rw("relative_tolerance", &microsimulator::ResolvedFlowParameters::relative_tolerance)
      .def_rw("max_outer_iterations", &microsimulator::ResolvedFlowParameters::max_outer_iterations)
      .def_rw("inner_relative_tolerance",
              &microsimulator::ResolvedFlowParameters::inner_relative_tolerance)
      .def_rw("max_inner_iterations", &microsimulator::ResolvedFlowParameters::max_inner_iterations)
      .def_rw("viscosity", &microsimulator::ResolvedFlowParameters::viscosity)
      .def_rw("cells", &microsimulator::ResolvedFlowParameters::cells)
      .def("validate", &microsimulator::ResolvedFlowParameters::validate);

  nb::class_<microsimulator::ResolvedFlowReport>(module, "ResolvedFlowReport")
      .def_ro("outer_iterations", &microsimulator::ResolvedFlowReport::outer_iterations)
      .def_ro("inner_iterations", &microsimulator::ResolvedFlowReport::inner_iterations)
      .def_ro("relative_residual", &microsimulator::ResolvedFlowReport::relative_residual)
      .def_ro("momentum_relative_residual",
              &microsimulator::ResolvedFlowReport::momentum_relative_residual)
      .def_ro("divergence_rms", &microsimulator::ResolvedFlowReport::divergence_rms)
      .def_ro("mean_inlet_speed", &microsimulator::ResolvedFlowReport::mean_inlet_speed)
      .def_ro("max_speed", &microsimulator::ResolvedFlowReport::max_speed)
      .def_ro("min_gap_voxels", &microsimulator::ResolvedFlowReport::min_gap_voxels);

  nb::class_<microsimulator::ResolvedFlowResult>(module, "ResolvedFlowResult")
      .def_ro("field", &microsimulator::ResolvedFlowResult::field)
      .def_ro("pressure", &microsimulator::ResolvedFlowResult::pressure)
      .def_ro("report", &microsimulator::ResolvedFlowResult::report);

  nb::class_<microsimulator::SignalGridSpec>(module, "SignalGridSpec")
      .def(nb::init<>())
      .def_rw("signal_count", &microsimulator::SignalGridSpec::signal_count)
      .def_rw("shape", &microsimulator::SignalGridSpec::shape)
      .def_rw("origin", &microsimulator::SignalGridSpec::origin)
      .def_rw("spacing", &microsimulator::SignalGridSpec::spacing)
      .def_rw("diffusion", &microsimulator::SignalGridSpec::diffusion)
      .def_rw("advection", &microsimulator::SignalGridSpec::advection)
      .def_rw("reaction", &microsimulator::SignalGridSpec::reaction)
      .def_rw("obstacles", &microsimulator::SignalGridSpec::obstacles)
      .def_rw("wall_distance", &microsimulator::SignalGridSpec::wall_distance)
      .def_rw("velocity_field", &microsimulator::SignalGridSpec::velocity_field)
      .def_rw("integration", &microsimulator::SignalGridSpec::integration)
      .def_rw("advection_scheme", &microsimulator::SignalGridSpec::advection_scheme)
      .def_rw("solver", &microsimulator::SignalGridSpec::solver)
      .def_rw("x_lower", &microsimulator::SignalGridSpec::x_lower)
      .def_rw("x_upper", &microsimulator::SignalGridSpec::x_upper)
      .def_rw("y_lower", &microsimulator::SignalGridSpec::y_lower)
      .def_rw("y_upper", &microsimulator::SignalGridSpec::y_upper)
      .def_rw("z_lower", &microsimulator::SignalGridSpec::z_lower)
      .def_rw("z_upper", &microsimulator::SignalGridSpec::z_upper)
      .def_prop_ro("site_count", &microsimulator::SignalGridSpec::site_count)
      .def_prop_ro("level_count", &microsimulator::SignalGridSpec::level_count)
      .def_prop_ro("voxel_volume", &microsimulator::SignalGridSpec::voxel_volume)
      .def("validate", &microsimulator::SignalGridSpec::validate);

  nb::class_<microsimulator::SignalGridCheckpoint>(module, "_SignalGridCheckpoint")
      .def(nb::init<>())
      .def_rw("spec", &microsimulator::SignalGridCheckpoint::spec)
      .def_rw("levels", &microsimulator::SignalGridCheckpoint::levels)
      .def("validate", &microsimulator::SignalGridCheckpoint::validate);

  nb::class_<microsimulator::CellInit>(module, "CellInit")
      .def(nb::init<>())
      .def_rw("position", &microsimulator::CellInit::position)
      .def_rw("direction", &microsimulator::CellInit::direction)
      .def_rw("length", &microsimulator::CellInit::length)
      .def_rw("radius", &microsimulator::CellInit::radius)
      .def_rw("compression", &microsimulator::CellInit::compression)
      .def_rw("growth_rate", &microsimulator::CellInit::growth_rate)
      .def_rw("cell_type", &microsimulator::CellInit::cell_type)
      .def_rw("fixed", &microsimulator::CellInit::fixed)
      .def_rw("species", &microsimulator::CellInit::species)
      .def_rw("properties", &microsimulator::CellInit::properties);

  nb::class_<microsimulator::CellSnapshot>(module, "CellSnapshot")
      .def(nb::init<>())
      .def_rw("id", &microsimulator::CellSnapshot::id)
      .def_rw("slot", &microsimulator::CellSnapshot::slot)
      .def_rw("position", &microsimulator::CellSnapshot::position)
      .def_rw("direction", &microsimulator::CellSnapshot::direction)
      .def_rw("length", &microsimulator::CellSnapshot::length)
      .def_rw("radius", &microsimulator::CellSnapshot::radius)
      .def_rw("compression", &microsimulator::CellSnapshot::compression)
      .def_rw("growth_rate", &microsimulator::CellSnapshot::growth_rate)
      .def_rw("cell_type", &microsimulator::CellSnapshot::cell_type)
      .def_rw("fixed", &microsimulator::CellSnapshot::fixed)
      .def_rw("species", &microsimulator::CellSnapshot::species)
      .def_rw("properties", &microsimulator::CellSnapshot::properties);

  nb::class_<microsimulator::LinkClock>(module, "LinkClock")
      .def_ro("hazard", &microsimulator::LinkClock::hazard)
      .def_ro("threshold", &microsimulator::LinkClock::threshold)
      .def_ro("events", &microsimulator::LinkClock::events);

  nb::class_<microsimulator::Link>(module, "Link")
      .def(nb::init<>())
      .def_rw("cell", &microsimulator::Link::cell)
      .def_rw("pole", &microsimulator::Link::pole)
      .def_prop_rw(
          "point", [](microsimulator::Link& link) -> microsimulator::Vec3& { return link.point; },
          [](microsimulator::Link& link, microsimulator::Vec3 point) {
            link.point = point;
            link.point_residual = {};
          },
          nb::rv_policy::reference_internal)
      .def_ro("point_residual", &microsimulator::Link::point_residual)
      .def_rw("count", &microsimulator::Link::count)
      .def_rw("surface", &microsimulator::Link::surface)
      .def_rw("face", &microsimulator::Link::face)
      .def_ro("binding", &microsimulator::Link::binding)
      .def_ro("release", &microsimulator::Link::release)
      .def_rw("tension", &microsimulator::Link::tension);

  nb::class_<microsimulator::Adhesion>(module, "Adhesion")
      .def(
          "__init__",
          [](microsimulator::Adhesion* self, float strength, float stiffness, float reach,
             float binding_rate, float unbinding_rate, float force_scale, std::uint32_t sites,
             std::uint64_t seed) {
            new (self) microsimulator::Adhesion{.strength = strength,
                                                .stiffness = stiffness,
                                                .reach = reach,
                                                .binding_rate = binding_rate,
                                                .unbinding_rate = unbinding_rate,
                                                .force_scale = force_scale,
                                                .sites = sites,
                                                .seed = seed};
          },
          "strength"_a = 0.0F, "stiffness"_a = 100.0F, "reach"_a = 0.05F, "binding_rate"_a = 0.0F,
          "unbinding_rate"_a = 0.0F, "force_scale"_a = 0.0F, "sites"_a = 1, "seed"_a = 0)
      .def_rw("strength", &microsimulator::Adhesion::strength)
      .def_rw("stiffness", &microsimulator::Adhesion::stiffness)
      .def_rw("reach", &microsimulator::Adhesion::reach)
      .def_rw("binding_rate", &microsimulator::Adhesion::binding_rate)
      .def_rw("unbinding_rate", &microsimulator::Adhesion::unbinding_rate)
      .def_rw("force_scale", &microsimulator::Adhesion::force_scale)
      .def_rw("sites", &microsimulator::Adhesion::sites)
      .def_rw("seed", &microsimulator::Adhesion::seed);

  nb::class_<microsimulator::LineageEntry>(module, "_LineageEntry")
      .def(nb::init<>())
      .def_rw("child", &microsimulator::LineageEntry::child)
      .def_rw("parent", &microsimulator::LineageEntry::parent);

  nb::class_<microsimulator::WorldStateCheckpoint>(module, "_WorldStateCheckpoint")
      .def(nb::init<>())
      .def_rw("species_count", &microsimulator::WorldStateCheckpoint::species_count)
      .def_rw("property_count", &microsimulator::WorldStateCheckpoint::property_count)
      .def_rw("next_id", &microsimulator::WorldStateCheckpoint::next_id)
      .def_rw("cells", &microsimulator::WorldStateCheckpoint::cells)
      .def_rw("lineage", &microsimulator::WorldStateCheckpoint::lineage)
      .def_rw("links", &microsimulator::WorldStateCheckpoint::links)
      .def("validate", &microsimulator::WorldStateCheckpoint::validate);

  nb::class_<microsimulator::RateInstruction>(module, "RateInstruction")
      .def(nb::init<>())
      .def_rw("operation", &microsimulator::RateInstruction::operation)
      .def_rw("first", &microsimulator::RateInstruction::first)
      .def_rw("second", &microsimulator::RateInstruction::second)
      .def_rw("third", &microsimulator::RateInstruction::third)
      .def_rw("value", &microsimulator::RateInstruction::value);

  nb::class_<microsimulator::SpeciesRatePlan>(module, "SpeciesRatePlan")
      .def(nb::init<std::size_t, std::vector<microsimulator::RateInstruction>,
                    std::vector<std::uint32_t>>(),
           "species_count"_a, "instructions"_a, "outputs"_a)
      .def_static("zero", &microsimulator::SpeciesRatePlan::zero, "species_count"_a)
      .def_prop_ro("species_count", &microsimulator::SpeciesRatePlan::species_count)
      .def_prop_ro("instructions",
                   [](const microsimulator::SpeciesRatePlan& plan) {
                     return std::vector<microsimulator::RateInstruction>(
                         plan.instructions().begin(), plan.instructions().end());
                   })
      .def_prop_ro("outputs",
                   [](const microsimulator::SpeciesRatePlan& plan) {
                     return std::vector<std::uint32_t>(plan.outputs().begin(),
                                                       plan.outputs().end());
                   })
      .def("validate", &microsimulator::SpeciesRatePlan::validate);

  nb::class_<microsimulator::CoupledRatePlan>(module, "CoupledRatePlan")
      .def(nb::init<std::size_t, std::size_t, std::vector<microsimulator::RateInstruction>,
                    std::vector<std::uint32_t>, std::vector<std::uint32_t>>(),
           "species_count"_a, "signal_count"_a, "instructions"_a, "species_outputs"_a,
           "signal_outputs"_a)
      .def_prop_ro("species_count", &microsimulator::CoupledRatePlan::species_count)
      .def_prop_ro("signal_count", &microsimulator::CoupledRatePlan::signal_count)
      .def_prop_ro("instructions",
                   [](const microsimulator::CoupledRatePlan& plan) {
                     return std::vector<microsimulator::RateInstruction>(
                         plan.instructions().begin(), plan.instructions().end());
                   })
      .def_prop_ro("species_outputs",
                   [](const microsimulator::CoupledRatePlan& plan) {
                     return std::vector<std::uint32_t>(plan.species_outputs().begin(),
                                                       plan.species_outputs().end());
                   })
      .def_prop_ro("signal_outputs",
                   [](const microsimulator::CoupledRatePlan& plan) {
                     return std::vector<std::uint32_t>(plan.signal_outputs().begin(),
                                                       plan.signal_outputs().end());
                   })
      .def("validate", &microsimulator::CoupledRatePlan::validate);

  nb::class_<microsimulator::ContactParameters>(module, "ContactParameters")
      .def(nb::init<>())
      .def_rw("activation_margin", &microsimulator::ContactParameters::activation_margin)
      .def_rw("parallel_sine_threshold",
              &microsimulator::ContactParameters::parallel_sine_threshold)
      .def_rw("degeneracy_epsilon", &microsimulator::ContactParameters::degeneracy_epsilon);

  nb::class_<microsimulator::CellContact>(module, "CellContact")
      .def_ro("first_id", &microsimulator::CellContact::first_id)
      .def_ro("second_id", &microsimulator::CellContact::second_id)
      .def_ro("first_slot", &microsimulator::CellContact::first_slot)
      .def_ro("second_slot", &microsimulator::CellContact::second_slot)
      .def_ro("ordinal", &microsimulator::CellContact::ordinal)
      .def_ro("point_on_first", &microsimulator::CellContact::point_on_first)
      .def_ro("normal", &microsimulator::CellContact::normal)
      .def_ro("signed_separation", &microsimulator::CellContact::signed_separation)
      .def_ro("weight", &microsimulator::CellContact::weight);

  nb::class_<microsimulator::ContactGraph>(module, "ContactGraph")
      .def_prop_ro("cell_count", &microsimulator::ContactGraph::cell_count)
      .def_prop_ro("empty", &microsimulator::ContactGraph::empty)
      .def_prop_ro("contacts",
                   [](const microsimulator::ContactGraph& graph) {
                     return std::vector<microsimulator::CellContact>(graph.contacts().begin(),
                                                                     graph.contacts().end());
                   })
      .def("__len__", &microsimulator::ContactGraph::size)
      .def(
          "incident_contact_indices",
          [](const microsimulator::ContactGraph& graph, microsimulator::Slot slot) {
            const auto indices = graph.incident_contact_indices(slot);
            return std::vector<std::size_t>(indices.begin(), indices.end());
          },
          "slot"_a)
      .def(
          "neighbor_ids",
          [](const microsimulator::ContactGraph& graph, microsimulator::Slot slot) {
            const auto ids = graph.neighbor_ids(slot);
            return std::vector<microsimulator::CellId>(ids.begin(), ids.end());
          },
          "slot"_a);

  // A wall is stated in one call, with a point or a center as three numbers.
  using Triple = std::array<float, 3>;
  const auto vec3 = [](const Triple& value) {
    return microsimulator::Vec3{value[0], value[1], value[2]};
  };
  using Region = microsimulator::ConstraintRegion;

  nb::class_<microsimulator::PlaneConstraintInit>(module, "PlaneConstraintInit")
      .def(
          "__init__",
          [vec3](microsimulator::PlaneConstraintInit* self, const Triple& point,
                 const Triple& inward_normal, float coefficient) {
            new (self) microsimulator::PlaneConstraintInit{.point = vec3(point),
                                                           .inward_normal = vec3(inward_normal),
                                                           .coefficient = coefficient};
          },
          "point"_a = Triple{0.0F, 0.0F, 0.0F}, "inward_normal"_a = Triple{0.0F, 1.0F, 0.0F},
          "coefficient"_a = 1.0F)
      .def_rw("point", &microsimulator::PlaneConstraintInit::point)
      .def_rw("inward_normal", &microsimulator::PlaneConstraintInit::inward_normal)
      .def_rw("coefficient", &microsimulator::PlaneConstraintInit::coefficient);

  nb::class_<microsimulator::SphereConstraintInit>(module, "SphereConstraintInit")
      .def(
          "__init__",
          [vec3](microsimulator::SphereConstraintInit* self, const Triple& center, float radius,
                 float coefficient, Region allowed_region) {
            new (self) microsimulator::SphereConstraintInit{.center = vec3(center),
                                                            .radius = radius,
                                                            .coefficient = coefficient,
                                                            .allowed_region = allowed_region};
          },
          "center"_a = Triple{0.0F, 0.0F, 0.0F}, "radius"_a = 1.0F, "coefficient"_a = 1.0F,
          "allowed_region"_a = Region::outside)
      .def_rw("center", &microsimulator::SphereConstraintInit::center)
      .def_rw("radius", &microsimulator::SphereConstraintInit::radius)
      .def_rw("coefficient", &microsimulator::SphereConstraintInit::coefficient)
      .def_rw("allowed_region", &microsimulator::SphereConstraintInit::allowed_region);

  nb::class_<microsimulator::BoxConstraintInit>(module, "BoxConstraintInit")
      .def(
          "__init__",
          [vec3](microsimulator::BoxConstraintInit* self, const Triple& center,
                 const Triple& half_extents, float coefficient, Region allowed_region) {
            new (self) microsimulator::BoxConstraintInit{.center = vec3(center),
                                                         .half_extents = vec3(half_extents),
                                                         .coefficient = coefficient,
                                                         .allowed_region = allowed_region};
          },
          "center"_a = Triple{0.0F, 0.0F, 0.0F}, "half_extents"_a = Triple{1.0F, 1.0F, 1.0F},
          "coefficient"_a = 1.0F, "allowed_region"_a = Region::outside)
      .def_rw("center", &microsimulator::BoxConstraintInit::center)
      .def_rw("half_extents", &microsimulator::BoxConstraintInit::half_extents)
      .def_rw("coefficient", &microsimulator::BoxConstraintInit::coefficient)
      .def_rw("allowed_region", &microsimulator::BoxConstraintInit::allowed_region);

  nb::class_<microsimulator::CylinderConstraintInit>(module, "CylinderConstraintInit")
      .def(
          "__init__",
          [vec3](microsimulator::CylinderConstraintInit* self, const Triple& center, float radius,
                 float half_height, float coefficient, Region allowed_region) {
            new (self) microsimulator::CylinderConstraintInit{.center = vec3(center),
                                                              .radius = radius,
                                                              .half_height = half_height,
                                                              .coefficient = coefficient,
                                                              .allowed_region = allowed_region};
          },
          "center"_a = Triple{0.0F, 0.0F, 0.0F}, "radius"_a = 1.0F, "half_height"_a = 1.0F,
          "coefficient"_a = 1.0F, "allowed_region"_a = Region::outside)
      .def_rw("center", &microsimulator::CylinderConstraintInit::center)
      .def_rw("radius", &microsimulator::CylinderConstraintInit::radius)
      .def_rw("half_height", &microsimulator::CylinderConstraintInit::half_height)
      .def_rw("coefficient", &microsimulator::CylinderConstraintInit::coefficient)
      .def_rw("allowed_region", &microsimulator::CylinderConstraintInit::allowed_region);

  nb::class_<microsimulator::PlaneConstraint>(module, "_PlaneConstraint")
      .def(nb::init<>())
      .def_rw("id", &microsimulator::PlaneConstraint::id)
      .def_rw("point", &microsimulator::PlaneConstraint::point)
      .def_rw("inward_normal", &microsimulator::PlaneConstraint::inward_normal)
      .def_rw("coefficient", &microsimulator::PlaneConstraint::coefficient);

  nb::class_<microsimulator::SphereConstraint>(module, "_SphereConstraint")
      .def(nb::init<>())
      .def_rw("id", &microsimulator::SphereConstraint::id)
      .def_rw("center", &microsimulator::SphereConstraint::center)
      .def_rw("radius", &microsimulator::SphereConstraint::radius)
      .def_rw("coefficient", &microsimulator::SphereConstraint::coefficient)
      .def_rw("allowed_region", &microsimulator::SphereConstraint::allowed_region);

  nb::class_<microsimulator::BoxConstraint>(module, "_BoxConstraint")
      .def(nb::init<>())
      .def_rw("id", &microsimulator::BoxConstraint::id)
      .def_rw("center", &microsimulator::BoxConstraint::center)
      .def_rw("half_extents", &microsimulator::BoxConstraint::half_extents)
      .def_rw("coefficient", &microsimulator::BoxConstraint::coefficient)
      .def_rw("allowed_region", &microsimulator::BoxConstraint::allowed_region);

  nb::class_<microsimulator::CylinderConstraint>(module, "_CylinderConstraint")
      .def(nb::init<>())
      .def_rw("id", &microsimulator::CylinderConstraint::id)
      .def_rw("center", &microsimulator::CylinderConstraint::center)
      .def_rw("radius", &microsimulator::CylinderConstraint::radius)
      .def_rw("half_height", &microsimulator::CylinderConstraint::half_height)
      .def_rw("coefficient", &microsimulator::CylinderConstraint::coefficient)
      .def_rw("allowed_region", &microsimulator::CylinderConstraint::allowed_region);

  nb::class_<microsimulator::ConstraintSetCheckpoint>(module, "_ConstraintSetCheckpoint")
      .def(nb::init<>())
      .def_rw("next_id", &microsimulator::ConstraintSetCheckpoint::next_id)
      .def_rw("planes", &microsimulator::ConstraintSetCheckpoint::planes)
      .def_rw("spheres", &microsimulator::ConstraintSetCheckpoint::spheres)
      .def_rw("boxes", &microsimulator::ConstraintSetCheckpoint::boxes)
      .def_rw("cylinders", &microsimulator::ConstraintSetCheckpoint::cylinders)
      .def("validate", &microsimulator::ConstraintSetCheckpoint::validate);

  nb::class_<microsimulator::SimulationCheckpoint>(module, "_SimulationCheckpoint")
      .def(nb::init<>())
      .def_rw("schema_version", &microsimulator::SimulationCheckpoint::schema_version)
      .def_rw("time", &microsimulator::SimulationCheckpoint::time)
      .def_rw("world", &microsimulator::SimulationCheckpoint::world)
      .def_rw("constraints", &microsimulator::SimulationCheckpoint::constraints)
      .def_rw("species_rate_plan", &microsimulator::SimulationCheckpoint::species_rate_plan)
      .def_rw("signal_grid", &microsimulator::SimulationCheckpoint::signal_grid)
      .def_rw("coupled_rate_plan", &microsimulator::SimulationCheckpoint::coupled_rate_plan)
      .def("validate", &microsimulator::SimulationCheckpoint::validate);

  nb::class_<microsimulator::ConstraintContactParameters>(module, "ConstraintContactParameters")
      .def(nb::init<>())
      .def_rw("activation_margin", &microsimulator::ConstraintContactParameters::activation_margin)
      .def_rw("degeneracy_epsilon",
              &microsimulator::ConstraintContactParameters::degeneracy_epsilon);

  nb::class_<microsimulator::ExternalContact>(module, "ExternalContact")
      .def_ro("cell_id", &microsimulator::ExternalContact::cell_id)
      .def_ro("cell_slot", &microsimulator::ExternalContact::cell_slot)
      .def_ro("constraint_id", &microsimulator::ExternalContact::constraint_id)
      .def_ro("constraint_kind", &microsimulator::ExternalContact::constraint_kind)
      .def_ro("location", &microsimulator::ExternalContact::location)
      .def_prop_ro("endpoint",
                   [](const microsimulator::ExternalContact& contact) { return contact.location; })
      .def_ro("point_on_cell", &microsimulator::ExternalContact::point_on_cell)
      .def_ro("normal", &microsimulator::ExternalContact::normal)
      .def_ro("signed_separation", &microsimulator::ExternalContact::signed_separation)
      .def_ro("weight", &microsimulator::ExternalContact::weight);

  nb::class_<microsimulator::ExternalContactGraph>(module, "ExternalContactGraph")
      .def_prop_ro("cell_count", &microsimulator::ExternalContactGraph::cell_count)
      .def_prop_ro("empty", &microsimulator::ExternalContactGraph::empty)
      .def_prop_ro("contacts",
                   [](const microsimulator::ExternalContactGraph& graph) {
                     return std::vector<microsimulator::ExternalContact>(graph.contacts().begin(),
                                                                         graph.contacts().end());
                   })
      .def("__len__", &microsimulator::ExternalContactGraph::size)
      .def(
          "incident_contact_indices",
          [](const microsimulator::ExternalContactGraph& graph, microsimulator::Slot slot) {
            const auto indices = graph.incident_contact_indices(slot);
            return std::vector<std::size_t>(indices.begin(), indices.end());
          },
          "slot"_a);

  nb::class_<microsimulator::FlowDriftParameters>(module, "FlowDriftParameters")
      .def(nb::init<>())
      .def_rw("max_rotation_radians", &microsimulator::FlowDriftParameters::max_rotation_radians);

  nb::class_<microsimulator::GrowthLoadResponse>(module, "GrowthLoadResponse")
      .def(nb::init<>())
      .def_rw("law", &microsimulator::GrowthLoadResponse::law)
      .def_rw("sensitivity", &microsimulator::GrowthLoadResponse::sensitivity)
      .def_rw("free_load", &microsimulator::GrowthLoadResponse::free_load)
      .def_rw("stall_load", &microsimulator::GrowthLoadResponse::stall_load)
      .def("factor", [](const microsimulator::GrowthLoadResponse& response, float load) {
        microsimulator::validate_growth_load_response(response);
        return microsimulator::growth_load_factor(response, load);
      });

  nb::class_<microsimulator::ContactDynamicsParameters>(module, "ContactDynamicsParameters")
      .def(nb::init<>())
      .def_rw("roof_modulus", &microsimulator::ContactDynamicsParameters::roof_modulus)
      .def_rw("roof_poisson_ratio", &microsimulator::ContactDynamicsParameters::roof_poisson_ratio)
      .def_rw("roof_footprint", &microsimulator::ContactDynamicsParameters::roof_footprint)
      .def_rw("roof_friction", &microsimulator::ContactDynamicsParameters::roof_friction)
      .def_rw("pair_resistance", &microsimulator::ContactDynamicsParameters::pair_resistance)
      .def_rw("surface_friction", &microsimulator::ContactDynamicsParameters::surface_friction)
      .def_rw("viscosity", &microsimulator::ContactDynamicsParameters::viscosity)
      .def_rw("crowding", &microsimulator::ContactDynamicsParameters::crowding)
      .def_rw("contact_stiffness", &microsimulator::ContactDynamicsParameters::contact_stiffness)
      .def_rw("wall_stiffness", &microsimulator::ContactDynamicsParameters::wall_stiffness)
      .def_rw("overlap_tolerance", &microsimulator::ContactDynamicsParameters::overlap_tolerance)
      .def_rw("candidate_margin", &microsimulator::ContactDynamicsParameters::candidate_margin)
      .def_rw("max_overlap_recovery",
              &microsimulator::ContactDynamicsParameters::max_overlap_recovery)
      .def_rw("max_growth_fraction",
              &microsimulator::ContactDynamicsParameters::max_growth_fraction)
      .def_rw("max_iterations", &microsimulator::ContactDynamicsParameters::max_iterations)
      .def_rw("max_refinements", &microsimulator::ContactDynamicsParameters::max_refinements)
      .def_rw("max_step_halvings", &microsimulator::ContactDynamicsParameters::max_step_halvings)
      .def_rw("growth", &microsimulator::ContactDynamicsParameters::growth)
      .def_rw("adhesion", &microsimulator::ContactDynamicsParameters::adhesion)
      .def_rw("axial_stiffness", &microsimulator::ContactDynamicsParameters::axial_stiffness);

  nb::class_<microsimulator::ContactDynamicsReport>(module, "ContactDynamicsReport")
      .def_ro("substeps", &microsimulator::ContactDynamicsReport::substeps)
      .def_ro("halvings", &microsimulator::ContactDynamicsReport::halvings)
      .def_ro("refinements", &microsimulator::ContactDynamicsReport::refinements)
      .def_ro("iterations", &microsimulator::ContactDynamicsReport::iterations)
      .def_ro("max_rows", &microsimulator::ContactDynamicsReport::max_rows)
      .def_ro("max_overlap", &microsimulator::ContactDynamicsReport::max_overlap);

  nb::class_<microsimulator::ContactDynamicsResult>(module, "ContactDynamicsResult")
      .def_ro("report", &microsimulator::ContactDynamicsResult::report)
      .def_ro("center_velocities", &microsimulator::ContactDynamicsResult::center_velocities)
      .def_ro("hydrodynamic_forces", &microsimulator::ContactDynamicsResult::hydrodynamic_forces)
      .def_ro("fluid_drags", &microsimulator::ContactDynamicsResult::fluid_drags)
      .def_ro("axial_loads", &microsimulator::ContactDynamicsResult::axial_loads)
      .def_ro("rest_length_increments",
              &microsimulator::ContactDynamicsResult::rest_length_increments)
      .def_ro("roof_displacements", &microsimulator::ContactDynamicsResult::roof_displacements)
      .def_ro("roof_forces", &microsimulator::ContactDynamicsResult::roof_forces)
      .def_ro("length_increments", &microsimulator::ContactDynamicsResult::length_increments)
      .def_ro("link_tensions", &microsimulator::ContactDynamicsResult::link_tensions);

  nb::class_<microsimulator::Simulation>(module, "Simulation")
      .def(
          "__init__",
          [](microsimulator::Simulation* simulation, microsimulator::BackendKind backend,
             std::size_t reserved_capacity, std::size_t species_count, std::uint32_t device_index,
             std::size_t property_count) {
            new (simulation) microsimulator::Simulation({
                .backend = {.kind = backend, .device_index = device_index},
                .reserved_capacity = reserved_capacity,
                .species_count = species_count,
                .property_count = property_count,
            });
          },
          "backend"_a = microsimulator::BackendKind::cpu, "reserved_capacity"_a = 0,
          "species_count"_a = 0, "device_index"_a = 0, "property_count"_a = 0)
      .def(
          "__init__",
          [](microsimulator::Simulation* simulation, microsimulator::BackendKind backend,
             const microsimulator::SimulationCheckpoint& checkpoint, std::uint32_t device_index) {
            new (simulation) microsimulator::Simulation(
                checkpoint, {.kind = backend, .device_index = device_index});
          },
          "backend"_a, "checkpoint"_a, "device_index"_a = 0)
      .def_prop_ro("backend_info",
                   microsimulator::python::exclusive(&microsimulator::Simulation::backend_info))
      .def("supports", microsimulator::python::exclusive(&microsimulator::Simulation::supports),
           "feature"_a)
      .def_prop_ro("time", microsimulator::python::exclusive(&microsimulator::Simulation::time))
      .def_prop_ro("cell_count",
                   microsimulator::python::exclusive(&microsimulator::Simulation::cell_count))
      .def_prop_ro("species_count",
                   microsimulator::python::exclusive(&microsimulator::Simulation::species_count))
      .def_prop_ro("signal_count",
                   microsimulator::python::exclusive(&microsimulator::Simulation::signal_count))
      .def_prop_ro("has_signal_grid",
                   microsimulator::python::exclusive(&microsimulator::Simulation::has_signal_grid))
      .def_prop_ro(
          "last_signal_solve_report",
          microsimulator::python::exclusive(&microsimulator::Simulation::last_signal_solve_report))
      .def_prop_ro("has_coupled_rate_plan", microsimulator::python::exclusive(
                                                &microsimulator::Simulation::has_coupled_rate_plan))
      .def("add_cell", microsimulator::python::exclusive(&microsimulator::Simulation::add_cell),
           "cell"_a)
      .def("remove_cell",
           microsimulator::python::exclusive(&microsimulator::Simulation::remove_cell), "id"_a)
      .def("apply_flow_drift",
           microsimulator::python::released(&microsimulator::Simulation::apply_flow_drift), "dt"_a,
           "parameters"_a = microsimulator::FlowDriftParameters{})
      .def("add_plane_constraint",
           microsimulator::python::exclusive(&microsimulator::Simulation::add_plane_constraint),
           "plane"_a)
      .def("add_sphere_constraint",
           microsimulator::python::exclusive(&microsimulator::Simulation::add_sphere_constraint),
           "sphere"_a)
      .def("add_box_constraint",
           microsimulator::python::exclusive(&microsimulator::Simulation::add_box_constraint),
           "box"_a)
      .def("add_cylinder_constraint",
           microsimulator::python::exclusive(&microsimulator::Simulation::add_cylinder_constraint),
           "cylinder"_a)
      .def("set_cell_geometry",
           microsimulator::python::exclusive(&microsimulator::Simulation::set_cell_geometry),
           "id"_a, "position"_a, "direction"_a, "length"_a)
      .def("set_cell_attributes",
           microsimulator::python::exclusive(&microsimulator::Simulation::set_cell_attributes),
           "id"_a, "growth_rate"_a, "cell_type"_a)
      .def("set_cell_fixed",
           microsimulator::python::exclusive(&microsimulator::Simulation::set_cell_fixed), "id"_a,
           "fixed"_a)
      .def(
          "set_species",
          [](microsimulator::Simulation& simulation, microsimulator::CellId id,
             const std::vector<float>& levels) {
            microsimulator::python::BusyObjects::require_idle(&simulation);
            simulation.set_species(id, levels);
          },
          "id"_a, "levels"_a)
      .def("set_species_rate_plan",
           microsimulator::python::exclusive(&microsimulator::Simulation::set_species_rate_plan),
           "plan"_a)
      .def("set_coupled_rate_plan",
           microsimulator::python::exclusive(&microsimulator::Simulation::set_coupled_rate_plan),
           "plan"_a)
      .def("clear_coupled_rate_plan",
           microsimulator::python::exclusive(&microsimulator::Simulation::clear_coupled_rate_plan))
      .def("configure_signal_grid",
           microsimulator::python::exclusive(&microsimulator::Simulation::configure_signal_grid),
           "spec"_a, "levels"_a = std::vector<float>{})
      .def(
          "set_signal_levels",
          [](microsimulator::Simulation& simulation, const std::vector<float>& levels) {
            microsimulator::python::BusyObjects::require_idle(&simulation);
            simulation.set_signal_levels(levels);
          },
          "levels"_a)
      .def("set_velocity_field",
           microsimulator::python::exclusive(&microsimulator::Simulation::set_velocity_field),
           "field"_a.none())
      .def("set_signal_reaction",
           microsimulator::python::exclusive(&microsimulator::Simulation::set_signal_reaction),
           "reaction"_a.none())
      .def(
          "set_signal_boundary_values",
          [](microsimulator::Simulation& simulation, microsimulator::GridFace face,
             const std::vector<float>& values) {
            microsimulator::python::BusyObjects::require_idle(&simulation);
            simulation.set_signal_boundary_values(face, values);
          },
          "face"_a, "values"_a)
      .def(
          "set_signal_boundary_patch_values",
          [](microsimulator::Simulation& simulation, microsimulator::GridFace face,
             std::size_t patch, const std::vector<float>& values) {
            microsimulator::python::BusyObjects::require_idle(&simulation);
            simulation.set_signal_boundary_patch_values(face, patch, values);
          },
          "face"_a, "patch"_a, "values"_a)
      .def("divide", microsimulator::python::exclusive(&microsimulator::Simulation::divide),
           "parent_id"_a, "first_fraction"_a)
      .def("divide_equal",
           microsimulator::python::exclusive(&microsimulator::Simulation::divide_equal),
           "parent_id"_a)
      .def(
          "step",
          microsimulator::python::released(static_cast<void (microsimulator::Simulation::*)(float)>(
              &microsimulator::Simulation::step)),
          "dt"_a)
      .def("step",
           microsimulator::python::released(
               static_cast<microsimulator::ContactDynamicsResult (microsimulator::Simulation::*)(
                   float, const microsimulator::ContactDynamicsParameters&,
                   const microsimulator::ContactParameters&,
                   const microsimulator::ConstraintContactParameters&)>(
                   &microsimulator::Simulation::step)),
           "dt"_a, "dynamics_parameters"_a,
           "contact_parameters"_a = microsimulator::ContactParameters{},
           "constraint_parameters"_a = microsimulator::ConstraintContactParameters{})
      .def("find_cell_contacts",
           microsimulator::python::released(&microsimulator::Simulation::find_cell_contacts),
           "parameters"_a = microsimulator::ContactParameters{})
      .def("find_external_contacts",
           microsimulator::python::released(&microsimulator::Simulation::find_external_contacts),
           "parameters"_a = microsimulator::ConstraintContactParameters{})
      .def(
          "solve_depth_averaged_flow",
          [](microsimulator::Simulation& simulation, const microsimulator::SignalGridSpec& spec,
             const std::vector<float>& mobility,
             const microsimulator::DepthAveragedFlowParameters& parameters) {
            const microsimulator::python::ReleasedCall call(&simulation);
            return simulation.solve_depth_averaged_flow(spec, mobility, parameters);
          },
          "spec"_a, "mobility"_a = std::vector<float>{},
          "parameters"_a = microsimulator::DepthAveragedFlowParameters{})
      .def(
          "deposit_biomass",
          [](microsimulator::Simulation& simulation, const microsimulator::SignalGridSpec& spec,
             const microsimulator::DepositCells& cells,
             const microsimulator::BiomassDepositParameters& parameters) {
            const microsimulator::python::ReleasedCall call(&simulation);
            return simulation.deposit_biomass(spec, cells, parameters);
          },
          "spec"_a, "cells"_a, "parameters"_a = microsimulator::BiomassDepositParameters{})
      .def(
          "solve_resolved_flow",
          [](microsimulator::Simulation& simulation, const microsimulator::SignalGridSpec& spec,
             const std::vector<float>& drag,
             const microsimulator::ResolvedFlowParameters& parameters) {
            const microsimulator::python::ReleasedCall call(&simulation);
            return simulation.solve_resolved_flow(spec, drag, parameters);
          },
          "spec"_a, "drag"_a = std::vector<float>{},
          "parameters"_a = microsimulator::ResolvedFlowParameters{})
      .def(
          "solve_depth_averaged_port_flow",
          [](microsimulator::Simulation& simulation, const microsimulator::SignalGridSpec& spec,
             const std::vector<microsimulator::FlowPort>& ports, const std::vector<float>& mobility,
             const microsimulator::DepthAveragedPortFlowParameters& parameters) {
            const microsimulator::python::ReleasedCall call(&simulation);
            return simulation.solve_depth_averaged_port_flow(spec, ports, mobility, parameters);
          },
          "spec"_a, "ports"_a, "mobility"_a = std::vector<float>{},
          "parameters"_a = microsimulator::DepthAveragedPortFlowParameters{})
      .def(
          "solve_resolved_port_flow",
          [](microsimulator::Simulation& simulation, const microsimulator::SignalGridSpec& spec,
             const std::vector<microsimulator::FlowPort>& ports, const std::vector<float>& drag,
             const microsimulator::ResolvedPortFlowParameters& parameters) {
            const microsimulator::python::ReleasedCall call(&simulation);
            return simulation.solve_resolved_port_flow(spec, ports, drag, parameters);
          },
          "spec"_a, "ports"_a, "drag"_a = std::vector<float>{},
          "parameters"_a = microsimulator::ResolvedPortFlowParameters{})
      .def(
          "advance_inertial_flow",
          [](microsimulator::Simulation& simulation, const microsimulator::SignalGridSpec& spec,
             const std::vector<microsimulator::FlowPort>& ports,
             const microsimulator::FlowState& state,
             const microsimulator::InertialFlowParameters& parameters,
             const std::vector<float>& drag) {
            const microsimulator::python::ReleasedCall call(&simulation);
            return simulation.advance_inertial_flow(spec, ports, drag, state, parameters);
          },
          "spec"_a, "ports"_a, "state"_a, "parameters"_a, "drag"_a = std::vector<float>{})
      .def(
          "wall_shear_stress",
          [](microsimulator::Simulation& simulation, const microsimulator::SignalGridSpec& spec,
             float viscosity) {
            const microsimulator::python::ReleasedCall call(&simulation);
            return simulation.wall_shear_stress(spec, viscosity);
          },
          "spec"_a, "viscosity"_a = 1.0F)
      .def("cell", microsimulator::python::exclusive(&microsimulator::Simulation::cell), "id"_a)
      .def("cells", microsimulator::python::exclusive(&microsimulator::Simulation::cells))
      .def("links", microsimulator::python::exclusive(&microsimulator::Simulation::links))
      .def("set_links", microsimulator::python::exclusive(&microsimulator::Simulation::set_links),
           "links"_a)
      .def("lineage_parent",
           microsimulator::python::exclusive(&microsimulator::Simulation::lineage_parent), "id"_a)
      .def_prop_ro("signal_levels",
                   microsimulator::python::exclusive(&microsimulator::Simulation::signal_levels))
      .def("sample_signals",
           microsimulator::python::exclusive(&microsimulator::Simulation::sample_signals),
           "position"_a)
      .def("_checkpoint",
           microsimulator::python::exclusive(&microsimulator::Simulation::checkpoint))
      .def("validate", microsimulator::python::exclusive(&microsimulator::Simulation::validate));

  bind_serialization(module);
  bind_model(module);
  bind_session(module);
  bind_design(module);
  bind_masks(module);
  bind_replay(module);
  bind_analysis(module);
  bind_sbml(module);
}
