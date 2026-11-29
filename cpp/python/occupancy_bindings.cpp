#include <nanobind/nanobind.h>
#include <nanobind/ndarray.h>
#include <nanobind/operators.h>
#include <nanobind/stl/array.h>
#include <nanobind/stl/optional.h>
#include <nanobind/stl/pair.h>
#include <nanobind/stl/string.h>
#include <nanobind/stl/vector.h>

#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "microsimulator/occupancy.hpp"
#include "native_call.hpp"

namespace nb = nanobind;
using namespace nb::literals;

namespace {

namespace ms = microsimulator;
using ms::python::BusyObjects;
using ms::python::ReleasedCall;

using Doubles = nb::ndarray<const double, nb::c_contig, nb::device::cpu>;

// The values as a float64 array, whatever sequence or array holds them.
[[nodiscard]] Doubles doubles(nb::handle values) {
  const auto asarray = nb::module_::import_("numpy").attr("asarray");
  return nb::cast<Doubles>(asarray(values, "dtype"_a = "float64", "order"_a = "C"));
}

// Narrows float64 values to the solver's float32, refusing any that float32
// cannot hold: one that is not finite, or one that is not zero and rounds
// to it.
[[nodiscard]] std::vector<float> narrowed(const Doubles& values, const std::string& name) {
  std::vector<float> result(values.size());
  for (std::size_t index = 0; index < result.size(); ++index) {
    const double value = values.data()[index];
    const auto narrow = static_cast<float>(value);
    if (!std::isfinite(narrow) || (value != 0.0 && narrow == 0.0F)) {
      throw std::invalid_argument(name + " must be finite and representable in float32");
    }
    result[index] = narrow;
  }
  return result;
}

[[nodiscard]] std::vector<float> vector_of(nb::handle values, const std::string& name,
                                           std::optional<std::size_t> count = std::nullopt) {
  const auto held = doubles(values);
  if (held.ndim() != 1 || (count.has_value() && held.size() != *count)) {
    throw std::invalid_argument(name + " must be a vector with matching size");
  }
  return narrowed(held, name);
}

// A new float32 NumPy vector holding a copy of the values.
[[nodiscard]] nb::object array_of(const std::vector<float>& values) {
  auto* data = new float[std::max<std::size_t>(values.size(), 1)];
  std::memcpy(data, values.data(), values.size() * sizeof(float));
  const nb::capsule owner(data, [](void* held) noexcept { delete[] static_cast<float*>(held); });
  const std::size_t shape[1] = {values.size()};
  return nb::cast(nb::ndarray<nb::numpy, float>(data, 1, shape, owner));
}

// A count or index given as an integer, and not as a Boolean.
[[nodiscard]] std::uint32_t index_of(nb::handle value, const char* name) {
  if (PyBool_Check(value.ptr()) || !nb::isinstance<nb::int_>(value)) {
    throw std::invalid_argument(std::string(name) +
                                " must be a nonnegative integer below 2**32 - 1");
  }
  return nb::cast<std::uint32_t>(value);
}

[[nodiscard]] ms::BackendKind backend_of(nb::handle backend) {
  if (nb::isinstance<nb::str>(backend)) {
    const auto name = nb::cast<std::string>(backend);
    if (name == "metal") {
      return ms::BackendKind::metal;
    }
    if (name == "cuda") {
      return ms::BackendKind::cuda;
    }
    throw std::invalid_argument("native occupancy requires 'metal' or 'cuda'");
  }
  return nb::cast<ms::BackendKind>(backend);
}

}  // namespace

void bind_occupancy(nb::module_& module) {
  using Triple = std::array<float, 3>;
  nb::class_<ms::OccupancyCapsule>(module, "OccupancyCapsule")
      .def(
          "__init__",
          [](ms::OccupancyCapsule* self, const Triple& center, const Triple& direction,
             float length, float radius) {
            const ms::OccupancyCapsule capsule{center, direction, length, radius};
            ms::validate(capsule);
            new (self) ms::OccupancyCapsule(capsule);
          },
          "center"_a, "direction"_a, "length"_a, "radius"_a)
      .def_ro("center", &ms::OccupancyCapsule::center)
      .def_ro("direction", &ms::OccupancyCapsule::direction)
      .def_ro("length", &ms::OccupancyCapsule::length)
      .def_ro("radius", &ms::OccupancyCapsule::radius)
      .def(nb::self == nb::self);
  nb::class_<ms::OccupancyFace>(module, "OccupancyFace")
      .def(nb::init<std::uint32_t, std::uint32_t, float, float>(), "first"_a, "second"_a,
           "conductance"_a, "volume_flux"_a = 0.0F)
      .def_ro("first", &ms::OccupancyFace::first)
      .def_ro("second", &ms::OccupancyFace::second)
      .def_ro("conductance", &ms::OccupancyFace::conductance)
      .def_ro("volume_flux", &ms::OccupancyFace::volume_flux)
      .def(nb::self == nb::self);
  nb::class_<ms::OccupancyReservoir>(module, "OccupancyReservoir")
      .def(nb::init<std::uint32_t, float, float, float>(), "site"_a, "concentration"_a,
           "conductance"_a = 0.0F, "volume_flux"_a = 0.0F)
      .def_ro("site", &ms::OccupancyReservoir::site)
      .def_ro("concentration", &ms::OccupancyReservoir::concentration)
      .def_ro("conductance", &ms::OccupancyReservoir::conductance)
      .def_ro("volume_flux", &ms::OccupancyReservoir::volume_flux)
      .def(nb::self == nb::self);
  nb::class_<ms::OccupancyBalance>(module, "OccupancyBalance")
      .def(nb::init<double, double, double, double, double>(), "before"_a, "after"_a, "source"_a,
           "reaction"_a, "boundary"_a)
      .def_ro("before", &ms::OccupancyBalance::before)
      .def_ro("after", &ms::OccupancyBalance::after)
      .def_ro("source", &ms::OccupancyBalance::source)
      .def_ro("reaction", &ms::OccupancyBalance::reaction)
      .def_ro("boundary", &ms::OccupancyBalance::boundary)
      .def_prop_ro("residual", &ms::OccupancyBalance::residual)
      .def(nb::self == nb::self);
  nb::class_<ms::OccupancyReport>(module, "OccupancyReport")
      .def_ro("iterations", &ms::OccupancyReport::iterations)
      .def_ro("relative_residual", &ms::OccupancyReport::relative_residual)
      .def(nb::self == nb::self);

  nb::class_<ms::OccupancySolver>(module, "OccupancySolver")
      .def(
          "__init__",
          [](ms::OccupancySolver* self, nb::handle backend, nb::handle device_index,
             float epsilon_cutoff) {
            new (self) ms::OccupancySolver(backend_of(backend),
                                           index_of(device_index, "device index"), epsilon_cutoff);
          },
          "backend"_a, nb::kw_only(), "device_index"_a = 0, "epsilon_cutoff"_a = 1e-8F)
      .def_prop_ro("backend", &ms::OccupancySolver::backend)
      .def_prop_ro("device_index", &ms::OccupancySolver::device_index)
      .def_prop_ro("epsilon_cutoff", &ms::OccupancySolver::epsilon_cutoff)
      .def_prop_ro("last_report",
                   [](const ms::OccupancySolver& solver) {
                     BusyObjects::require_idle(&solver);
                     return solver.last_report();
                   })
      .def(
          "geometric_porosity",
          [](ms::OccupancySolver& solver, nb::handle centers, const Triple& spacing,
             const std::vector<ms::OccupancyCapsule>& cells, nb::handle subdivisions,
             nb::handle walls) {
            const auto points = doubles(centers);
            if (points.ndim() != 2 || points.shape(1) != 3) {
              throw std::invalid_argument("centers must be finite N by 3 coordinates");
            }
            const auto flat = narrowed(points, "centers");
            std::vector<Triple> packed(points.shape(0));
            for (std::size_t index = 0; index < packed.size(); ++index) {
              packed[index] = {flat[3 * index], flat[3 * index + 1], flat[3 * index + 2]};
            }
            std::vector<std::uint32_t> mask;
            if (!walls.is_none()) {
              const auto solid = nb::module_::import_("numpy").attr("asarray")(walls);
              using Flags = nb::ndarray<const bool, nb::ndim<1>, nb::c_contig, nb::device::cpu>;
              Flags flags;
              if (!nb::try_cast(solid, flags, false) || flags.shape(0) != packed.size()) {
                throw std::invalid_argument("walls must contain one Boolean per voxel");
              }
              mask.assign(flags.data(), flags.data() + flags.shape(0));
            }
            const auto count = index_of(subdivisions, "subdivisions");
            std::vector<float> result;
            {
              const ReleasedCall call(&solver);
              result = solver.geometric_porosity(packed, spacing, cells, count, mask);
            }
            return array_of(result);
          },
          "centers"_a, "spacing"_a, "cells"_a, nb::kw_only(), "subdivisions"_a = 8,
          "walls"_a = nb::none())
      .def(
          "accessible_volumes",
          [](ms::OccupancySolver& solver, nb::handle porosity, float voxel_volume) {
            const auto values = vector_of(porosity, "porosity");
            std::vector<float> result;
            {
              const ReleasedCall call(&solver);
              result = solver.accessible_volumes(values, voxel_volume);
            }
            return array_of(result);
          },
          "porosity"_a, "voxel_volume"_a)
      .def(
          "concentration",
          [](ms::OccupancySolver& solver, nb::handle amount, nb::handle volume) {
            const auto amounts = vector_of(amount, "amount");
            const auto volumes = vector_of(volume, "volume");
            std::vector<float> result;
            {
              const ReleasedCall call(&solver);
              result = solver.concentration(amounts, volumes);
            }
            return array_of(result);
          },
          "amount"_a, "volume"_a)
      .def(
          "porosity_face",
          [](ms::OccupancySolver& solver, nb::handle first, nb::handle second, float epsilon_first,
             float epsilon_second, float diffusion, float area, float distance,
             float intrinsic_velocity) {
            const auto from = index_of(first, "first site");
            const auto to = index_of(second, "second site");
            const ReleasedCall call(&solver);
            return solver.porosity_face(from, to, epsilon_first, epsilon_second, diffusion, area,
                                        distance, intrinsic_velocity);
          },
          "first"_a, "second"_a, "epsilon_first"_a, "epsilon_second"_a, nb::kw_only(),
          "diffusion"_a, "area"_a, "distance"_a, "intrinsic_velocity"_a = 0.0F)
      .def(
          "remap_amounts",
          [](ms::OccupancySolver& solver, nb::handle amount, nb::handle old_volume,
             nb::handle new_volume,
             const std::vector<std::pair<std::uint32_t, std::uint32_t>>& neighbors) {
            const auto amounts = vector_of(amount, "amount");
            const auto before = vector_of(old_volume, "old volume");
            const auto after = vector_of(new_volume, "new volume");
            std::vector<float> result;
            {
              const ReleasedCall call(&solver);
              result = solver.remap_amounts(amounts, before, after, neighbors);
            }
            return array_of(result);
          },
          "amount"_a, "old_volume"_a, "new_volume"_a, "neighbors"_a)
      .def(
          "exchange_weights",
          [](ms::OccupancySolver& solver, nb::handle kernel, nb::handle volume) {
            const auto kernels = vector_of(kernel, "kernel");
            const auto volumes = vector_of(volume, "volume");
            std::vector<float> result;
            {
              const ReleasedCall call(&solver);
              result = solver.exchange_weights(kernels, volumes);
            }
            return array_of(result);
          },
          "kernel"_a, "volume"_a)
      .def(
          "backward_euler",
          [](ms::OccupancySolver& solver, nb::handle amount, nb::handle volume,
             const std::vector<ms::OccupancyFace>& faces, float dt, nb::handle source,
             nb::handle loss, const std::vector<ms::OccupancyReservoir>& reservoirs,
             nb::handle max_iterations, float relative_tolerance) {
            const auto amounts = vector_of(amount, "amount");
            const auto volumes = vector_of(volume, "volume", amounts.size());
            // A source or loss that is given holds one value for each amount.
            const auto given = [&amounts](nb::handle values, const char* name) {
              return values.is_none() ? std::vector<float>{}
                                      : vector_of(values, name, amounts.size());
            };
            const auto sources = given(source, "source");
            const auto losses = given(loss, "loss");
            const auto limit = index_of(max_iterations, "max iterations");
            ms::OccupancyStep step;
            {
              const ReleasedCall call(&solver);
              step = solver.backward_euler(amounts, volumes, faces, dt, sources, losses, reservoirs,
                                           limit, relative_tolerance);
            }
            return nb::make_tuple(array_of(step.amount), step.balance);
          },
          "amount"_a, "volume"_a, "faces"_a, "dt"_a, nb::kw_only(), "source"_a = nb::none(),
          "loss"_a = nb::none(), "reservoirs"_a = std::vector<ms::OccupancyReservoir>{},
          "max_iterations"_a = 20000, "relative_tolerance"_a = 1e-7F);
}
