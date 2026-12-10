// Holds each backend's kernels to the specification in lean/.
//
// Every fixture under tests/spec/ is written by the oracle, lean/Oracle/, from
// a kernel contract of the Lean library. It names the kernel, the function
// and precision of each backend, the kernel's arguments and outputs, and
// cases: the inputs, and for every output value the exact value of the
// specification and a bound B on the magnitudes of the terms that make it.
// Every number is an exact rational, "p" or "p/q". A backend passes when, at
// every output value,
//
//   |computed - exact| <= gamma_k * B,  gamma_k = k u / (1 - k u),
//
// for the output's number of roundings k and the unit roundoff u = 2^-p of
// the precision the contract states for the backend. A contract of host code
// that every backend shares names only the CPU's function, and only the CPU
// runs it.

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#include "backend_devices.hpp"
#include "core/kernel_probe.hpp"
#include "microsimulator/json.hpp"

#if defined(MICROSIMULATOR_HAS_METAL)
#include "metal/metal_cell_kernels.hpp"
#include "metal/metal_flow.hpp"
#endif
#if defined(MICROSIMULATOR_HAS_CUDA)
#include "cuda/cuda_drift_probe.hpp"
#include "cuda/cuda_flow_kernels.hpp"
#endif

namespace {

using microsimulator::BackendKind;
using microsimulator::JsonValue;
using microsimulator::detail::KernelProbe;
using microsimulator::detail::ProbeOutputs;

JsonValue read_json(const std::filesystem::path& path) {
  std::ifstream file(path);
  if (!file) {
    throw std::runtime_error("cannot open " + path.string());
  }
  std::stringstream text;
  text << file.rdbuf();
  return microsimulator::parse_json(text.str());
}

const JsonValue& member(const JsonValue& object, const std::string& key) {
  const auto* value = object.find(key);
  if (value == nullptr) {
    throw std::runtime_error("the fixture has no member " + key);
  }
  return *value;
}

std::size_t count(const JsonValue& value) {
  return static_cast<std::size_t>(std::stoull(value.as_integer_token()));
}

// An exact rational "p" or "p/q", or an integer, as the nearest long double.
long double rational(const JsonValue& value) {
  if (value.is_integer()) {
    return static_cast<long double>(std::stoll(value.as_integer_token()));
  }
  const auto& text = value.as_string();
  const auto slash = text.find('/');
  if (slash == std::string::npos) {
    return static_cast<long double>(std::stoll(text));
  }
  return static_cast<long double>(std::stoll(text.substr(0, slash))) /
         static_cast<long double>(std::stoll(text.substr(slash + 1)));
}

std::vector<long double> rationals(const JsonValue& values) {
  std::vector<long double> result;
  for (const auto& value : values.as_array()) {
    result.push_back(rational(value));
  }
  return result;
}

// An input buffer, each value checked to be exact in the element type the
// kernel reads.
std::vector<double> input_values(const JsonValue& values, const std::string& element) {
  std::vector<double> result;
  const auto exact = values.is_array() ? rationals(values) : std::vector{rational(values)};
  for (const auto value : exact) {
    const auto held =
        element == "f32"   ? static_cast<long double>(static_cast<float>(value))
        : element == "f64" ? static_cast<long double>(static_cast<double>(value))
        : element == "u8"  ? (value == 0.0L || value == 1.0L ? value : -1.0L)
        : element == "u32"
            ? (value >= 0.0L && value <= 4294967295.0L && value == std::floor(value) ? value
                                                                                       : -1.0L)
            : throw std::runtime_error("unknown element " + element);
    if (held != value) {
      throw std::runtime_error("a fixture input is not exact as " + element);
    }
    result.push_back(static_cast<double>(value));
  }
  return result;
}

// The length of a buffer over a domain: the faces, the sites, or both, of the
// grid; one value; the active sites of a system that holds unknowns at some
// sites alone, one value or six slots each; or "cells of n", n values for each
// of the case's cells.
std::size_t domain_length(const std::string& domain, const microsimulator::SignalGridSpec& spec,
                          std::size_t active_sites, std::size_t cells) {
  const std::string per_cell = "cells of ";
  if (domain.starts_with(per_cell)) {
    return cells * static_cast<std::size_t>(std::stoull(domain.substr(per_cell.size())));
  }
  const std::size_t nx = spec.shape.x;
  const std::size_t ny = spec.shape.y;
  const std::size_t nz = spec.shape.z;
  if (domain == "sites") {
    return nx * ny * nz;
  }
  const std::size_t faces = (nx + 1) * ny * nz + nx * (ny + 1) * nz + nx * ny * (nz + 1);
  if (domain == "faces") {
    return faces;
  }
  if (domain == "faces then sites") {
    return faces + nx * ny * nz;
  }
  if (domain == "scalar") {
    return 1;
  }
  if (domain == "active sites") {
    return active_sites;
  }
  if (domain == "active slots") {
    return 6 * active_sites;
  }
  throw std::runtime_error("unknown domain " + domain);
}

microsimulator::SignalGridSpec grid_spec(const JsonValue& fixture_case) {
  const auto& shape = member(fixture_case, "shape").as_array();
  const auto spacing = input_values(member(fixture_case, "spacing"), "f32");
  microsimulator::SignalGridSpec spec;
  spec.signal_count = 1;
  spec.shape = {.x = static_cast<std::uint32_t>(count(shape.at(0))),
                .y = static_cast<std::uint32_t>(count(shape.at(1))),
                .z = static_cast<std::uint32_t>(count(shape.at(2)))};
  spec.spacing = {static_cast<float>(spacing.at(0)), static_cast<float>(spacing.at(1)),
                  static_cast<float>(spacing.at(2))};
  spec.diffusion = {0.0F};
  spec.advection = {{0.0F, 0.0F, 0.0F}};
  return spec;
}

const char* backend_name(BackendKind backend) {
  switch (backend) {
    case BackendKind::cpu:
      return "cpu";
    case BackendKind::metal:
      return "metal";
    case BackendKind::cuda:
      return "cuda";
  }
  return "unknown";
}

// A kernel of one backend device, through the probe of the kernel's
// subsystem, the directory of its fixture.
ProbeOutputs run_probe(const std::string& subsystem, BackendKind backend,
                       std::uint32_t device_index, const KernelProbe& probe) {
  if (subsystem == "drift") {
    switch (backend) {
      case BackendKind::cpu:
        return microsimulator::detail::probe_cpu_drift_kernel(probe);
      case BackendKind::metal: {
#if defined(MICROSIMULATOR_HAS_METAL)
        microsimulator::metal::CellKernels kernels(device_index);
        return kernels.probe(probe);
#else
        break;
#endif
      }
      case BackendKind::cuda: {
#if defined(MICROSIMULATOR_HAS_CUDA)
        return microsimulator::cuda::probe_drift_kernel(device_index, probe);
#else
        break;
#endif
      }
    }
    static_cast<void>(device_index);
    throw std::logic_error("a backend device is enumerated that this test was not built for");
  }
  if (subsystem != "flow") {
    throw std::runtime_error("no probes for the subsystem " + subsystem);
  }
  switch (backend) {
    case BackendKind::cpu:
      return microsimulator::detail::probe_cpu_flow_kernel(probe);
    case BackendKind::metal: {
#if defined(MICROSIMULATOR_HAS_METAL)
      microsimulator::metal::FlowSolver solver(device_index);
      return solver.probe(probe);
#else
      break;
#endif
    }
    case BackendKind::cuda: {
#if defined(MICROSIMULATOR_HAS_CUDA)
      return microsimulator::cuda::probe_flow_kernel(device_index, probe);
#else
      break;
#endif
    }
  }
  static_cast<void>(device_index);
  throw std::logic_error("a backend device is enumerated that this test was not built for");
}

long double gamma_bound(std::size_t roundings, std::size_t precision) {
  const auto scaled = static_cast<long double>(roundings) * std::ldexp(1.0L, -static_cast<int>(precision));
  return scaled / (1.0L - scaled);
}

struct Comparison {
  std::size_t values{0};
  std::size_t failures{0};
  long double worst_share{0.0L};
};

Comparison compare(const std::vector<double>& computed, const std::vector<long double>& exact,
                   const std::vector<long double>& bound, long double scale) {
  if (computed.size() != exact.size() || bound.size() != exact.size()) {
    throw std::runtime_error("a backend returned " + std::to_string(computed.size()) +
                             " values where the fixture has " + std::to_string(exact.size()));
  }
  Comparison result;
  for (std::size_t index = 0; index < exact.size(); ++index) {
    const auto error = std::abs(static_cast<long double>(computed[index]) - exact[index]);
    const auto tolerance = scale * bound[index];
    ++result.values;
    if (!(error <= tolerance)) {
      ++result.failures;
      if (result.failures <= 5) {
        std::cerr << "    value " << index << ": computed " << computed[index] << ", exact "
                  << static_cast<double>(exact[index]) << ", tolerance "
                  << static_cast<double>(tolerance) << '\n';
      }
    } else if (tolerance > 0.0L) {
      result.worst_share = std::max(result.worst_share, error / tolerance);
    }
  }
  return result;
}

bool run_fixture(const std::filesystem::path& root, const std::filesystem::path& path) {
  const auto fixture = read_json(path);
  const auto subsystem = std::filesystem::relative(path, root).begin()->string();
  const auto& kernel = member(fixture, "kernel").as_string();
  std::map<std::string, std::size_t> precision;
  for (const auto& source : member(fixture, "sources").as_array()) {
    precision[member(source, "backend").as_string()] = count(member(source, "precision"));
  }
  bool passed = true;
  for (const auto& fixture_case : member(fixture, "cases").as_array()) {
    const auto& name = member(fixture_case, "name").as_string();
    KernelProbe probe{.kernel = kernel, .spec = grid_spec(fixture_case), .inputs = {}};
    const auto* active = fixture_case.find("active sites");
    const auto active_sites = active == nullptr ? std::size_t{0} : count(*active);
    // A kernel of cells states how many the case has.
    const auto* cell_member = fixture_case.find("cells");
    const std::size_t cells = cell_member == nullptr ? 0 : count(*cell_member);
    for (const auto& argument : member(fixture, "arguments").as_array()) {
      const auto& argument_name = member(argument, "name").as_string();
      auto values = input_values(member(member(fixture_case, "inputs"), argument_name),
                                 member(argument, "element").as_string());
      const auto& domain = member(argument, "domain").as_string();
      if (domain != "list" &&
          values.size() != domain_length(domain, probe.spec, active_sites, cells)) {
        throw std::runtime_error(kernel + ": input " + argument_name + " has the wrong length");
      }
      probe.inputs.emplace(argument_name, std::move(values));
    }
    microsimulator::test::for_each_backend_device([&](BackendKind backend,
                                                      std::uint32_t device_index) {
      // A contract that names no function of a backend is of host code all
      // backends share, which the CPU's run covers.
      const auto stated = precision.find(backend_name(backend));
      if (stated == precision.end()) {
        if (precision.find("cpu") == precision.end()) {
          throw std::runtime_error(kernel + ": the contract names no CPU function");
        }
        return;
      }
      const auto outputs = run_probe(subsystem, backend, device_index, probe);
      for (const auto& output : member(fixture, "outputs").as_array()) {
        const auto& output_name = member(output, "name").as_string();
        const auto& expected = member(member(fixture_case, "outputs"), output_name);
        const auto computed = outputs.find(output_name);
        if (computed == outputs.end()) {
          throw std::runtime_error(kernel + ": the probe returned no output " + output_name);
        }
        const auto comparison =
            compare(computed->second, rationals(member(expected, "exact")),
                    rationals(member(expected, "bound")),
                    gamma_bound(count(member(output, "roundings")), stated->second));
        std::cout << kernel << '.' << output_name << ", " << name << ", "
                  << backend_name(backend) << ' ' << device_index << ": " << comparison.values
                  << " values, " << comparison.failures << " outside the tolerance, largest error "
                  << static_cast<double>(comparison.worst_share) << " of it\n";
        passed = passed && comparison.failures == 0;
      }
    });
  }
  return passed;
}

}  // namespace

int main(int argc, char** argv) {
  if (argc != 2) {
    std::cerr << "usage: microsimulator_spec_conformance_test <tests/spec directory>\n";
    return 2;
  }
  try {
    const std::filesystem::path root(argv[1]);
    std::vector<std::filesystem::path> fixtures;
    for (const auto& entry : std::filesystem::recursive_directory_iterator(root)) {
      if (entry.is_regular_file() && entry.path().extension() == ".json") {
        fixtures.push_back(entry.path());
      }
    }
    std::sort(fixtures.begin(), fixtures.end());
    if (fixtures.empty()) {
      std::cerr << "no fixtures under " << root << '\n';
      return EXIT_FAILURE;
    }
    bool passed = true;
    for (const auto& fixture : fixtures) {
      passed = run_fixture(root, fixture) && passed;
    }
    return passed ? EXIT_SUCCESS : EXIT_FAILURE;
  } catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return EXIT_FAILURE;
  }
}
