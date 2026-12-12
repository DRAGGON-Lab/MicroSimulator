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
// the precision the contract states for the backend. An output of a case may
// give each value its own count of roundings, "roundings", the count of that
// value's own path, which the test takes for k in place of the output's,
// the most of any path. An output of a case may also give each value an
// allowance, "allowance", which the test adds to the tolerance: the bound an
// iterative solve's stopping test places on the error of its answer, which no
// count of roundings gives. A contract of host code
// that every backend shares names only the CPU's function, and only the CPU
// runs it.
//
// The exact value is held as an unevaluated sum hi + lo of two binary64
// numbers, within about 2^-106 of it in relative terms, so that a value
// computed in binary64 is compared with the exact value and not with its
// rounding. The bound only scales the tolerance, and is read as the binary64
// number nearest it.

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

// An exact rational as the unevaluated sum hi + lo of two binary64 numbers:
// hi the quotient rounded to nearest, and lo the remainder over the
// denominator, rounded. The remainder p - hi q of a correctly rounded quotient
// is a binary64 number, which a fused multiply-add computes exactly, so lo is
// within 2^-53 of the exact rest and hi + lo within about 2^-106 of p / q.
struct Exact {
  double hi{0.0};
  double lo{0.0};
};

// The largest magnitude of a numerator or denominator that binary64 holds
// exactly, 2^53.
constexpr std::int64_t exact_integer_limit = std::int64_t{1} << 53;

std::int64_t integer_part(const std::string& digits, const std::string& text) {
  std::size_t used = 0;
  std::int64_t value = 0;
  try {
    value = std::stoll(digits, &used);
  } catch (const std::out_of_range&) {
    used = 0;
  }
  if (used != digits.size() || value > exact_integer_limit || value < -exact_integer_limit) {
    throw std::runtime_error("the fixture holds the rational " + text +
                             ", whose numerator or denominator is not an integer of magnitude at "
                             "most 2^53, which this test reads exactly");
  }
  return value;
}

// An exact rational "p" or "p/q", or an integer.
Exact rational(const JsonValue& value) {
  const auto& text = value.is_integer() ? value.as_integer_token() : value.as_string();
  const auto slash = text.find('/');
  const auto numerator = static_cast<double>(integer_part(text.substr(0, slash), text));
  const auto denominator = slash == std::string::npos
                               ? 1.0
                               : static_cast<double>(integer_part(text.substr(slash + 1), text));
  if (!(denominator > 0.0)) {
    throw std::runtime_error("the fixture holds the rational " + text +
                             ", whose denominator is not positive");
  }
  const double hi = numerator / denominator;
  const double remainder = std::fma(-hi, denominator, numerator);
  return {.hi = hi, .lo = remainder / denominator};
}

std::vector<Exact> rationals(const JsonValue& values) {
  std::vector<Exact> result;
  for (const auto& value : values.as_array()) {
    result.push_back(rational(value));
  }
  return result;
}

// The binary64 numbers nearest each of a buffer of rationals.
std::vector<double> nearest(const JsonValue& values) {
  std::vector<double> result;
  for (const auto& value : rationals(values)) {
    result.push_back(value.hi);
  }
  return result;
}

// An input buffer, each value checked to be exact in the element type the
// kernel reads: a rational is a binary64 number exactly when its rest is
// zero.
std::vector<double> input_values(const JsonValue& values, const std::string& element) {
  std::vector<double> result;
  const auto exact = values.is_array() ? rationals(values) : std::vector{rational(values)};
  for (const auto value : exact) {
    const double held = value.hi;
    const bool exact_held =
        value.lo == 0.0 &&
        (element == "f32"   ? static_cast<double>(static_cast<float>(held)) == held
         : element == "f64" ? true
         : element == "u8"  ? held == 0.0 || held == 1.0
         : element == "u32" ? held >= 0.0 && held <= 4294967295.0 && held == std::floor(held)
                            : throw std::runtime_error("unknown element " + element));
    if (!exact_held) {
      throw std::runtime_error("a fixture input is not exact as " + element);
    }
    result.push_back(held);
  }
  return result;
}

// The length of a buffer over a domain: the faces, the sites, or both, of the
// grid; three values a site, one an axis; one value; the active sites of a
// system that holds unknowns at some sites alone, one value or six slots each;
// or "cells of n", n values for each of the case's cells.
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
  if (domain == "sites by axis") {
    return 3 * nx * ny * nz;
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

double gamma_bound(std::size_t roundings, std::size_t precision) {
  const double scaled =
      static_cast<double>(roundings) * std::ldexp(1.0, -static_cast<int>(precision));
  return scaled / (1.0 - scaled);
}

// The error |computed - (hi + lo)| of a computed value. The difference
// computed - hi is split exactly into a sum s + e (Knuth's TwoSum), so the
// error is |s + (e - lo)| with two roundings of its own: the result is within
// a few units in its last place of the exact error, plus about 2^-106 of the
// exact value.
double error_of(double computed, const Exact& exact) {
  const double negated = -exact.hi;
  const double sum = computed + negated;
  const double virtual_negated = sum - computed;
  const double virtual_computed = sum - virtual_negated;
  const double rest = (computed - virtual_computed) + (negated - virtual_negated);
  return std::abs(sum + (rest - exact.lo));
}

struct Comparison {
  std::size_t values{0};
  std::size_t failures{0};
  double worst_share{0.0};
};

Comparison compare(const std::vector<double>& computed, const std::vector<Exact>& exact,
                   const std::vector<double>& bound, const std::vector<double>& scale,
                   const std::vector<double>& allowance) {
  if (computed.size() != exact.size() || bound.size() != exact.size() ||
      scale.size() != exact.size() || allowance.size() != exact.size()) {
    throw std::runtime_error("a backend returned " + std::to_string(computed.size()) +
                             " values where the fixture has " + std::to_string(exact.size()));
  }
  Comparison result;
  for (std::size_t index = 0; index < exact.size(); ++index) {
    const double error = error_of(computed[index], exact[index]);
    const double tolerance = (scale[index] * bound[index]) + allowance[index];
    ++result.values;
    if (!(error <= tolerance)) {
      ++result.failures;
      if (result.failures <= 5) {
        std::cerr << "    value " << index << ": computed " << computed[index] << ", exact "
                  << exact[index].hi << ", error " << error << ", tolerance " << tolerance << '\n';
      }
    } else if (tolerance > 0.0) {
      result.worst_share = std::max(result.worst_share, error / tolerance);
    }
  }
  return result;
}

// The factor gamma_k of each value of an output: of the count of roundings the
// case gives the value where it gives one, which may not exceed the output's,
// and of the output's otherwise.
std::vector<double> value_scales(const std::string& kernel, const JsonValue& output,
                                 const JsonValue& expected, std::size_t values,
                                 std::size_t precision) {
  const auto most = count(member(output, "roundings"));
  const auto* own = expected.find("roundings");
  if (own == nullptr) {
    return std::vector<double>(values, gamma_bound(most, precision));
  }
  const auto& counts = own->as_array();
  if (counts.size() != values) {
    throw std::runtime_error(kernel + ": an output gives " + std::to_string(counts.size()) +
                             " counts of roundings for " + std::to_string(values) + " values");
  }
  std::vector<double> scales;
  for (const auto& value : counts) {
    const auto roundings = count(value);
    if (roundings > most) {
      throw std::runtime_error(kernel + ": a value counts " + std::to_string(roundings) +
                               " roundings, and the contract allows " + std::to_string(most));
    }
    scales.push_back(gamma_bound(roundings, precision));
  }
  return scales;
}

// The allowance of each value of an output: what the case gives, each read as
// the binary64 number at or above it, and zero where it gives none.
std::vector<double> value_allowances(const std::string& kernel, const JsonValue& expected,
                                     std::size_t values) {
  const auto* given = expected.find("allowance");
  if (given == nullptr) {
    return std::vector<double>(values, 0.0);
  }
  const auto exact = rationals(*given);
  if (exact.size() != values) {
    throw std::runtime_error(kernel + ": an output gives " + std::to_string(exact.size()) +
                             " allowances for " + std::to_string(values) + " values");
  }
  std::vector<double> result;
  for (const auto& value : exact) {
    if (value.hi < 0.0) {
      throw std::runtime_error(kernel + ": an output gives a negative allowance");
    }
    result.push_back(value.lo > 0.0 ? std::nextafter(value.hi, HUGE_VAL) : value.hi);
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
        const auto exact = rationals(member(expected, "exact"));
        const auto comparison =
            compare(computed->second, exact, nearest(member(expected, "bound")),
                    value_scales(kernel, output, expected, exact.size(), stated->second),
                    value_allowances(kernel, expected, exact.size()));
        std::cout << kernel << '.' << output_name << ", " << name << ", " << backend_name(backend)
                  << ' ' << device_index << ": " << comparison.values << " values, "
                  << comparison.failures << " outside the tolerance, largest error "
                  << comparison.worst_share << " of it\n";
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
