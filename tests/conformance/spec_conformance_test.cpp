// Holds each backend's kernels to the specification in lean/.
//
// A fixture in tests/spec/ is written by the oracle, lean/Oracle/Main.lean,
// from a kernel contract of the Lean library. It holds cases: the kernel's
// inputs, and at every output the exact value of the specification and a
// bound B on the magnitudes of the terms that make it. Every number is an
// exact rational, "p" or "p/q". A backend passes when, at every output,
//
//   |computed - exact| <= gamma_k * B,  gamma_k = k u / (1 - k u),
//
// for the contract's number of roundings k and the unit roundoff u of the
// backend's arithmetic: 2^-53 for the CPU, which computes in binary64, and
// 2^-24 for the GPU backends, which compute in binary32.

#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#include "backend_devices.hpp"
#include "core/flow_grid.hpp"
#include "core/flow_resolved_system.hpp"
#include "microsimulator/json.hpp"

#if defined(MICROSIMULATOR_HAS_METAL)
#include "metal/metal_flow.hpp"
#endif
#if defined(MICROSIMULATOR_HAS_CUDA)
#include "cuda/cuda_flow_kernels.hpp"
#endif

namespace {

using microsimulator::BackendKind;
using microsimulator::JsonValue;

JsonValue read_fixture(const std::string& path) {
  std::ifstream file(path);
  if (!file) {
    throw std::runtime_error("cannot open the fixture " + path);
  }
  std::stringstream text;
  text << file.rdbuf();
  return microsimulator::parse_json(text.str());
}

const JsonValue& member(const JsonValue& object, const char* key) {
  const auto* value = object.find(key);
  if (value == nullptr) {
    throw std::runtime_error(std::string("the fixture has no member ") + key);
  }
  return *value;
}

// An exact rational "p" or "p/q", as the nearest long double.
long double rational(const JsonValue& value) {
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

// An input of a kernel, which binary32 must hold exactly.
std::vector<float> exact_floats(const JsonValue& values) {
  std::vector<float> result;
  for (const auto value : rationals(values)) {
    const auto stored = static_cast<float>(value);
    if (static_cast<long double>(stored) != value) {
      throw std::runtime_error("a fixture input is not exact in binary32");
    }
    result.push_back(stored);
  }
  return result;
}

std::vector<std::uint8_t> mask(const JsonValue& values) {
  std::vector<std::uint8_t> result;
  for (const auto& value : values.as_array()) {
    result.push_back(value.as_integer_token() == "0" ? 0 : 1);
  }
  return result;
}

long double gamma_bound(std::size_t roundings, long double unit) {
  const auto scaled = static_cast<long double>(roundings) * unit;
  return scaled / (1.0L - scaled);
}

struct Comparison {
  std::size_t outputs{0};
  long double worst_share{0.0L};
  std::size_t failures{0};
};

// Compares computed outputs with the exact ones, within gamma_k * B.
template <typename Value>
Comparison compare(const std::vector<Value>& computed, const std::vector<long double>& exact,
                   const std::vector<long double>& bound, long double tolerance_scale) {
  if (computed.size() != exact.size() || bound.size() != exact.size()) {
    throw std::runtime_error("a backend returned the wrong number of outputs");
  }
  Comparison result;
  for (std::size_t index = 0; index < exact.size(); ++index) {
    const auto error = std::abs(static_cast<long double>(computed[index]) - exact[index]);
    const auto tolerance = tolerance_scale * bound[index];
    ++result.outputs;
    if (!(error <= tolerance)) {
      ++result.failures;
      if (result.failures <= 5) {
        std::cerr << "  output " << index << ": computed "
                  << static_cast<long double>(computed[index]) << ", exact " << exact[index]
                  << ", tolerance " << tolerance << '\n';
      }
    } else if (tolerance > 0.0L) {
      result.worst_share = std::max(result.worst_share, error / tolerance);
    }
  }
  return result;
}

microsimulator::SignalGridSpec grid_spec(const JsonValue& flow_case) {
  const auto& shape = member(flow_case, "shape").as_array();
  const auto spacing = exact_floats(member(flow_case, "spacing"));
  microsimulator::SignalGridSpec spec;
  spec.signal_count = 1;
  spec.shape = {.x = static_cast<std::uint32_t>(std::stoul(shape.at(0).as_integer_token())),
                .y = static_cast<std::uint32_t>(std::stoul(shape.at(1).as_integer_token())),
                .z = static_cast<std::uint32_t>(std::stoul(shape.at(2).as_integer_token()))};
  spec.spacing = {spacing.at(0), spacing.at(1), spacing.at(2)};
  spec.diffusion = {0.0F};
  spec.advection = {{0.0F, 0.0F, 0.0F}};
  return spec;
}

// The kernel resolved_flow_momentum of one backend device on one case.
std::vector<double> run_momentum(BackendKind backend, std::uint32_t device_index,
                                 const microsimulator::SignalGridSpec& spec,
                                 const std::vector<float>& input,
                                 const std::vector<std::uint8_t>& active,
                                 const std::vector<std::uint8_t>& exists,
                                 const std::vector<float>& face_drag) {
  switch (backend) {
    case BackendKind::cpu: {
      const microsimulator::detail::FlowGridLayout layout(spec);
      const std::vector<double> wide(input.begin(), input.end());
      std::vector<double> output;
      microsimulator::detail::apply_resolved_momentum(layout, active, exists, face_drag, wide,
                                                      output);
      return output;
    }
    case BackendKind::metal: {
#if defined(MICROSIMULATOR_HAS_METAL)
      microsimulator::metal::FlowSolver solver(device_index);
      const auto output = solver.apply_resolved_momentum(spec, input, active, exists, face_drag);
      return {output.begin(), output.end()};
#else
      break;
#endif
    }
    case BackendKind::cuda: {
#if defined(MICROSIMULATOR_HAS_CUDA)
      const auto output = microsimulator::cuda::apply_resolved_momentum(device_index, spec, input,
                                                                        active, exists, face_drag);
      return {output.begin(), output.end()};
#else
      break;
#endif
    }
  }
  static_cast<void>(device_index);
  throw std::logic_error("a backend device is enumerated that this test was not built for");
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

long double unit_roundoff(BackendKind backend) {
  return backend == BackendKind::cpu ? std::ldexp(1.0L, -53) : std::ldexp(1.0L, -24);
}

bool run_momentum_fixture(const std::string& directory) {
  const auto fixture = read_fixture(directory + "/flow/resolved_flow_momentum.json");
  assert(member(fixture, "kernel").as_string() == "resolved_flow_momentum");
  const auto roundings =
      static_cast<std::size_t>(std::stoul(member(fixture, "roundings").as_integer_token()));
  bool passed = true;
  for (const auto& flow_case : member(fixture, "cases").as_array()) {
    const auto& name = member(flow_case, "name").as_string();
    const auto spec = grid_spec(flow_case);
    const auto input = exact_floats(member(flow_case, "input"));
    const auto active = mask(member(flow_case, "active"));
    const auto exists = mask(member(flow_case, "exists"));
    const auto face_drag = exact_floats(member(flow_case, "face_drag"));
    const auto exact = rationals(member(flow_case, "output"));
    const auto bound = rationals(member(flow_case, "bound"));
    microsimulator::test::for_each_backend_device(
        [&](BackendKind backend, std::uint32_t device_index) {
          const auto output =
              run_momentum(backend, device_index, spec, input, active, exists, face_drag);
          const auto comparison =
              compare(output, exact, bound, gamma_bound(roundings, unit_roundoff(backend)));
          std::cout << "resolved_flow_momentum, " << name << ", " << backend_name(backend) << ' '
                    << device_index << ": " << comparison.outputs << " outputs, "
                    << comparison.failures << " outside the tolerance, largest error "
                    << comparison.worst_share << " of it\n";
          passed = passed && comparison.failures == 0;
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
    return run_momentum_fixture(argv[1]) ? EXIT_SUCCESS : EXIT_FAILURE;
  } catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return EXIT_FAILURE;
  }
}
