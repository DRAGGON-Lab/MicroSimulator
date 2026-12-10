#pragma once

#include <cstddef>
#include <cstdint>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

#include "microsimulator/signals.hpp"

// One kernel of a backend run on inputs the caller gives, as the conformance
// tests hold each kernel to its specification in lean/. Each backend has a
// probe that runs a kernel by its name across the engine, which it maps to its
// own function; the inputs and outputs are buffers by the names the kernel
// gives its arguments, in the engine's flat layout, or over the active sites
// of a system that holds unknowns at some sites alone.
namespace microsimulator::detail {

struct KernelProbe {
  // The kernel, by its name across the engine.
  std::string kernel;
  // The grid the kernel's buffers are laid out on.
  SignalGridSpec spec;
  // Each input by argument name. A binary32 or binary64 buffer holds values
  // exact in its type, a mask holds zeros and ones, an index buffer holds
  // unsigned 32-bit integers, and a scalar is a buffer of one value.
  std::map<std::string, std::vector<double>> inputs;

  [[nodiscard]] const std::vector<double>& input(const std::string& name) const {
    const auto found = inputs.find(name);
    if (found == inputs.end()) {
      throw std::invalid_argument("kernel probe of " + kernel + " has no input " + name);
    }
    return found->second;
  }

  [[nodiscard]] std::vector<float> floats(const std::string& name) const {
    const auto& values = input(name);
    return {values.begin(), values.end()};
  }

  [[nodiscard]] std::vector<std::uint8_t> mask(const std::string& name) const {
    std::vector<std::uint8_t> result;
    result.reserve(input(name).size());
    for (const auto value : input(name)) {
      result.push_back(value != 0.0 ? 1 : 0);
    }
    return result;
  }

  [[nodiscard]] std::vector<std::uint32_t> indices(const std::string& name) const {
    std::vector<std::uint32_t> result;
    result.reserve(input(name).size());
    for (const auto value : input(name)) {
      result.push_back(static_cast<std::uint32_t>(value));
    }
    return result;
  }

  [[nodiscard]] float scalar(const std::string& name) const {
    const auto& values = input(name);
    if (values.size() != 1) {
      throw std::invalid_argument("kernel probe input " + name + " is not a scalar");
    }
    return static_cast<float>(values.front());
  }
};

// Each output by name, widened to binary64.
using ProbeOutputs = std::map<std::string, std::vector<double>>;

template <typename Value>
[[nodiscard]] std::vector<double> widen(const std::vector<Value>& values) {
  return {values.begin(), values.end()};
}

[[nodiscard]] inline std::runtime_error unknown_probe_kernel(const char* backend,
                                                             const std::string& kernel) {
  return std::runtime_error(std::string("the ") + backend + " backend has no probe for " + kernel);
}

// The CPU's flow kernels, in the binary64 arithmetic its solver uses.
[[nodiscard]] ProbeOutputs probe_cpu_flow_kernel(const KernelProbe& probe);

// The CPU's drift kernels, in the binary32 arithmetic its drift uses.
[[nodiscard]] ProbeOutputs probe_cpu_drift_kernel(const KernelProbe& probe);

}  // namespace microsimulator::detail
