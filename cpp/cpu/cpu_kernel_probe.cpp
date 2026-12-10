#include <string>
#include <vector>

#include "core/flow_grid.hpp"
#include "core/flow_resolved_system.hpp"
#include "core/kernel_probe.hpp"

namespace microsimulator::detail {

// Each flow kernel the CPU computes, by the name the GPU backends give it. A
// kernel joins this table with its contract in lean/MicroSimulator/Contract/.
ProbeOutputs probe_cpu_flow_kernel(const KernelProbe& probe) {
  const FlowGridLayout layout(probe.spec);
  if (probe.kernel == "resolved_flow_momentum") {
    std::vector<double> output;
    apply_resolved_momentum(layout, probe.mask("active"), probe.mask("exists"),
                            probe.floats("face_drag"), probe.input("input"), output);
    return {{"output", output}};
  }
  if (probe.kernel == "resolved_flow_gradient") {
    return {{"gradient", resolved_gradient(layout, probe.mask("fluid"), probe.mask("active"),
                                           probe.input("pressure"))}};
  }
  if (probe.kernel == "resolved_flow_divergence") {
    std::vector<double> divergence;
    apply_resolved_divergence(layout, probe.mask("fluid"), probe.floats("weight"), true,
                              probe.input("velocity"), divergence);
    return {{"divergence", divergence}};
  }
  if (probe.kernel == "resolved_flow_convection") {
    std::vector<double> output;
    apply_resolved_convection(layout, probe.mask("active"), probe.mask("exists"),
                              widen(probe.floats("velocity")), output);
    return {{"output", output}};
  }
  throw unknown_probe_kernel("CPU", probe.kernel);
}

}  // namespace microsimulator::detail
