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
  if (probe.kernel == "resolved_flow_block_operator") {
    std::vector<double> output;
    apply_resolved_block_operator(layout, probe.mask("active"), probe.mask("exists"),
                                  probe.floats("face_drag"), probe.mask("fluid"),
                                  probe.floats("weight"), probe.scalar("continuity_scale"),
                                  probe.input("input"), output);
    return {{"output", output}};
  }
  throw unknown_probe_kernel("CPU", probe.kernel);
}

}  // namespace microsimulator::detail
