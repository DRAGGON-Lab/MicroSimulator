#pragma once

#include <cuda_runtime.h>

#include <memory>

#include "core/contact_step_device.hpp"

namespace microsimulator::cuda {

class CellKernelState;
class DepthFlowState;

// Borrow the accepted contact layout on this backend's stream. Rates and
// rules read center.xyz and the packed length and radius in shape.xy.
struct ContactGeometry {
  const float4* centers{};
  const float4* shapes{};
};
class ContactDevice : public detail::ContactStepDevice {
 public:
  virtual ContactGeometry rate_geometry(const CellGeometryView&) const = 0;
};

// The stages of a contact dynamics substep on a CUDA device, launched on
// `stream` and run before the host reads a result back.
[[nodiscard]] std::unique_ptr<ContactDevice> make_contact_step_device(cudaStream_t stream,
                                                                      CellKernelState& cells,
                                                                      const DepthFlowState& flow);

}  // namespace microsimulator::cuda
