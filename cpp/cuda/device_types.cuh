#pragma once

#include <cuda_runtime.h>

#include <cstddef>

#include "core/shared_constants.hpp"

// CUDA view of the structures in shared/device_types.h. CUDA's vector types
// have the size and alignment of the Metal types of the same name, so the
// structures lay out as they do on the host and in Metal.
namespace microsimulator::cuda::device {

using uint = unsigned int;
using ulong = unsigned long long;
using uchar = unsigned char;
using ::float2;
using ::float3;
using ::float4;
using ::uint2;
using ::uint4;
using microsimulator::shared::contact_reduction_width;
using microsimulator::shared::external_middle_preference;
using microsimulator::shared::float_epsilon;
using microsimulator::shared::growth_load_law_exponential;
using microsimulator::shared::growth_load_law_linear;
using microsimulator::shared::lengthless_yield_share;
using microsimulator::shared::pi;
using microsimulator::shared::segment_minimization_iterations;
using microsimulator::shared::short_cell_radii;

#include "shared/device_types.h"

#define MICROSIMULATOR_DEVICE_POINTER(type) type*
#include "shared/contact_step_layout.h"

static_assert(sizeof(ContactRowData) == 96);
static_assert(sizeof(CellRuleData) == 24);
static_assert(sizeof(ReactionData) == 16);
static_assert(sizeof(CountChange) == 8);
static_assert(sizeof(ReactionProgress) == 8);
static_assert(sizeof(CellWeightGrid) == 96 && offsetof(CellWeightGrid, cell_count) == 80);
static_assert(sizeof(CellBox) == 32);
static_assert(sizeof(ExternalConstraint) == 48);
static_assert(sizeof(ExternalContactData) == 32);
static_assert(sizeof(ExternalContactRecord) == 48);
static_assert(sizeof(FlowDriftData) == 64);
static_assert(sizeof(CellContactData) == 32);
static_assert(sizeof(CellContactRecord) == 48);

}  // namespace microsimulator::cuda::device
