#include <cuda_runtime.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <cub/block/block_scan.cuh>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "contact_transfers.hpp"
#include "core/contact_step_device.hpp"
#include "core/contact_transaction.hpp"
#include "core/deposition_plan.hpp"
#include "core/resident_velocity.hpp"
#include "cuda_cell_kernels.cuh"
#include "cuda_contact_step.cuh"
#include "cuda_flow.cuh"
#include "cuda_graph.cuh"
#include "device_types.cuh"
#include "kernels/contact_step.cuh"
#include "microsimulator/world_state.hpp"

namespace microsimulator::cuda {
namespace {

namespace kernels = microsimulator::cuda::device;

using detail::StepBuffer;
using detail::StepKernel;

constexpr unsigned int block_size = 256;
constexpr unsigned int group_threads = 512;
constexpr unsigned int width = kernels::contact_reduction_width;
// The most rows the host lets the single-block solve take; above that, the
// solve runs a step at a time over the device.
constexpr std::uint32_t group_rows = 4096;
// Each projected iteration still checks convergence on device. An even
// batch always restarts with the same multiplier and gap buffers.
constexpr std::uint32_t solve_batch = 32;

static_assert(sizeof(kernels::ContactStepParams) ==
              sizeof(microsimulator::device::ContactStepParams));
static_assert(sizeof(kernels::ContactStepBindings) ==
              sizeof(microsimulator::device::ContactStepBindings));

void check_cuda(cudaError_t result, const char* operation) {
  if (result != cudaSuccess) {
    throw std::runtime_error(std::string(operation) + ": " + cudaGetErrorString(result));
  }
}

[[nodiscard]] unsigned int blocks(std::uint32_t count) {
  return (count + block_size - 1) / block_size;
}

constexpr unsigned centers_changed = 1u;
constexpr unsigned axes_changed = 2u;

__device__ bool differs(float4 a, float4 b) {
  return __float_as_uint(a.x) != __float_as_uint(b.x) ||
         __float_as_uint(a.y) != __float_as_uint(b.y) ||
         __float_as_uint(a.z) != __float_as_uint(b.z) ||
         __float_as_uint(a.w) != __float_as_uint(b.w);
}

// Accumulate across all substeps. Rejected moves can only cause an extra
// readback. A successful move writes both trial values before this check.
__device__ void track_geometry(const kernels::ContactStepBindings& b, unsigned i) {
  if (kernels::step_gated(b)) return;
  unsigned changed = differs(b.base_centers[i], b.trial_centers[i]) ? centers_changed : 0u;
  if (differs(b.base_axes[i], b.trial_axes[i])) changed |= axes_changed;
  if (changed) atomicOr(&b.status[MS_STEP_GEOMETRY_CHANGED], changed);
}

// A final trial can commit before the host reads its status. These are
// exactly the conditions under which the driver can use the result.
__host__ __device__ bool accepted_trial(const unsigned* words) {
  return !words[MS_STEP_FAILED] && !words[MS_STEP_OVERFLOW] && !words[MS_STEP_OVERLAPPING] &&
         !words[MS_STEP_DRIFT_ERROR] && !words[MS_STEP_SOLVE_ERROR];
}

#define MS_CUDA_STEP_KERNEL(name, extent)                                                   \
  __global__ void step_##name##_kernel(kernels::ContactStepBindings b,                      \
                                       kernels::ContactStepParams p, std::uint32_t count) { \
    const unsigned int index = blockIdx.x * blockDim.x + threadIdx.x;                       \
    if (index < count) {                                                                    \
      if constexpr (StepKernel::name == StepKernel::accept ||                               \
                    StepKernel::name == StepKernel::accept_commit) {                        \
        if (!accepted_trial(b.status)) return;                                              \
      }                                                                                     \
      kernels::step_##name(index, b, p);                                                    \
      if constexpr (StepKernel::name == StepKernel::move) track_geometry(b, index);         \
    }                                                                                       \
  }
MS_CONTACT_STEP_KERNELS(MS_CUDA_STEP_KERNEL)
#undef MS_CUDA_STEP_KERNEL

// The scan `p.scan` names in one block; see contact_step.metal.
__global__ void step_scan_kernel(kernels::ContactStepBindings b, kernels::ContactStepParams p) {
  using Scan = cub::BlockScan<unsigned, block_size>;
  __shared__ typename Scan::TempStorage scratch;
  if (kernels::step_gated(b)) return;
  const auto scan = kernels::step_scan(b, p);
  const auto lane = threadIdx.x;
  unsigned carry = 0;
  for (std::size_t base = 0; base < scan.count; base += block_size) {
    const auto index = base + lane;
    const auto value = index < scan.count ? scan.input[index] : 0U;
    unsigned prefix, total;
    Scan(scratch).InclusiveSum(value, prefix, total);
    if (index < scan.count) scan.output[index] = carry + prefix;
    carry += total;
    __syncthreads();
  }
  __syncthreads();
  if (lane == 0) {
    kernels::step_scan_total(b, p, scan);
  }
}

__device__ void tree_blocks(float4* lanes, unsigned int lane, unsigned int count,
                            unsigned int limit) {
  const unsigned int position = lane % width;
  for (unsigned int stride = width / 2; stride > 0; stride /= 2) {
    if (stride >= limit) {
      continue;
    }
    if (position < stride && position + stride < count) {
      lanes[lane] = kernels::contact_terms_combine(lanes[lane], lanes[lane + stride]);
    }
    __syncthreads();
  }
}

__device__ unsigned int block_count_of(unsigned int block, unsigned int total) {
  const unsigned int first = block * width;
  return first >= total ? 0 : min(width, total - first);
}

// Sums `count` values of `partials` from `base` level by level, each level
// after the last, and returns the sum.
__device__ float4 sum_levels(float4* lanes, float4* partials, unsigned int base,
                             unsigned int count) {
  const unsigned int lane = threadIdx.x;
  const unsigned int per_pass = blockDim.x / width;
  while (count > 1) {
    const unsigned int next = base + count;
    const unsigned int chunks = (count + width - 1) / width;
    for (unsigned int first = 0; first < chunks; first += per_pass) {
      const unsigned int chunk = first + lane / width;
      const unsigned int index = chunk * width + lane % width;
      lanes[lane] = index < count ? partials[base + index] : make_float4(0.0F, 0.0F, 0.0F, 0.0F);
      __syncthreads();
      tree_blocks(lanes, lane, block_count_of(chunk, count), block_count_of(first, count));
      if (lane % width == 0 && chunk < chunks) {
        partials[next + chunk] = lanes[lane];
      }
      __syncthreads();
    }
    base = next;
    count = chunks;
  }
  return partials[base];
}

__device__ float4 group_terms(float4* lanes, const kernels::ContactStepBindings& b,
                              const kernels::ContactSolveData& solve, unsigned int current,
                              kernels::ContactSolveMove move, bool initial) {
  float* multipliers[2] = {b.multipliers, b.multipliers_next};
  float* gaps[2] = {b.gaps, b.gaps_next};
  const unsigned int next = 1 - current;
  const unsigned int lane = threadIdx.x;
  const unsigned int per_pass = blockDim.x / width;
  const unsigned int block_count = (solve.row_count + width - 1) / width;
  for (unsigned int first = 0; first < block_count; first += per_pass) {
    const unsigned int block = first + lane / width;
    const unsigned int row = block * width + lane % width;
    float4 terms = make_float4(0.0F, 0.0F, 0.0F, 0.0F);
    if (row < solve.row_count) {
      terms = initial ? kernels::contact_row_initial(row, b.rows, b.response, multipliers[current],
                                                     gaps[current], solve)
                      : kernels::contact_row_step(row, b.rows, b.response, multipliers[current],
                                                  gaps[current], multipliers[next], gaps[next],
                                                  move, solve);
    }
    lanes[lane] = terms;
    __syncthreads();
    tree_blocks(lanes, lane, block_count_of(block, solve.row_count),
                block_count_of(first, solve.row_count));
    if (lane % width == 0 && block < block_count) {
      b.terms[block] = lanes[lane];
    }
    __syncthreads();
  }
  return sum_levels(lanes, b.terms, 0, block_count);
}

__global__ void __launch_bounds__(group_threads)
    step_solve_group_kernel(kernels::ContactStepBindings b, kernels::ContactStepParams p) {
  __shared__ float4 lanes[group_threads];
  __shared__ kernels::ContactSolveState progress;
  if (kernels::step_gated(b)) {
    return;
  }
  const auto solve = kernels::step_solve_data(b, p);
  const auto max_iterations = kernels::step_solve_iterations(b, p);
  const float first_step_length = kernels::step_word_float(b, MS_STEP_FIRST_STEP);
  float* multipliers[2] = {b.multipliers, b.multipliers_next};
  float* gaps[2] = {b.gaps, b.gaps_next};
  const unsigned int lane = threadIdx.x;
  const unsigned int threads = blockDim.x;
  const kernels::ContactSolveMove still{0.0F, 0.0F, 0, 0};
  for (unsigned int body = lane; body < solve.body_count; body += threads) {
    b.response[body] =
        kernels::contact_respond_body(body, b.rows, b.bodies, b.multipliers, b.gaps, still, 0,
                                      b.incidence_offsets, b.incidence_entries, solve);
  }
  __syncthreads();
  if (solve.row_count == 0) {
    if (lane == 0) {
      kernels::ContactSolveState value{};
      kernels::contact_record_step(value, make_float4(0.0F, 0.0F, 0.0F, 0.0F), solve, 1,
                                   first_step_length, 0);
      b.solve_state[0] = value;
    }
    return;
  }
  auto sums = group_terms(lanes, b, solve, 0, still, true);
  if (lane == 0) {
    kernels::ContactSolveState value{};
    kernels::contact_record_step(value, sums, solve, 1, first_step_length, max_iterations);
    progress = value;
  }
  __syncthreads();
  unsigned int current = 0;
  while (progress.done == 0) {
    const auto move = kernels::contact_solve_move(progress);
    for (unsigned int body = lane; body < solve.body_count; body += threads) {
      b.response[body] =
          kernels::contact_respond_body(body, b.rows, b.bodies, multipliers[current], gaps[current],
                                        move, 1, b.incidence_offsets, b.incidence_entries, solve);
    }
    __syncthreads();
    sums = group_terms(lanes, b, solve, current, move, false);
    if (lane == 0) {
      kernels::ContactSolveState value = progress;
      kernels::contact_record_step(value, sums, solve, 0, 0.0F, max_iterations);
      progress = value;
    }
    __syncthreads();
    current = 1 - current;
  }
  if (lane == 0) {
    b.solve_state[0] = progress;
  }
}

__global__ void step_solve_respond_kernel(kernels::ContactStepBindings b,
                                          kernels::ContactStepParams p) {
  const auto solve = kernels::step_solve_data(b, p);
  const unsigned int body = blockIdx.x * blockDim.x + threadIdx.x;
  if (body >= solve.body_count || kernels::step_gated(b) ||
      (p.project != 0 && b.solve_state[0].done != 0)) {
    return;
  }
  float* multipliers = p.output == 0 ? b.multipliers : b.multipliers_next;
  float* gaps = p.output == 0 ? b.gaps : b.gaps_next;
  b.response[body] = kernels::contact_respond_body(
      body, b.rows, b.bodies, multipliers, gaps, kernels::contact_solve_move(b.solve_state[0]),
      p.project, b.incidence_offsets, b.incidence_entries, solve);
}

__global__ void step_solve_rows_kernel(kernels::ContactStepBindings b,
                                       kernels::ContactStepParams p) {
  __shared__ float4 lanes[width];
  if (kernels::step_gated(b) || (p.project != 0 && b.solve_state[0].done != 0)) {
    return;
  }
  const auto solve = kernels::step_solve_data(b, p);
  float* multipliers[2] = {b.multipliers, b.multipliers_next};
  float* gaps[2] = {b.gaps, b.gaps_next};
  const unsigned int current = p.output;
  const unsigned int next = 1 - current;
  const unsigned int lane = threadIdx.x;
  // The row hint sizes the launch only. Visit every live reduction block
  // even after refinement adds rows, keeping the original reduction order.
  const auto blocks = (solve.row_count + width - 1) / width;
  for (unsigned block = blockIdx.x; block < blocks; block += gridDim.x) {
    const unsigned int row = block * width + lane;
    float4 terms = make_float4(0.0F, 0.0F, 0.0F, 0.0F);
    if (row < solve.row_count) {
      terms = p.project == 0
                  ? kernels::contact_row_initial(row, b.rows, b.response, multipliers[current],
                                                 gaps[current], solve)
                  : kernels::contact_row_step(row, b.rows, b.response, multipliers[current],
                                              gaps[current], multipliers[next], gaps[next],
                                              kernels::contact_solve_move(b.solve_state[0]), solve);
    }
    lanes[lane] = terms;
    __syncthreads();
    const unsigned int count = block_count_of(block, solve.row_count);
    tree_blocks(lanes, lane, count, count);
    if (lane == 0) {
      b.terms[block] = lanes[0];
    }
    __syncthreads();
  }
}

__global__ void step_solve_record_kernel(kernels::ContactStepBindings b,
                                         kernels::ContactStepParams p) {
  __shared__ float4 lanes[group_threads];
  if (kernels::step_gated(b)) {
    // The round status reports the failure or overflow. Stop the host poll
    // even when no iteration was allowed to initialize the solve state.
    if (threadIdx.x == 0 && p.project == 0) b.solve_state[0].done = 1;
    return;
  }
  if (p.project != 0) {
    const int done = __syncthreads_or(
        threadIdx.x == 0 && b.solve_state[0].done != 0);
    if (done) return;
  }
  const auto solve = kernels::step_solve_data(b, p);
  const unsigned int count = (solve.row_count + width - 1) / width;
  const auto sums = count ? sum_levels(lanes, b.terms, 0, count) : make_float4(0, 0, 0, 0);
  if (threadIdx.x == 0) {
    kernels::ContactSolveState value = b.solve_state[0];
    kernels::contact_record_step(value, sums, solve, p.project == 0 ? 1 : 0,
                                 kernels::step_word_float(b, MS_STEP_FIRST_STEP),
                                 kernels::step_solve_iterations(b, p));
    b.solve_state[0] = value;
  }
}

#if defined(MICROSIMULATOR_CUDA_EXPERIMENTAL_SOLVE_LOOP)
// Keep the solve's stopping decision on the stream. The record kernel still
// checks every iteration, including the initial residual and gated rounds.
__global__ void step_solve_condition_kernel(kernels::ContactStepBindings b,
                                            cudaGraphConditionalHandle condition) {
  cudaGraphSetConditional(condition, b.solve_state[0].done == 0);
}

// Buffer growth resets both cached loops before any binding changes.
class SolveLoop {
 public:
  SolveLoop() = default;
  SolveLoop(const SolveLoop&) = delete;
  SolveLoop& operator=(const SolveLoop&) = delete;
  ~SolveLoop() {
    reset();
  }

  void reset() noexcept {
    if (exec_) cudaGraphExecDestroy(exec_);
    exec_ = nullptr;
  }

  bool run(cudaStream_t stream, kernels::ContactStepBindings b, kernels::ContactStepParams p,
           unsigned row_blocks) {
    if (unsupported_) return false;
    if (exec_ && (rows_ != row_blocks || std::memcmp(&key_, &p, sizeof(p)) != 0)) reset();
    if (!exec_) {
      cudaGraph_t graph{};
      check_cuda(cudaGraphCreate(&graph, 0), "create CUDA solve graph");
      cudaGraphConditionalHandle condition{};
      auto status = cudaGraphConditionalHandleCreate(&condition, graph, 0, 0);
      if (status == cudaSuccess) {
        status = build(graph, b, p, row_blocks, condition);
      }
      if (status == cudaSuccess) status = cudaGraphInstantiate(&exec_, graph, 0);
      cudaGraphDestroy(graph);
      if (status == cudaErrorNotSupported || status == cudaErrorCallRequiresNewerDriver) {
        cudaGetLastError();
        unsupported_ = true;
        return false;
      }
      check_cuda(status, "instantiate CUDA contact solve loop");
      key_ = p;
      rows_ = row_blocks;
    }
    check_cuda(cudaGraphLaunch(exec_, stream), "launch CUDA contact solve loop");
    return true;
  }

 private:
  static cudaError_t build(cudaGraph_t graph, kernels::ContactStepBindings b,
                           kernels::ContactStepParams p, unsigned row_blocks,
                           cudaGraphConditionalHandle condition) {
    cudaGraphNode_t last{};
    auto add = [&](void* kernel, unsigned grid, unsigned threads, void** args) {
      cudaKernelNodeParams node{};
      node.func = kernel;
      node.gridDim = dim3(grid);
      node.blockDim = dim3(threads);
      node.kernelParams = args;
      const auto prev = last;
      return cudaGraphAddKernelNode(&last, graph, prev ? &prev : nullptr, prev ? 1 : 0, &node);
    };
    void* args[] = {&b, &p};
    void* test[] = {&b, &condition};
    auto iteration = [&] {
      auto status = add(reinterpret_cast<void*>(step_solve_respond_kernel),
                        blocks(std::max(p.cell_count, 1u)), block_size, args);
      if (status != cudaSuccess) return status;
      status = add(reinterpret_cast<void*>(step_solve_rows_kernel), row_blocks, width, args);
      if (status != cudaSuccess) return status;
      return add(reinterpret_cast<void*>(step_solve_record_kernel), 1, group_threads, args);
    };
    p.project = 0;
    p.output = 0;
    auto status = iteration();
    if (status != cudaSuccess) return status;
    status = add(reinterpret_cast<void*>(step_solve_condition_kernel), 1, 1, test);
    if (status != cudaSuccess) return status;

    cudaGraphNodeParams loop{};
    loop.type = cudaGraphNodeTypeConditional;
    loop.conditional.handle = condition;
    loop.conditional.type = cudaGraphCondTypeWhile;
    loop.conditional.size = 1;
    cudaGraphNode_t node{};
#if CUDART_VERSION >= 13000
    status = cudaGraphAddNode(&node, graph, &last, nullptr, 1, &loop);
#else
    status = cudaGraphAddNode(&node, graph, &last, 1, &loop);
#endif
    if (status != cudaSuccess) return status;
    graph = loop.conditional.phGraph_out[0];
    last = nullptr;
    p.project = 1;
    // Two iterations keep the ping-pong buffers in phase. The existing
    // done guards suppress all writes after an odd final iteration.
    for (unsigned i = 0; i < 2; ++i) {
      p.output = i;
      status = iteration();
      if (status != cudaSuccess) return status;
    }
    return add(reinterpret_cast<void*>(step_solve_condition_kernel), 1, 1, test);
  }

  cudaGraphExec_t exec_{};
  kernels::ContactStepParams key_{};
  unsigned rows_{};
  bool unsupported_{};
};
#endif
// The stream owns every staged byte until the next synchronous read. Retain
struct PinnedPage {
  std::byte* data{};
  std::size_t capacity;
  explicit PinnedPage(std::size_t size) : capacity(size) {
    check_cuda(cudaMallocHost(reinterpret_cast<void**>(&data), size),
               "CUDA contact staging allocation failed");
  }
  PinnedPage(const PinnedPage&) = delete;
  PinnedPage& operator=(const PinnedPage&) = delete;
  ~PinnedPage() {
    static_cast<void>(cudaFreeHost(data));
  }
};

class CudaContactStepDevice final : public ContactDevice {
 public:
  CudaContactStepDevice(cudaStream_t stream, CellKernelState& cells, const DepthFlowState& flow)
      : flow_(flow), cells_(cells), stream_(stream) {
  }

  CudaContactStepDevice(const CudaContactStepDevice&) = delete;
  CudaContactStepDevice& operator=(const CudaContactStepDevice&) = delete;
  ~CudaContactStepDevice() override {
    for (auto& graph : solve_graphs_) graph.reset();
#if defined(MICROSIMULATOR_CUDA_EXPERIMENTAL_SOLVE_LOOP)
    for (auto& loop : solve_loops_) loop.reset();
#endif
    round_graph_.reset();
    for (auto* buffer : buffers_) {
      if (buffer != nullptr) {
        static_cast<void>(cudaFree(buffer));
      }
    }
  }

  detail::ContactTransaction* begin_transaction() override {
    transactional_ = true;
    return &transaction_;
  }

  void end_transaction(bool commit) noexcept override {
    // A locally accepted substep can still fail during chemistry or reporting.
    // On rejection the next attempt must bind the original host columns again.
    transactional_ = false;
    if (commit) {
      // Preserve the accepted host snapshot until the next step commits.
      // A rejected trial may already have overwritten its own staging area.
      if (transaction_.pending()) std::swap(readbacks_, accepted_readbacks_);
      for (auto& result : results_)
        if (result.snapshot == Snapshot::candidate) result.snapshot = Snapshot::accepted;
    } else {
      results_ = {};
      results_valid_ = false;
    }
  }

  ContactGeometry rate_geometry(const CellGeometryView& geometry) const override {
    return match_geometry(geometry, false);
  }

  bool reuse_geometry(const CellGeometryView& geometry) override {
    if (!match_geometry(geometry, true).centers) return false;
    for (const auto key : {StepBuffer::base_centers, StepBuffer::base_axes})
      results_[static_cast<std::size_t>(key)].snapshot = Snapshot::matched;
    results_valid_ = false;
    return true;
  }

  // Compare the actual consumed bits, including signed zeros. A host edit,
  // rollback or normalization can change values without changing slot count.
  ContactGeometry match_geometry(const CellGeometryView& g, bool directions) const {
    const auto c = static_cast<std::size_t>(StepBuffer::base_centers);
    const auto a = static_cast<std::size_t>(StepBuffer::base_axes);
    if (!g.size()) return {};
    for (auto key : {c, a}) {
      const auto snapshot = results_[key].snapshot;
      if ((snapshot != Snapshot::accepted && (directions || snapshot != Snapshot::candidate)) ||
          results_[key].size != g.size() * sizeof(float4))
        return {};
    }
    // During a deferred run, Simulation gates all structural edits and host
    // geometry reads. Host positions in g still describe an earlier step.
    if (!transaction_.pending()) {
      for (std::size_t i = 0; i < g.size(); ++i) {
        const float4 center{g.position_x[i], g.position_y[i], g.position_z[i], g.lengths[i]};
        const auto offset = i * sizeof(float4);
        if (std::memcmp(results_[c].data + offset, &center, sizeof(center))) return {};
        const auto* axis = results_[a].data + offset;
        if (directions) {
          const float4 expected{g.direction_x[i], g.direction_y[i], g.direction_z[i], g.radii[i]};
          if (std::memcmp(axis, &expected, sizeof(expected))) return {};
        } else if (std::memcmp(axis + offsetof(float4, w), &g.radii[i], sizeof(float)))
          return {};
      }
    }
    return {static_cast<const float4*>(buffers_[c]),
            static_cast<const float4*>(buffers_[static_cast<std::size_t>(StepBuffer::trial_axes)])};
  }

  bool prepare_environment(const SignalGrid& grid, const DepositCells& cells,
                           detail::ContactEnvironmentParameters feedback) override {
    flush();
    results_valid_ = false;
    reserve(StepBuffer::crowding, cells.size() * sizeof(float), false);
    reserve(StepBuffer::fluid_given, cells.size() * sizeof(float4), false);
    // The grid revision changes on field replacement, even at fixed shape.
    // Ordinary contact uploads can also replace these buffers between calls.
    if (face_revision_ != grid.revision()) {
      const auto& spec = detail::GridAccess::metadata(grid);
      const float* resident = flow_.resident_field(grid);
      const auto faces = [&](StepBuffer buffer, std::size_t count, auto member) {
        const auto bytes = count * sizeof(float);
        reserve(buffer, bytes, false);
        if (resident) {
          const auto index = static_cast<std::size_t>(buffer);
          cached_[index].clear();
          face_revision_ = 0;
          check_cuda(
              cudaMemcpyAsync(buffers_[index], resident, bytes, cudaMemcpyDeviceToDevice, stream_),
              "failed to bind reconstructed contact velocities");
          resident += count;
        } else {
          upload(buffer, ((*grid.spec().velocity_field).*member).data(), bytes, 0);
        }
      };
      faces(StepBuffer::x_faces, spec.x_face_count(), &SignalGridVelocityField::x_faces);
      faces(StepBuffer::y_faces, spec.y_face_count(), &SignalGridVelocityField::y_faces);
      faces(StepBuffer::z_faces, spec.z_face_count(), &SignalGridVelocityField::z_faces);
    }
    reserve(StepBuffer::status, MS_STEP_WORDS * sizeof(unsigned), false);
    check_cuda(cudaMemsetAsync(bindings_.status, 0, MS_STEP_WORDS * sizeof(unsigned), stream_),
               "failed to initialize CUDA contact status");
    const EnvironmentBuffers environment{bindings_.x_faces,
                                         bindings_.y_faces,
                                         bindings_.z_faces,
                                         bindings_.fluid_given,
                                         bindings_.crowding,
                                         feedback.hindrance,
                                         feedback.max_volume_fraction,
                                         bindings_.status + MS_STEP_ENVIRONMENT_ERROR};
    static_cast<void>(deposit_biomass(cells_, detail::GridAccess::metadata(grid), cells,
                                      {.averaging_radius = feedback.averaging_radius}, stream_,
                                      &environment));
    face_revision_ = grid.revision();
    environment_pending_ = true;
    return true;
  }

  void finish_environment() override {
    if (!environment_pending_) return;
    std::array<std::uint32_t, MS_STEP_WORDS> words{};
    download(StepBuffer::status, words.data(), sizeof(words));
  }

  void reserve(StepBuffer buffer, std::size_t bytes, bool preserve) override {
    const auto index = static_cast<std::size_t>(buffer);
    bytes = std::max<std::size_t>(bytes, 16);
    if (sizes_[index] >= bytes) {
      return;
    }
    bytes = contact_capacity(bytes);
    flush();
    results_valid_ = false;
    for (auto& graph : solve_graphs_) graph.reset();
#if defined(MICROSIMULATOR_CUDA_EXPERIMENTAL_SOLVE_LOOP)
    for (auto& loop : solve_loops_) loop.reset();
#endif
    round_graph_.reset();
    cached_[index].clear();
    results_[index] = {};
    if (is_face(buffer)) face_revision_ = 0;
    void* replacement = nullptr;
    check_cuda(cudaMalloc(&replacement, bytes), "failed to allocate a CUDA contact step buffer");
    check_cuda(cudaMemsetAsync(replacement, 0, bytes, stream_),
               "failed to clear a CUDA contact step buffer");
    if (preserve && buffers_[index] != nullptr) {
      check_cuda(cudaMemcpyAsync(replacement, buffers_[index], sizes_[index],
                                 cudaMemcpyDeviceToDevice, stream_),
                 "failed to copy a CUDA contact step buffer");
    }
    check_cuda(cudaStreamSynchronize(stream_), "CUDA contact step buffer copy failed");
    if (buffers_[index] != nullptr) {
      check_cuda(cudaFree(buffers_[index]), "failed to free a CUDA contact step buffer");
    }
    buffers_[index] = replacement;
    sizes_[index] = bytes;
    bind();
  }

  void upload(StepBuffer buffer, const void* data, std::size_t bytes, std::size_t offset) override {
    const auto index = static_cast<std::size_t>(buffer);
    if (offset > sizes_[index] || bytes > sizes_[index] - offset) {
      throw std::out_of_range("contact step upload exceeds its buffer");
    }
    if (!bytes) return;
    flush();
    results_valid_ = false;
    // A successful finish already copied these exact device bytes to pinned
    // memory. Consume the snapshot once, before a new attempt can mutate the
    // buffers. Compare by slot: edits, rollback and host axis normalization
    // can change the geometry without changing the number of cells.
    auto& result = results_[index];
    if (result.snapshot == Snapshot::accepted && !offset && result.size == bytes &&
        std::memcmp(result.data, data, bytes) == 0) {
      result.snapshot = Snapshot::matched;
      return;
    }
    result.snapshot = Snapshot::none;
    auto& previous = cached_[index];
    const bool stable = offset == 0 && (buffer == StepBuffer::constraints ||
                                        buffer == StepBuffer::solid || buffer == StepBuffer::ids ||
                                        buffer == StepBuffer::fixed_cells || is_face(buffer));
    if (stable && previous.size() == bytes && std::memcmp(previous.data(), data, bytes) == 0)
      return;
    if (is_face(buffer)) face_revision_ = 0;
    previous.clear();
    const auto* source = transfers_.stage(data, bytes);
    check_cuda(cudaMemcpyAsync(static_cast<std::byte*>(buffers_[index]) + offset, source, bytes,
                               cudaMemcpyHostToDevice, stream_),
               "failed to upload a CUDA contact step buffer");
    if (stable || (transactional_ && buffer == StepBuffer::cell_rates)) {
      const auto* begin = static_cast<const std::byte*>(data);
      previous.assign(begin, begin + bytes);
    }
  }

  bool finish_round(const microsimulator::device::ContactStepParams& p, std::uint32_t count,
                    std::uint32_t* words, bool forces_only) override {
    run(StepKernel::accept, count, p);
    run(StepKernel::accept_commit, 1, p);
    read(StepBuffer::status, words, MS_STEP_WORDS * sizeof(unsigned), p.cell_count, forces_only);
    return true;
  }

  void download(StepBuffer buffer, void* data, std::size_t bytes) override {
    read(buffer, data, bytes, 0);
  }

  void read(StepBuffer buffer, void* data, std::size_t bytes, unsigned final_cells,
            bool forces_only = false) {
    const auto index = static_cast<std::size_t>(buffer);
    if (bytes > sizes_[index]) {
      throw std::out_of_range("contact step download exceeds its buffer");
    }
    flush();
    // finish() requests hydro first, then five more arrays of the same cell count.
    // Stage them together, preserving the synchronous single-buffer interface.
    if (results_valid_ && results_[index].size == bytes && bytes) {
      std::memcpy(data, results_[index].data, bytes);
      return;
    }
    results_valid_ = false;
    const bool batch =
        final_cells || (buffer == StepBuffer::hydro && bytes && bytes % sizeof(float4) == 0);
    if (batch) {
      const auto cells = final_cells ? final_cells : bytes / sizeof(float4);
      const auto queue = [&](StepBuffer key, std::size_t element_size, unsigned mask = 0) {
        const auto slot = static_cast<std::size_t>(key);
        if (cells > sizes_[slot] / element_size) return;
        const auto size = cells * element_size;
        auto* dest = readbacks_.allocate(size);
        // Skip a transfer only when this exact staging region still holds
        // the step's input and no move changed it before the final accept.
        auto& result = results_[slot];
        if (!final_cells && mask && !(geometry_changes_ & mask) &&
            result.snapshot == Snapshot::matched && result.data == dest && result.size == size)
          return;
        check_cuda(cudaMemcpyAsync(dest, buffers_[slot], size, cudaMemcpyDeviceToHost, stream_),
                   "failed to stage CUDA contact results");
        result = {dest, size};
      };
      queue(StepBuffer::hydro, sizeof(float4));
      if (forces_only) {
        results_[static_cast<std::size_t>(StepBuffer::fluid_drag)] = {};
        results_[static_cast<std::size_t>(StepBuffer::accepted_response)] = {};
      } else {
        queue(StepBuffer::fluid_drag, sizeof(float4));
      }
      queue(StepBuffer::base_centers, sizeof(float4), centers_changed);
      queue(StepBuffer::base_axes, sizeof(float4), axes_changed);
      if (!forces_only)
        queue(StepBuffer::accepted_response, sizeof(microsimulator::device::ContactResponse));
      if (transactional_) {
        const auto slot = static_cast<std::size_t>(StepBuffer::cell_rates);
        results_[slot] = {cached_[slot].data(), cached_[slot].size()};
      } else {
        queue(StepBuffer::cell_rates, sizeof(float4));
      }
    }
    if (!batch || final_cells) {
      check_cuda(cudaMemcpyAsync(data, buffers_[index], bytes, cudaMemcpyDeviceToHost, stream_),
                 "failed to download a CUDA contact step buffer");
    }
    const auto status = cudaStreamSynchronize(stream_);
    if (status != cudaSuccess) {
      environment_pending_ = false;
      face_revision_ = 0;
      results_ = {};
      for (auto& entry : cached_) entry.clear();
      check_cuda(status, "CUDA contact step failed");
    }
    if (batch) readbacks_.reset();
    if (final_cells && !accepted_trial(static_cast<const unsigned*>(data))) {
      // Never expose speculative readbacks, including to a later retry.
      results_ = {};
    } else if (batch) {
      // No result is reusable until the entire batch has succeeded.
      for (const auto key :
           {StepBuffer::base_centers, StepBuffer::base_axes, StepBuffer::cell_rates})
        results_[static_cast<std::size_t>(key)].snapshot =
            transactional_ ? Snapshot::candidate : Snapshot::accepted;
      if (transactional_) {
        auto bytes_of = [&](StepBuffer key) {
          const auto& result = results_[static_cast<std::size_t>(key)];
          return std::span<std::byte>(result.data, result.size);
        };
        transaction_.bind(bytes_of(StepBuffer::base_centers), bytes_of(StepBuffer::base_axes),
                          bytes_of(StepBuffer::cell_rates));
      }
      results_valid_ = true;
      if (!final_cells) std::memcpy(data, results_[index].data, bytes);
    }
    transfers_.reset();
    if (buffer == StepBuffer::status && bytes == MS_STEP_WORDS * sizeof(unsigned)) {
      const auto* words = static_cast<const std::uint32_t*>(data);
      geometry_changes_ = words[MS_STEP_GEOMETRY_CHANGED];
      if (!environment_pending_) return;
      environment_pending_ = false;
      const auto error = words[MS_STEP_ENVIRONMENT_ERROR];
      if (error & EnvironmentBuffers::no_support) detail::check_deposit_status({&error, 1});
      if (error & EnvironmentBuffers::invalid_crowding)
        throw std::invalid_argument("the crowding of a cell must be finite and not negative");
    }
  }

  void run(StepKernel kernel, std::uint32_t count,
           const microsimulator::device::ContactStepParams& params) override {
    if (count == 0) {
      return;
    }
    pending_.push_back({Action::kernel, kernel, count, as_cuda(params)});
  }

  void scan(const microsimulator::device::ContactStepParams& params) override {
    pending_.push_back({Action::scan, StepKernel::count, 0, as_cuda(params)});
  }

  void solve(const microsimulator::device::ContactStepParams& params,
             std::uint32_t rows_hint) override {
    const auto p = as_cuda(params);
    if (rows_hint <= group_rows) {
      pending_.push_back({Action::solve, StepKernel::count, 0, p});
      return;
    }
    flush();
    const auto row_blocks = (rows_hint + width - 1) / width;
#if defined(MICROSIMULATOR_CUDA_EXPERIMENTAL_SOLVE_LOOP)
    if (solve_loops_[p.probe != 0].run(stream_, bindings_, p, row_blocks)) return;
#endif
    auto step = p;
    const auto launch = [&] {
      step_solve_respond_kernel<<<blocks(std::max<std::uint32_t>(p.cell_count, 1)), block_size, 0,
                                  stream_>>>(bindings_, step);
      step_solve_rows_kernel<<<row_blocks, width, 0, stream_>>>(bindings_, step);
      step_solve_record_kernel<<<1, group_threads, 0, stream_>>>(bindings_, step);
      check_cuda(cudaGetLastError(), "failed to launch the CUDA contact step solve");
    };
    step.output = 0;
    step.project = 0;
    launch();
    // Warm starts often satisfy the tolerance already. Check the initial
    // residual before submitting any projected iterations.
    const auto done = [&] {
      microsimulator::device::ContactSolveState state{};
      download(StepBuffer::solve_state, &state, sizeof(state));
      return state.done != 0;
    };
    if (done()) return;

    static_assert(solve_batch % 2 == 0);
    step.project = 1;
    const auto project = [&] {
      for (std::uint32_t i = 0; i < solve_batch; ++i) {
        step.output = i % 2;
        launch();
      }
    };
    // Avoid graph setup for a solve that finishes in one batch.
    project();
    // Rotation probes and full solves alternate with different iteration
    // limits. Keep their graphs separate and poll less often on long solves.
    auto& graph = solve_graphs_[p.probe != 0];
    unsigned batches = 1;
    while (!done()) {
      for (unsigned i = 0; i < batches; ++i) {
        graph.run(stream_, project, p, row_blocks);
      }
      batches = std::min(4U, 2 * batches);
    }
  }

 private:
  enum class Action { kernel, scan, solve };
  struct Dispatch {
    Action action;
    StepKernel kernel;
    std::uint32_t count;
    kernels::ContactStepParams params;
    bool operator==(const Dispatch& rhs) const noexcept {
      return action == rhs.action && kernel == rhs.kernel && count == rhs.count &&
             std::memcmp(&params, &rhs.params, sizeof(params)) == 0;
    }
  };

  void submit(const Dispatch& command) {
    const auto& [action, kernel, count, p] = command;
    if (action == Action::solve) {
      step_solve_group_kernel<<<1, group_threads, 0, stream_>>>(bindings_, p);
      check_cuda(cudaGetLastError(), "failed to launch CUDA contact solve");
      return;
    }
    if (action == Action::scan) {
      step_scan_kernel<<<1, block_size, 0, stream_>>>(bindings_, p);
      check_cuda(cudaGetLastError(), "failed to launch CUDA contact scan");
      return;
    }
    switch (kernel) {
#define MS_CUDA_STEP_CASE(name, extent)                                                   \
  case StepKernel::name:                                                                  \
    step_##name##_kernel<<<blocks(count), block_size, 0, stream_>>>(bindings_, p, count); \
    break;
      MS_CONTACT_STEP_KERNELS(MS_CUDA_STEP_CASE)
#undef MS_CUDA_STEP_CASE
      case StepKernel::count:
        throw std::invalid_argument("contact step kernel is invalid");
    }
    check_cuda(cudaGetLastError(), "failed to launch a CUDA contact step kernel");
  }

  // The shared driver supplies a round one dispatch at a time. Defer only
  // until its next transfer or allocation, then replay identical long rounds.
  // The first execution of any changed sequence uses ordinary launches.
  void flush() {
    if (pending_.empty()) return;
    results_valid_ = false;
    const auto launch = [&] {
      for (const auto& command : pending_) submit(command);
    };
    try {
      if (pending_.size() < 8) {
        launch();
      } else if (previous_round_ == pending_) {
        round_graph_.run(stream_, launch);
      } else {
        round_graph_.reset();
        launch();
        previous_round_.swap(pending_);
      }
    } catch (...) {
      pending_.clear();
      throw;
    }
    pending_.clear();
  }
  std::vector<Dispatch> pending_, previous_round_;
  LaunchGraph round_graph_;
  std::array<LaunchGraph, 2> solve_graphs_;
#if defined(MICROSIMULATOR_CUDA_EXPERIMENTAL_SOLVE_LOOP)
  std::array<SolveLoop, 2> solve_loops_;
#endif
  [[nodiscard]] static kernels::ContactStepParams as_cuda(
      const microsimulator::device::ContactStepParams& params) {
    kernels::ContactStepParams result;
    std::memcpy(&result, &params, sizeof(result));
    return result;
  }

  void bind() {
#define MS_CUDA_STEP_BIND(name, type) \
  bindings_.name =                    \
      static_cast<decltype(bindings_.name)>(buffers_[static_cast<std::size_t>(StepBuffer::name)]);
    MS_CONTACT_STEP_BUFFERS(MS_CUDA_STEP_BIND)
#undef MS_CUDA_STEP_BIND
  }

  unsigned geometry_changes_{centers_changed | axes_changed};
  enum class Snapshot { none, candidate, accepted, matched };
  struct Result {
    std::byte* data{};
    std::size_t size{};
    Snapshot snapshot{};
  };
  std::array<Result, detail::step_buffer_count> results_{};
  detail::ContactTransaction transaction_;
  bool transactional_{};
  bool results_valid_{};
  // Upload staging (including flow preparation) must not overwrite the
  // accepted geometry before the next step compares its inputs.
  ContactTransfers<PinnedPage> transfers_, readbacks_, accepted_readbacks_;
  static bool is_face(StepBuffer buffer) {
    return buffer == StepBuffer::x_faces || buffer == StepBuffer::y_faces ||
           buffer == StepBuffer::z_faces;
  }
  bool environment_pending_{};
  std::uint64_t face_revision_{};
  const DepthFlowState& flow_;
  CellKernelState& cells_;
  std::array<std::vector<std::byte>, detail::step_buffer_count> cached_;
  cudaStream_t stream_;
  std::array<void*, detail::step_buffer_count> buffers_{};
  std::array<std::size_t, detail::step_buffer_count> sizes_{};
  kernels::ContactStepBindings bindings_{};
};

}  // namespace

std::unique_ptr<ContactDevice> make_contact_step_device(cudaStream_t stream, CellKernelState& cells,
                                                        const DepthFlowState& flow) {
  return std::make_unique<CudaContactStepDevice>(stream, cells, flow);
}

}  // namespace microsimulator::cuda
