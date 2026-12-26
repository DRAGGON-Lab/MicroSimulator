#include <cuda_runtime.h>

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <cub/block/block_scan.cuh>
#include <memory>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <vector>

#include "contact_transfers.hpp"
#include "core/contact_step_device.hpp"
#include "cuda_contact_step.cuh"
#include "cuda_graph.cuh"
#include "device_types.cuh"
#include "kernels/contact_step.cuh"

namespace microsimulator::cuda {
namespace {

namespace kernels = microsimulator::cuda::device;

using detail::StepBuffer;
using detail::StepKernel;

constexpr unsigned int block_size = 256;
constexpr unsigned int group_threads = 512;
constexpr unsigned int width = kernels::contact_reduction_width;
// The most rows the host lets the single-block solve take; above that, the
// solve runs a step at a time over the device, in a loop the device ends.
constexpr std::uint32_t group_rows = 4096;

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

#define MS_CUDA_STEP_KERNEL(name, extent)                                                   \
  __global__ void step_##name##_kernel(kernels::ContactStepBindings b,                      \
                                       kernels::ContactStepParams p, std::uint32_t count) { \
    const unsigned int index = blockIdx.x * blockDim.x + threadIdx.x;                       \
    if (index < count) {                                                                    \
      kernels::step_##name(index, b, p);                                                    \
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

// The kernels of the solve that runs a step at a time over the device. They
// read their parameters from device memory, so that one graph serves every
// solve of its launch size. `project` is zero to start the solve and one to
// take a step of it, from the multipliers that `current` selects.
__global__ void step_solve_respond_kernel(kernels::ContactStepBindings b,
                                          const kernels::ContactStepParams* params,
                                          unsigned int current, unsigned int project) {
  const auto& p = *params;
  const auto solve = kernels::step_solve_data(b, p);
  const unsigned int body = blockIdx.x * blockDim.x + threadIdx.x;
  if (body >= solve.body_count || kernels::step_gated(b) ||
      (project != 0 && b.solve_state[0].done != 0)) {
    return;
  }
  float* multipliers = current == 0 ? b.multipliers : b.multipliers_next;
  float* gaps = current == 0 ? b.gaps : b.gaps_next;
  b.response[body] = kernels::contact_respond_body(
      body, b.rows, b.bodies, multipliers, gaps, kernels::contact_solve_move(b.solve_state[0]),
      project, b.incidence_offsets, b.incidence_entries, solve);
}

// Each block takes every `gridDim.x`th reduction block, so the solve covers
// all its rows whatever number the launch was sized for.
__global__ void step_solve_rows_kernel(kernels::ContactStepBindings b,
                                       const kernels::ContactStepParams* params,
                                       unsigned int current, unsigned int project) {
  __shared__ float4 lanes[width];
  if (kernels::step_gated(b) || (project != 0 && b.solve_state[0].done != 0)) {
    return;
  }
  const auto solve = kernels::step_solve_data(b, *params);
  float* multipliers[2] = {b.multipliers, b.multipliers_next};
  float* gaps[2] = {b.gaps, b.gaps_next};
  const unsigned int next = 1 - current;
  const unsigned int lane = threadIdx.x;
  const unsigned int block_count = (solve.row_count + width - 1) / width;
  for (unsigned int block = blockIdx.x; block < block_count; block += gridDim.x) {
    const unsigned int row = block * width + lane;
    float4 terms = make_float4(0.0F, 0.0F, 0.0F, 0.0F);
    if (row < solve.row_count) {
      terms = project == 0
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

// Records a step, and tells the loop whether to take more. A gated round
// takes none: nothing in it would ever set `done`.
__global__ void step_solve_record_kernel(kernels::ContactStepBindings b,
                                         const kernels::ContactStepParams* params,
                                         unsigned int project, cudaGraphConditionalHandle more) {
  __shared__ float4 lanes[group_threads];
  __shared__ unsigned int ended;
  const unsigned int lane = threadIdx.x;
  // One thread decides for the block, since the same thread writes the state
  // that the decision reads.
  if (lane == 0) {
    ended = kernels::step_gated(b) || (project != 0 && b.solve_state[0].done != 0) ? 1U : 0U;
  }
  __syncthreads();
  if (ended != 0) {
    if (lane == 0) {
      cudaGraphSetConditional(more, 0);
    }
    return;
  }
  const auto& p = *params;
  const auto solve = kernels::step_solve_data(b, p);
  const unsigned int count = (solve.row_count + width - 1) / width;
  const auto sums =
      count == 0 ? make_float4(0.0F, 0.0F, 0.0F, 0.0F) : sum_levels(lanes, b.terms, 0, count);
  if (lane == 0) {
    kernels::ContactSolveState value = b.solve_state[0];
    kernels::contact_record_step(value, sums, solve, project == 0 ? 1 : 0,
                                 kernels::step_word_float(b, MS_STEP_FIRST_STEP),
                                 kernels::step_solve_iterations(b, p));
    b.solve_state[0] = value;
    cudaGraphSetConditional(more, value.done == 0 ? 1U : 0U);
  }
}

// The solve that runs a step at a time over the device, as a graph whose loop
// the device ends. The host enqueues it and waits for nothing. The graph holds
// the bindings and the launch size and is built again when either changes.
class SolveLoop {
 public:
  SolveLoop() = default;
  SolveLoop(const SolveLoop&) = delete;
  SolveLoop& operator=(const SolveLoop&) = delete;
  ~SolveLoop() {
    reset();
    if (params_ != nullptr) {
      static_cast<void>(cudaFree(params_));
    }
  }

  void reset() noexcept {
    if (graph_ != nullptr) {
      static_cast<void>(cudaGraphExecDestroy(graph_));
    }
    graph_ = nullptr;
  }

  // The device memory that the next solve reads its parameters from.
  [[nodiscard]] kernels::ContactStepParams* params() {
    if (params_ == nullptr) {
      check_cuda(cudaMalloc(&params_, sizeof(*params_)),
                 "failed to allocate the CUDA contact solve parameters");
    }
    return params_;
  }

  void run(cudaStream_t stream, const kernels::ContactStepBindings& bindings, std::uint32_t cells,
           std::uint32_t rows) {
    // Powers of two, so that a growing colony seldom needs another graph.
    const auto cell_blocks = std::bit_ceil(blocks(std::max<std::uint32_t>(cells, 1)));
    const auto row_blocks = std::bit_ceil((rows + width - 1) / width);
    if (graph_ != nullptr && (cell_blocks != cell_blocks_ || row_blocks != row_blocks_)) {
      reset();
    }
    if (graph_ == nullptr) {
      build(bindings, cell_blocks, row_blocks);
      cell_blocks_ = cell_blocks;
      row_blocks_ = row_blocks;
    }
    check_cuda(cudaGraphLaunch(graph_, stream), "failed to launch the CUDA contact solve");
  }

 private:
  void build(kernels::ContactStepBindings bindings, unsigned int cell_blocks,
             unsigned int row_blocks) {
    cudaGraph_t whole{};
    check_cuda(cudaGraphCreate(&whole, 0), "failed to create the CUDA contact solve graph");
    const std::unique_ptr<std::remove_pointer_t<cudaGraph_t>, decltype(&cudaGraphDestroy)> owner(
        whole, cudaGraphDestroy);
    cudaGraphConditionalHandle more{};
    check_cuda(cudaGraphConditionalHandleCreate(&more, whole, 0, 0),
               "failed to create the condition of the CUDA contact solve");

    const kernels::ContactStepParams* params = params_;
    const auto add_step = [&](cudaGraph_t graph, cudaGraphNode_t after, unsigned int current,
                              unsigned int project) {
      const auto add = [&](void* kernel, unsigned int grid, unsigned int threads,
                           void** arguments) {
        cudaKernelNodeParams node{};
        node.func = kernel;
        node.gridDim = dim3(grid);
        node.blockDim = dim3(threads);
        node.kernelParams = arguments;
        const auto previous = after;
        check_cuda(cudaGraphAddKernelNode(&after, graph, previous != nullptr ? &previous : nullptr,
                                          previous != nullptr ? 1 : 0, &node),
                   "failed to add a kernel to the CUDA contact solve");
      };
      void* step[] = {&bindings, &params, &current, &project};
      void* record[] = {&bindings, &params, &project, &more};
      add(reinterpret_cast<void*>(step_solve_respond_kernel), cell_blocks, block_size, step);
      add(reinterpret_cast<void*>(step_solve_rows_kernel), row_blocks, width, step);
      add(reinterpret_cast<void*>(step_solve_record_kernel), 1, group_threads, record);
      return after;
    };
    const auto start = add_step(whole, nullptr, 0, 0);

    cudaGraphNodeParams loop{};
    loop.type = cudaGraphNodeTypeConditional;
    loop.conditional.handle = more;
    loop.conditional.type = cudaGraphCondTypeWhile;
    loop.conditional.size = 1;
    cudaGraphNode_t node{};
#if CUDART_VERSION >= 13000
    check_cuda(cudaGraphAddNode(&node, whole, &start, nullptr, 1, &loop),
#else
    check_cuda(cudaGraphAddNode(&node, whole, &start, 1, &loop),
#endif
               "failed to add the loop of the CUDA contact solve");
    // Two steps leave the multipliers where the next turn starts from. The
    // second does nothing when the first ends the solve.
    auto* body = loop.conditional.phGraph_out[0];
    add_step(body, add_step(body, nullptr, 0, 1), 1, 1);
    check_cuda(cudaGraphInstantiate(&graph_, whole, 0), "failed to prepare the CUDA contact solve");
  }

  cudaGraphExec_t graph_{};
  kernels::ContactStepParams* params_{};
  unsigned int cell_blocks_{};
  unsigned int row_blocks_{};
};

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

class CudaContactStepDevice final : public detail::ContactStepDevice {
 public:
  explicit CudaContactStepDevice(cudaStream_t stream) : stream_(stream) {
  }

  CudaContactStepDevice(const CudaContactStepDevice&) = delete;
  CudaContactStepDevice& operator=(const CudaContactStepDevice&) = delete;
  ~CudaContactStepDevice() override {
    round_graph_.reset();
    solve_loop_.reset();
    for (auto* buffer : buffers_) {
      if (buffer != nullptr) {
        static_cast<void>(cudaFree(buffer));
      }
    }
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
    round_graph_.reset();
    solve_loop_.reset();
    cached_[index].clear();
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
    auto& previous = cached_[index];
    const bool stable =
        offset == 0 && (buffer == StepBuffer::constraints || buffer == StepBuffer::solid ||
                        buffer == StepBuffer::x_faces || buffer == StepBuffer::y_faces ||
                        buffer == StepBuffer::z_faces);
    if (stable && previous.size() == bytes && std::memcmp(previous.data(), data, bytes) == 0)
      return;
    previous.clear();
    const auto* source = transfers_.stage(data, bytes);
    check_cuda(cudaMemcpyAsync(static_cast<std::byte*>(buffers_[index]) + offset, source, bytes,
                               cudaMemcpyHostToDevice, stream_),
               "failed to upload a CUDA contact step buffer");
    if (stable) {
      const auto* begin = static_cast<const std::byte*>(data);
      previous.assign(begin, begin + bytes);
    }
  }

  void download(StepBuffer buffer, void* data, std::size_t bytes) override {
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
    const bool batch = buffer == StepBuffer::hydro && bytes && bytes % sizeof(float4) == 0;
    if (batch) {
      const auto cells = bytes / sizeof(float4);
      results_ = {};
      const auto queue = [&](StepBuffer key, std::size_t element_size) {
        const auto slot = static_cast<std::size_t>(key);
        if (cells > sizes_[slot] / element_size) return;
        const auto size = cells * element_size;
        auto* dest = transfers_.allocate(size);
        check_cuda(cudaMemcpyAsync(dest, buffers_[slot], size, cudaMemcpyDeviceToHost, stream_),
                   "failed to stage CUDA contact results");
        results_[slot] = {dest, size};
      };
      queue(StepBuffer::hydro, sizeof(float4));
      queue(StepBuffer::fluid_drag, sizeof(float4));
      queue(StepBuffer::base_centers, sizeof(float4));
      queue(StepBuffer::base_axes, sizeof(float4));
      queue(StepBuffer::accepted_response, sizeof(microsimulator::device::ContactResponse));
      queue(StepBuffer::cell_rates, sizeof(float4));
    } else {
      check_cuda(cudaMemcpyAsync(data, buffers_[index], bytes, cudaMemcpyDeviceToHost, stream_),
                 "failed to download a CUDA contact step buffer");
    }
    const auto status = cudaStreamSynchronize(stream_);
    if (status != cudaSuccess) {
      for (auto& entry : cached_) entry.clear();
      check_cuda(status, "CUDA contact step failed");
    }
    if (batch) {
      results_valid_ = true;
      std::memcpy(data, results_[index].data, bytes);
    }
    transfers_.reset();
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
    results_valid_ = false;
    check_cuda(cudaMemcpyAsync(solve_loop_.params(), transfers_.stage(&p, sizeof(p)), sizeof(p),
                               cudaMemcpyHostToDevice, stream_),
               "failed to upload the CUDA contact solve parameters");
    solve_loop_.run(stream_, bindings_, p.cell_count, rows_hint);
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
      if (pending_.size() < 16) {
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
  SolveLoop solve_loop_;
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

  struct Result {
    std::byte* data{};
    std::size_t size{};
  };
  std::array<Result, detail::step_buffer_count> results_{};
  bool results_valid_{};
  ContactTransfers<PinnedPage> transfers_;
  std::array<std::vector<std::byte>, detail::step_buffer_count> cached_;
  cudaStream_t stream_;
  std::array<void*, detail::step_buffer_count> buffers_{};
  std::array<std::size_t, detail::step_buffer_count> sizes_{};
  kernels::ContactStepBindings bindings_{};
};

}  // namespace

std::unique_ptr<detail::ContactStepDevice> make_contact_step_device(cudaStream_t stream) {
  return std::make_unique<CudaContactStepDevice>(stream);
}

}  // namespace microsimulator::cuda
