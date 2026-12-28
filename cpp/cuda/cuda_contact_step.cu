#include <cooperative_groups.h>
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

// Solves and scans run in blocks that wait for each other, so each block needs
// enough of the work to be worth the wait.
constexpr std::uint32_t items_per_block = 512;
// A typical number of contacts, which sizes the scans over them.
constexpr std::uint32_t contacts_per_cell = 4;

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

// Waits for every thread of the launch, after which all see what any wrote.
__device__ void meet() {
  if (gridDim.x == 1) {
    __syncthreads();
  } else {
    cooperative_groups::this_grid().sync();
  }
}

// The scan `p.scan` names. Each block scans its share of the values, from the
// sum of the shares before it.
__global__ void step_scan_kernel(kernels::ContactStepBindings b, kernels::ContactStepParams p) {
  using Scan = cub::BlockScan<unsigned, block_size>;
  __shared__ typename Scan::TempStorage scratch;
  if (kernels::step_gated(b)) return;
  const auto scan = kernels::step_scan(b, p);
  const std::size_t count = scan.count;
  const auto lane = threadIdx.x;
  const std::size_t stride = std::size_t{block_size} * gridDim.x;
  const std::size_t share = (count + stride - 1) / stride * block_size;
  const auto end_of = [&](std::size_t block) {
    const auto end = (block + 1) * share;
    return end < count ? end : count;
  };
  const auto begin = blockIdx.x * share;
  const auto end = end_of(blockIdx.x);
  unsigned prefix, total, carry = 0;
  if (gridDim.x > 1) {
    // Each share's sum waits in its last output until every block has read it.
    unsigned sum = 0;
    for (auto index = begin + lane; index < end; index += block_size) sum += scan.input[index];
    Scan(scratch).InclusiveSum(sum, prefix, total);
    if (lane == 0 && begin < end) scan.output[end - 1] = total;
    meet();
    sum = 0;
    for (std::size_t block = lane; block < blockIdx.x; block += block_size) {
      if (block * share < count) sum += scan.output[end_of(block) - 1];
    }
    Scan(scratch).InclusiveSum(sum, prefix, carry);
    meet();
  }
  for (auto base = begin; base < end; base += block_size) {
    const auto index = base + lane;
    const auto value = index < end ? scan.input[index] : 0U;
    Scan(scratch).InclusiveSum(value, prefix, total);
    if (index < end) scan.output[index] = carry + prefix;
    carry += total;
    __syncthreads();
  }
  if (lane == 0 && (count == 0 ? blockIdx.x == 0 : begin < end && end == count)) {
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

// The sum of the first `count` of `terms`, level by level, which every block
// returns. The blocks share out the levels too wide for one of them.
__device__ float4 sum_terms(float4* lanes, float4* terms, unsigned int count) {
  const unsigned int lane = threadIdx.x;
  const unsigned int per_pass = blockDim.x / width;
  const float4 none = make_float4(0.0F, 0.0F, 0.0F, 0.0F);
  while (count > blockDim.x) {
    const unsigned int chunks = (count + width - 1) / width;
    for (unsigned int first = blockIdx.x * per_pass; first < chunks;
         first += gridDim.x * per_pass) {
      const unsigned int chunk = first + lane / width;
      const unsigned int index = chunk * width + lane % width;
      lanes[lane] = index < count ? terms[index] : none;
      __syncthreads();
      tree_blocks(lanes, lane, block_count_of(chunk, count), block_count_of(first, count));
      if (lane % width == 0 && chunk < chunks) {
        terms[count + chunk] = lanes[lane];
      }
      __syncthreads();
    }
    meet();
    terms += count;
    count = chunks;
  }
  lanes[lane] = lane < count ? terms[lane] : none;
  __syncthreads();
  while (count > 1) {
    tree_blocks(lanes, lane, block_count_of(lane / width, count), min(width, count));
    const float4 chunk = lane < per_pass ? lanes[lane * width] : none;
    __syncthreads();
    lanes[lane] = chunk;
    __syncthreads();
    count = (count + width - 1) / width;
  }
  return lanes[0];
}

// The sum of every row's terms: of the starting multipliers with `initial`,
// and otherwise of the step `move` from the multipliers `current` selects.
__device__ float4 solve_terms(float4* lanes, const kernels::ContactStepBindings& b,
                              const kernels::ContactSolveData& solve, unsigned int current,
                              kernels::ContactSolveMove move, bool initial) {
  float* multipliers[2] = {b.multipliers, b.multipliers_next};
  float* gaps[2] = {b.gaps, b.gaps_next};
  const unsigned int next = 1 - current;
  const unsigned int lane = threadIdx.x;
  const unsigned int per_pass = blockDim.x / width;
  const unsigned int block_count = (solve.row_count + width - 1) / width;
  for (unsigned int first = blockIdx.x * per_pass; first < block_count;
       first += gridDim.x * per_pass) {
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
  meet();
  return sum_terms(lanes, b.terms, block_count);
}

// A whole solve. The blocks share out the cells and the rows of each
// iteration, and each follows the solve's progress for itself, from the same
// sums, so that a solve does not depend on how many blocks share it.
__global__ void __launch_bounds__(group_threads)
    step_solve_kernel(kernels::ContactStepBindings b, kernels::ContactStepParams p) {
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
  const auto respond = [&](unsigned int current, kernels::ContactSolveMove move,
                           unsigned int project) {
    for (unsigned int body = blockIdx.x * blockDim.x + lane; body < solve.body_count;
         body += gridDim.x * blockDim.x) {
      b.response[body] = kernels::contact_respond_body(
          body, b.rows, b.bodies, multipliers[current], gaps[current], move, project,
          b.incidence_offsets, b.incidence_entries, solve);
    }
    meet();
  };
  const kernels::ContactSolveMove still{0.0F, 0.0F, 0, 0};
  respond(0, still, 0);
  const bool empty = solve.row_count == 0;
  auto sums =
      empty ? make_float4(0.0F, 0.0F, 0.0F, 0.0F) : solve_terms(lanes, b, solve, 0, still, true);
  if (lane == 0) {
    kernels::ContactSolveState value{};
    kernels::contact_record_step(value, sums, solve, 1, first_step_length,
                                 empty ? 0 : max_iterations);
    progress = value;
  }
  __syncthreads();
  unsigned int current = 0;
  while (progress.done == 0) {
    const auto move = kernels::contact_solve_move(progress);
    respond(current, move, 1);
    sums = solve_terms(lanes, b, solve, current, move, false);
    if (lane == 0) {
      kernels::ContactSolveState value = progress;
      kernels::contact_record_step(value, sums, solve, 0, 0.0F, max_iterations);
      progress = value;
    }
    __syncthreads();
    current = 1 - current;
  }
  if (blockIdx.x == 0 && lane == 0) {
    b.solve_state[0] = progress;
  }
}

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
    int device = 0;
    int processors = 0;
    check_cuda(cudaGetDevice(&device), "failed to find the CUDA device");
    check_cuda(cudaDeviceGetAttribute(&processors, cudaDevAttrMultiProcessorCount, device),
               "failed to count the processors of the CUDA device");
    max_blocks_ = std::bit_floor(static_cast<std::uint32_t>(processors));
  }

  CudaContactStepDevice(const CudaContactStepDevice&) = delete;
  CudaContactStepDevice& operator=(const CudaContactStepDevice&) = delete;
  ~CudaContactStepDevice() override {
    round_graph_.reset();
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

  void spring_rows(std::span<const CellSpring>, std::span<const float>) override {
    throw std::invalid_argument("cell adhesion requires the CPU backend");
  }

  void accept_springs(std::span<float>) override {
    throw std::invalid_argument("cell adhesion requires the CPU backend");
  }

  void scan(const microsimulator::device::ContactStepParams& params) override {
    std::uint32_t items = params.cell_count;
    if (params.scan == MS_STEP_SCAN_BUCKETS) {
      items = params.bucket_count;
    } else if (params.scan == MS_STEP_SCAN_WALLS) {
      items *= params.constraint_count;
    } else if (params.scan == MS_STEP_SCAN_PAIRS || params.scan == MS_STEP_SCAN_FOUND) {
      items *= contacts_per_cell;
    }
    pending_.push_back({Action::scan, StepKernel::count, spread(items), as_cuda(params)});
  }

  void solve(const microsimulator::device::ContactStepParams& params,
             std::uint32_t rows_hint) override {
    pending_.push_back({Action::solve, StepKernel::count, spread(rows_hint), as_cuda(params)});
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

  // The blocks that share `items`: at most one per processor, so that all run
  // at once, and a power of two, so that a growing colony seldom needs another
  // launch graph.
  [[nodiscard]] std::uint32_t spread(std::uint32_t items) const {
    return std::min(std::bit_ceil(std::max(items / items_per_block, 1U)), max_blocks_);
  }

  void submit(const Dispatch& command) {
    const auto& [action, kernel, count, p] = command;
    if (action != Action::kernel) {
      const bool solve = action == Action::solve;
      auto params = p;
      void* arguments[] = {&bindings_, &params};
      check_cuda(
          cudaLaunchCooperativeKernel(solve ? reinterpret_cast<const void*>(step_solve_kernel)
                                            : reinterpret_cast<const void*>(step_scan_kernel),
                                      dim3(count), dim3(solve ? group_threads : block_size),
                                      arguments, 0, stream_),
          solve ? "failed to launch CUDA contact solve" : "failed to launch CUDA contact scan");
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
  std::uint32_t max_blocks_{1};
  std::array<void*, detail::step_buffer_count> buffers_{};
  std::array<std::size_t, detail::step_buffer_count> sizes_{};
  kernels::ContactStepBindings bindings_{};
};

}  // namespace

std::unique_ptr<detail::ContactStepDevice> make_contact_step_device(cudaStream_t stream) {
  return std::make_unique<CudaContactStepDevice>(stream);
}

}  // namespace microsimulator::cuda
