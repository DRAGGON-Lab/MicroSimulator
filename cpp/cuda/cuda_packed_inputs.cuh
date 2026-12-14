#pragma once
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <exception>
#include <tuple>
#include <utility>

#include "cuda_buffer.cuh"

namespace microsimulator::cuda {
// A failed submission may unwind before its regular result read. Do not
// recycle staging storage or replace a cached upload until the stream drains.
struct DrainOnFailure {
  cudaStream_t stream;
  ~DrainOnFailure() {
    if (std::uncaught_exceptions()) static_cast<void>(cudaStreamSynchronize(stream));
  }
};

// Cell kernels and depth flow consume several independently aligned arrays. Pack their changing
// inputs into a single DMA on the backend stream. The caller must finish the result read before
// reusing this staging memory.
class PackedInputs {
  static void check_cuda(cudaError_t status, const char* operation) {
    if (status != cudaSuccess)
      throw std::runtime_error(std::string(operation) + ": " + cudaGetErrorString(status));
  }

 public:
  PackedInputs() = default;
  PackedInputs(const PackedInputs&) = delete;
  PackedInputs& operator=(const PackedInputs&) = delete;
  ~PackedInputs() {
    if (host_) cudaFreeHost(host_);
  }

  template <typename... T, typename... Ranges>
  std::tuple<T*...> upload(cudaStream_t stream, const Ranges&... sources) {
    static_assert(((sizeof(T) == sizeof(*sources.data()) && alignof(T) <= 16) && ...));
    std::size_t total = 0;
    auto offset = [&](std::size_t count, std::size_t width) {
      const auto start = total;
      if (total > SIZE_MAX - 15 || count > (SIZE_MAX - total - 15) / width)
        throw std::overflow_error("CUDA packed input size overflow");
      total += (count * width + 15) & ~std::size_t{15};
      return start;
    };
    const std::array<std::size_t, sizeof...(T)> offsets{offset(sources.size(), sizeof(T))...};
    storage_.reserve(std::max<std::size_t>(total, 16), "packed inputs");
    if (capacity_ < storage_.capacity()) {
      std::byte* next{};
      check_cuda(cudaMallocHost(reinterpret_cast<void**>(&next), storage_.capacity()),
                 "failed to allocate CUDA input staging");
      if (host_) cudaFreeHost(host_);
      host_ = next;
      capacity_ = storage_.capacity();
      std::memset(host_, 0, capacity_);
    }
    auto prepare = [&]<std::size_t... I>(std::index_sequence<I...>) {
      ((sources.empty() ? void()
                        : static_cast<void>(std::memcpy(host_ + offsets[I], sources.data(),
                                                        sources.size() * sizeof(T)))),
       ...);
      return std::tuple<T*...>{reinterpret_cast<T*>(storage_.data() + offsets[I])...};
    };
    auto pointers = prepare(std::index_sequence_for<T...>{});
    if (total)
      check_cuda(cudaMemcpyAsync(storage_.data(), host_, total, cudaMemcpyHostToDevice, stream),
                 "failed to upload CUDA packed inputs");
    return pointers;
  }

 private:
  CudaBuffer<std::byte> storage_;
  std::byte* host_{};
  std::size_t capacity_{};
};

}  // namespace microsimulator::cuda
