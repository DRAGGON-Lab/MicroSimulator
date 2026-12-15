#pragma once
#include <cuda_runtime.h>

#include <bit>
#include <limits>
#include <stdexcept>
#include <string>

namespace microsimulator::cuda {
template <typename T>
class CudaBuffer {
 public:
  CudaBuffer() = default;
  CudaBuffer(const CudaBuffer&) = delete;
  CudaBuffer& operator=(const CudaBuffer&) = delete;

  ~CudaBuffer() {
    if (data_ != nullptr) {
      cudaFree(data_);
    }
  }

  [[nodiscard]] std::size_t capacity() const noexcept {
    return capacity_;
  }

  void reserve(std::size_t count, const char* description, bool exact = false) {
    if (count <= capacity_) {
      return;
    }
    if (count > std::bit_floor(std::numeric_limits<std::size_t>::max())) {
      throw std::overflow_error("CUDA capacity overflow");
    }
    const auto new_capacity = exact ? count : std::bit_ceil(count);
    if (new_capacity > std::numeric_limits<std::size_t>::max() / sizeof(T)) {
      throw std::overflow_error(std::string("CUDA buffer size overflow for ") + description);
    }

    T* replacement = nullptr;
    const auto byte_count = new_capacity * sizeof(T);
    const auto allocation_operation = std::string("failed to allocate CUDA ") + description;
    check_cuda(cudaMalloc(reinterpret_cast<void**>(&replacement), byte_count),
               allocation_operation.c_str());
    if (data_ != nullptr) {
      const auto release_result = cudaFree(data_);
      if (release_result != cudaSuccess) {
        cudaFree(replacement);
        const auto release_operation = std::string("failed to release old CUDA ") + description;
        check_cuda(release_result, release_operation.c_str());
      }
    }
    data_ = replacement;
    capacity_ = new_capacity;
  }

  [[nodiscard]] T* data() noexcept {
    return data_;
  }
  [[nodiscard]] const T* data() const noexcept {
    return data_;
  }

 private:
  static void check_cuda(cudaError_t status, const char* message) {
    if (status != cudaSuccess)
      throw std::runtime_error(std::string(message) + ": " + cudaGetErrorString(status));
  }

  T* data_{nullptr};
  std::size_t capacity_{0};
};

}  // namespace microsimulator::cuda
