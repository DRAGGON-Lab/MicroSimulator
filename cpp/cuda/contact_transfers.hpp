#pragma once

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstring>
#include <limits>
#include <memory>
#include <stdexcept>
#include <vector>

namespace microsimulator::cuda {

inline std::size_t contact_capacity(std::size_t bytes) {
  if (bytes > std::bit_floor(std::numeric_limits<std::size_t>::max())) {
    throw std::overflow_error("CUDA contact capacity overflow");
  }
  return std::bit_ceil(bytes);
}

// The stream owns every staged byte until the next synchronous read. Retain
// whole pages across reads so growing a batch never moves an in-flight source.
template <typename Page>
class ContactTransfers {
  std::vector<std::unique_ptr<Page>> pages_;
  std::size_t page_{}, used_{};

 public:
  const void* stage(const void* source, std::size_t bytes) {
    auto* dest = allocate(bytes);
    std::memcpy(dest, source, bytes);
    return dest;
  }
  std::byte* allocate(std::size_t bytes) {
    while (page_ < pages_.size() && bytes > pages_[page_]->capacity - used_) {
      ++page_;
      used_ = 0;
    }
    if (page_ == pages_.size()) {
      // Exact sizes would retain another pinned page for each additional cell.
      const auto capacity = contact_capacity(std::max<std::size_t>(64 * 1024, bytes));
      pages_.push_back(std::make_unique<Page>(capacity));
    }
    auto* dest = pages_[page_]->data + used_;
    used_ += bytes;
    return dest;
  }
  void reset() {
    page_ = used_ = 0;
  }
};

}  // namespace microsimulator::cuda
