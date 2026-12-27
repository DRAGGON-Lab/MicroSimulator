#pragma once

#include <atomic>
#include <cstdint>

namespace microsimulator::detail {

// A number that names one state of some data, and that nothing has had before.
// Whoever keeps a copy remembers the number of what it copied, and the copy is
// good for as long as the data still has it.
[[nodiscard]] inline std::uint64_t next_revision() noexcept {
  static std::atomic<std::uint64_t> counter{0};
  return ++counter;
}

}  // namespace microsimulator::detail
