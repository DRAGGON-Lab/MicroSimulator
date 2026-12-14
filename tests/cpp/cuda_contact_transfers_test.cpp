#include <cassert>
#include <cstddef>
#include <limits>
#include <memory>
#include <stdexcept>

#include "core/device_types.hpp"
#include "cuda/contact_transfers.hpp"

namespace {

struct HeapPage {
  static inline std::size_t retained{};
  std::unique_ptr<std::byte[]> storage;
  std::byte* data;
  std::size_t capacity;

  explicit HeapPage(std::size_t bytes)
      : storage(new std::byte[bytes]), data(storage.get()), capacity(bytes) {
    retained += capacity;
  }
  ~HeapPage() {
    retained -= capacity;
  }
};

using Transfers = microsimulator::cuda::ContactTransfers<HeapPage>;

void test_growing_result_batches() {
  using microsimulator::device::ContactResponse;
  using microsimulator::device::float4;
  Transfers transfers;
  // Replay the six result arrays as the population grows one cell at a time.
  // The response and float4 arrays cross 64 KiB at 2,049 and 4,097 cells.
  for (std::size_t cells = 2048; cells <= 8193; ++cells) {
    const auto vectors = cells * sizeof(float4);
    const auto responses = cells * sizeof(ContactResponse);
    for (int i = 0; i < 4; ++i) {
      transfers.allocate(vectors);
    }
    auto* response = transfers.allocate(responses);
    response[responses - 1] = std::byte{42};
    transfers.allocate(vectors);
    transfers.reset();
    // Cached results are consumed after the synchronous read resets the cursor.
    assert(response[responses - 1] == std::byte{42});
    assert(HeapPage::retained <= 4 * (5 * vectors + responses));
  }
}

void test_staged_bytes_survive_growth() {
  Transfers transfers;
  const std::byte value{42};
  const auto* first = static_cast<const std::byte*>(transfers.stage(&value, sizeof(value)));
  auto* second = transfers.allocate(128 * 1024);
  *second = std::byte{0};
  assert(*first == value);
  transfers.reset();
  const auto* reused = transfers.allocate(sizeof(value));
  assert(reused == first);
}

void test_capacity_overflow() {
  Transfers transfers;
  try {
    transfers.allocate(std::numeric_limits<std::size_t>::max());
    assert(false);
  } catch (const std::overflow_error&) {
  }
}

}  // namespace

int main() {
  test_growing_result_batches();
  test_staged_bytes_survive_growth();
  test_capacity_overflow();
  assert(HeapPage::retained == 0);
}
