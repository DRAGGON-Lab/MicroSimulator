#pragma once
#include <cub/block/block_radix_sort.cuh>

namespace microsimulator::cuda {
inline constexpr unsigned run_size = 256;

// One block owns each long list. Sort bounded runs, then scatter each key
// to its rank in the merged run. A cell contributes at most once per site.
static __global__ void sort_long_lists(const unsigned* ends, unsigned sites, unsigned* entries,
                                       unsigned* scratch) {
  using Sort = cub::BlockRadixSort<unsigned, run_size, 1>;
  __shared__ typename Sort::TempStorage temp;
  for (std::size_t site = blockIdx.x; site < sites; site += gridDim.x) {
    const unsigned first = site ? ends[site - 1] : 0;
    const std::size_t n = ends[site] - first;
    if (n <= run_size) continue;
    auto* src = entries + first;
    auto* dst = scratch + first;
    for (std::size_t start = 0; start < n; start += run_size) {
      auto i = start + threadIdx.x;
      unsigned key[1]{i < n ? src[i] : 0xffffffffU};
      Sort(temp).Sort(key);
      if (i < n) src[i] = key[0];
      __syncthreads();
    }
    for (std::size_t width = run_size; width < n; width *= 2) {
      for (std::size_t i = threadIdx.x; i < n; i += run_size) {
        auto other = (i / width ^ 1U) * width;
        auto lo = other;
        auto hi = other + width < n ? other + width : n;
        const auto key = src[i];
        while (lo < hi) {
          const auto mid = lo + (hi - lo) / 2;
          if (src[mid] < key)
            lo = mid + 1;
          else
            hi = mid;
        }
        dst[i / (2 * width) * (2 * width) + i % width + (lo - other)] = key;
      }
      __syncthreads();
      auto* old = src;
      src = dst;
      dst = old;
    }
    if (src != entries + first) {
      for (std::size_t i = threadIdx.x; i < n; i += run_size) entries[first + i] = src[i];
    }
    __syncthreads();
  }
}
}  // namespace microsimulator::cuda
