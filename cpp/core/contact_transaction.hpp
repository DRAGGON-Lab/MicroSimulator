#pragma once

#include <algorithm>
#include <cmath>
#include <cstring>
#include <iterator>
#include <span>
#include <stdexcept>
#include <vector>

#include "core/device_types.hpp"
#include "microsimulator/world_state.hpp"

namespace microsimulator::detail {

// Scratch owned by the contact device. The accepted columns stay alive while
// downstream solvers inspect the candidate. A step never changes slot order.
class ContactTransaction {
 public:
  // The backend retains the last committed packed readback separately from
  // the next trial. Only lengths and compression are needed for another
  // mechanics step. The remaining columns can wait for a host reader.
  bool pending() const noexcept {
    return !accepted_centers_.empty();
  }

  void allow_deferral(bool allowed) noexcept {
    defer_ = allowed;
  }

  void materialize(WorldState& state) noexcept {
    if (!pending()) return;
    for (std::size_t i = 0; i < state.size(); ++i) {
      const auto c = load(accepted_centers_, i);
      const auto a = load(accepted_axes_, i);
      state.position_x_[i] = c.x;
      state.position_y_[i] = c.y;
      state.position_z_[i] = c.z;
      state.direction_x_[i] = a.x;
      state.direction_y_[i] = a.y;
      state.direction_z_[i] = a.z;
    }
    accepted_centers_ = {};
    accepted_axes_ = {};
  }

  // Borrow the synchronous readback until the next contact batch. Reading
  // individual records avoids three temporary arrays and preserves alignment.
  void bind(std::span<const std::byte> centers, std::span<const std::byte> axes,
            std::span<std::byte> rates) noexcept {
    centers_ = centers;
    axes_ = axes;
    rates_ = rates;
  }

  void stage(WorldState& state, std::span<const device::float4> forces) {
    const auto count = state.size();
    const auto bytes = count * sizeof(device::float4);
    if (staged_ || forces.size() != count || centers_.size() != bytes || axes_.size() != bytes ||
        rates_.size() != bytes)
      throw std::logic_error("invalid contact transaction");
    // The next contact launch may use the device axes without re-upload
    // only if host normalization would leave every component unchanged.
    if (defer_) {
      for (std::size_t i = 0; i < count; ++i) {
        const auto a = load(axes_, i);
        if (norm({a.x, a.y, a.z}) != 1.0F) {
          defer_ = false;
          break;
        }
      }
    }
    for (std::size_t j = first_column(); j < std::size(columns_); ++j) columns_[j].resize(count);
    // The CUDA move check already guards finite geometry and nonnegative
    // lengths. Keep the host normalization and compression error semantics.
    bool valid_compression = true;
    for (std::size_t i = 0; i < count; ++i) {
      const auto c = load(centers_, i);
      const float compression = forces[i].w;
      // Only z changes in the device rates. Keep its input snapshot exact
      // for the next upload without downloading a separate float4 array.
      std::memcpy(rates_.data() + i * sizeof(device::float4) + offsetof(device::float4, z),
                  &compression, sizeof(float));
      if (!defer_) {
        const auto a = load(axes_, i);
        const auto direction = normalized({a.x, a.y, a.z});
        columns_[0][i] = c.x;
        columns_[1][i] = c.y;
        columns_[2][i] = c.z;
        columns_[3][i] = direction.x;
        columns_[4][i] = direction.y;
        columns_[5][i] = direction.z;
      }
      columns_[6][i] = c.w;
      columns_[7][i] = compression;
      valid_compression &= std::isfinite(compression) && compression >= 0.0F;
    }
    if (!valid_compression)
      throw std::invalid_argument("cell compression must be finite and non-negative");
    exchange(state, false);
    staged_ = true;
  }

  void finish(WorldState& state, bool commit) noexcept {
    if (staged_) exchange(state, commit);
    if (commit) {
      accepted_centers_ = defer_ ? centers_ : std::span<const std::byte>{};
      accepted_axes_ = defer_ ? axes_ : std::span<const std::byte>{};
    } else {
      // Device contents can no longer be trusted after a failed attempt.
      materialize(state);
    }
    defer_ = false;
    staged_ = false;
    bind({}, {}, {});
  }

 private:
  std::size_t first_column() const noexcept {
    return defer_ ? 6 : 0;
  }

  // Restore the original allocations on either exit. Existing views, including
  // previous_lengths, keep pointing at the same storage. Only success overwrites it.
  void exchange(WorldState& state, bool commit) noexcept {
    std::vector<float>* fields[] = {&state.position_x_,  &state.position_y_,  &state.position_z_,
                                    &state.direction_x_, &state.direction_y_, &state.direction_z_,
                                    &state.length_,      &state.compression_};
    for (std::size_t i = first_column(); i < std::size(fields); ++i) {
      auto& field = *fields[i];
      field.swap(columns_[i]);
      if (commit) std::copy(columns_[i].begin(), columns_[i].end(), field.begin());
    }
  }

  static device::float4 load(std::span<const std::byte> data, std::size_t i) noexcept {
    device::float4 value;
    std::memcpy(&value, data.data() + i * sizeof(value), sizeof(value));
    return value;
  }

  std::span<const std::byte> centers_, axes_;
  std::span<std::byte> rates_;
  std::vector<float> columns_[8];
  std::span<const std::byte> accepted_centers_, accepted_axes_;
  bool defer_{};
  bool staged_{};
};

}  // namespace microsimulator::detail
