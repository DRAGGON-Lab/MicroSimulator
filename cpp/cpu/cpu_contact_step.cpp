#include "cpu/cpu_contact_step.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <type_traits>
#include <vector>

#include "core/cell_bonds.hpp"
#include "core/contact_step_device.hpp"
#include "core/link_kinetics.hpp"
#include "core/parallel.hpp"
#include "cpu/cpu_contact_solve.hpp"
#include "cpu/kernels/contact_step.hpp"

namespace microsimulator {

std::pair<Vec3, Vec3> detail::closest_centers(CellGeometryView cells, Slot a, Slot b) {
  const auto capsule = [&](Slot i) {
    return device::ContactCapsule{
        {cells.position_x[i], cells.position_y[i], cells.position_z[i]},
        {cells.direction_x[i], cells.direction_y[i], cells.direction_z[i]},
        cells.lengths[i],
        cells.radii[i]};
  };
  const auto [x, y] =
      device::capsule_closest_points(capsule(a), capsule(b), contact_degeneracy_epsilon);
  return {{x.x, x.y, x.z}, {y.x, y.y, y.z}};
}

namespace {

// Elements handed to one thread at a time.
constexpr std::size_t element_grain = 512;

using detail::StepBuffer;
using detail::StepKernel;

// The stages of cpu/kernels/contact_step.hpp on the host. Each runs when it
// is enqueued, so nothing waits.
class CpuContactStepDevice final : public detail::ContactStepDevice {
 public:
  void local_viscosities(std::span<const float> values) override {
    viscosity_.assign(values.begin(), values.end());
  }
  void spring_rows(std::span<const CellSpring> springs, std::span<const float> tensions) override {
    auto& b = bindings_;
    if (device::step_gated(b)) return;
    spring_start_ = b.status[MS_STEP_ROWS];
    const auto xyz = [](device::float4 v) { return device::Vec3f{v.x, v.y, v.z}; };
    const auto count = static_cast<std::uint32_t>(springs.size());
    b.status[MS_STEP_ROWS] += count;
    run_elements(count, [&](std::uint32_t i) {
      const auto& s = springs[i];
      const auto a = b.base_centers[s.first], c = b.base_centers[s.second];
      const auto u = xyz(b.base_axes[s.first]), v = xyz(b.base_axes[s.second]);
      const auto ra = u * (s.first_fraction * a.w), rb = v * (s.second_fraction * c.w);
      const auto delta = (xyz(c) + rb) - (xyz(a) + ra);
      const float distance = length(delta);
      const auto n = distance > 0 ? delta / distance : device::Vec3f{};
      const auto ta = cross(ra, n), tb = cross(rb, n);
      // A negative multiplier pulls the two anchors together. The upper
      // bound of zero leaves all compressive forces to contact repulsion.
      const auto row = spring_start_ + i;
      // Keys 0–4 belong to contacts, wall links and chain joints.
      b.keys[row] = {s.first, 5U, s.second, i};
      auto& r = b.rows[row];
      r = {};
      r.first_slot = s.first;
      r.second_slot = s.second;
      r.lower = detail::ruptured(tensions[i], s.strength) ? 0.0F : -s.strength;
      r.upper = 0;
      r.first_linear = {-n.x, -n.y, -n.z, s.first_fraction * dot(u, n)};
      r.second_linear = {n.x, n.y, n.z, -s.second_fraction * dot(v, n)};
      r.first_angular = {-ta.x, -ta.y, -ta.z, distance - s.rest};
      r.second_angular = {tb.x, tb.y, tb.z, 1.0F / s.stiffness};
    });
  }

  void accept_springs(std::span<float> tensions) override {
    for (std::size_t i = 0; i < tensions.size(); ++i) {
      const auto row = spring_start_ + i;
      if (bindings_.rows[row].lower < 0) {
        tensions[i] = -bindings_.multipliers[row];
        if (detail::ruptured(tensions[i], -bindings_.rows[row].lower))
          bindings_.remembered_multipliers[row] = 0;
      }
    }
  }

  void reserve(StepBuffer buffer, std::size_t bytes, bool preserve) override {
    auto& storage = storage_[static_cast<std::size_t>(buffer)];
    const auto elements = (bytes + sizeof(device::float4) - 1) / sizeof(device::float4);
    if (elements <= storage.size()) {
      return;
    }
    if (preserve) {
      storage.resize(elements);
    } else {
      storage.assign(elements, device::float4{});
    }
    bind();
  }

  void upload(StepBuffer buffer, const void* data, std::size_t bytes, std::size_t offset) override {
    auto& storage = storage_[static_cast<std::size_t>(buffer)];
    if (offset + bytes > storage.size() * sizeof(device::float4)) {
      throw std::out_of_range("contact step upload exceeds its buffer");
    }
    std::memcpy(reinterpret_cast<std::byte*>(storage.data()) + offset, data, bytes);
  }

  void download(StepBuffer buffer, void* data, std::size_t bytes) override {
    const auto& storage = storage_[static_cast<std::size_t>(buffer)];
    if (bytes > storage.size() * sizeof(device::float4)) {
      throw std::out_of_range("contact step download exceeds its buffer");
    }
    std::memcpy(data, storage.data(), bytes);
  }

  void run(StepKernel kernel, std::uint32_t count,
           const device::ContactStepParams& params) override {
    if (kernel == StepKernel::bodies && !viscosity_.empty()) {
      run_elements(params.cell_count, [&](std::uint32_t cell) {
        auto local = params;
        local.viscosity = viscosity_[cell];
        device::step_bodies(cell, bindings_, local);
      });
      return;
    }
    switch (kernel) {
#define MS_CPU_STEP_CASE(name, extent)                                                         \
  case StepKernel::name:                                                                       \
    run_elements(device::step_live_count(extent, bindings_, params, count),                    \
                 [&](std::uint32_t index) { device::step_##name(index, bindings_, params); }); \
    return;
      MS_CONTACT_STEP_KERNELS(MS_CPU_STEP_CASE)
#undef MS_CPU_STEP_CASE
      case StepKernel::count:
        break;
    }
    throw std::invalid_argument("contact step kernel is invalid");
  }

  void scan(const device::ContactStepParams& params) override {
    if (device::step_gated(bindings_)) {
      return;
    }
    const auto scan = device::step_scan(bindings_, params);
    std::inclusive_scan(scan.input, scan.input + scan.count, scan.output);
    device::step_scan_total(bindings_, params, scan);
  }

  void solve(const device::ContactStepParams& params, std::uint32_t /*rows_hint*/) override {
    detail::solve_resident_contacts_cpu(bindings_, params);
  }

 private:
  std::vector<float> viscosity_;
  // Runs `body` for elements 0, ..., count - 1, on this thread when they are
  // too few to share.
  template <typename Body>
  static void run_elements(std::uint32_t count, const Body& body) {
    if (count <= element_grain) {
      for (std::uint32_t index = 0; index < count; ++index) {
        body(index);
      }
      return;
    }
    detail::parallel_for(count, element_grain, [&](std::size_t begin, std::size_t end) {
      for (auto index = begin; index < end; ++index) {
        body(static_cast<std::uint32_t>(index));
      }
    });
  }

  void bind(){
#define MS_CPU_STEP_BIND(name, type)                                                   \
  bindings_.name = reinterpret_cast<std::remove_pointer_t<decltype(bindings_.name)>*>( \
      storage_[static_cast<std::size_t>(StepBuffer::name)].data());
      MS_CONTACT_STEP_BUFFERS(MS_CPU_STEP_BIND)
#undef MS_CPU_STEP_BIND
  }

  std::array<std::vector<device::float4>, detail::step_buffer_count> storage_;
  std::uint32_t spring_start_{};
  device::ContactStepBindings bindings_{};
};

}  // namespace

std::unique_ptr<detail::ContactStepDevice> make_cpu_contact_step_device() {
  return std::make_unique<CpuContactStepDevice>();
}

}  // namespace microsimulator
