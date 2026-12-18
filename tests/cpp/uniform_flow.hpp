#pragma once

#include <cstddef>
#include <cstdint>

#include "microsimulator/signals.hpp"

// A velocity field that carries one velocity through every open face of a
// grid and nothing through a face that a no-flux boundary or a solid site
// closes. Set the grid's boundaries and obstacles before building it.
inline microsimulator::SignalGridVelocityField uniform_flow(
    const microsimulator::SignalGridSpec& spec, microsimulator::Vec3 velocity) {
  using microsimulator::GridBoundaryKind;
  const auto nx = spec.shape.x;
  const auto ny = spec.shape.y;
  const auto nz = spec.shape.z;
  const auto solid = [&](std::uint32_t x, std::uint32_t y, std::uint32_t z) {
    return spec.has_obstacles() &&
           spec.obstacles[(static_cast<std::size_t>(x) * ny + y) * nz + z] != 0;
  };
  // Whether the face at `index` along an axis of `count` sites is closed, with
  // `site` giving the solidity of the site at an index along that axis.
  const auto closed = [](std::uint32_t index, std::uint32_t count, const auto& site,
                         GridBoundaryKind lower, GridBoundaryKind upper) {
    if ((index == 0 && lower == GridBoundaryKind::no_flux) ||
        (index == count && upper == GridBoundaryKind::no_flux)) {
      return true;
    }
    return (index > 0 && site(index - 1)) || (index < count && site(index));
  };
  microsimulator::SignalGridVelocityField field;
  field.x_faces.resize(spec.x_face_count());
  field.y_faces.resize(spec.y_face_count());
  field.z_faces.resize(spec.z_face_count());
  for (std::uint32_t x = 0; x <= nx; ++x) {
    for (std::uint32_t y = 0; y <= ny; ++y) {
      for (std::uint32_t z = 0; z <= nz; ++z) {
        if (y < ny && z < nz) {
          const auto shut = closed(
              x, nx, [&](std::uint32_t at) { return solid(at, y, z); }, spec.x_lower.kind,
              spec.x_upper.kind);
          field.x_faces[(static_cast<std::size_t>(x) * ny + y) * nz + z] = shut ? 0.0F : velocity.x;
        }
        if (x < nx && z < nz) {
          const auto shut = closed(
              y, ny, [&](std::uint32_t at) { return solid(x, at, z); }, spec.y_lower.kind,
              spec.y_upper.kind);
          field.y_faces[(static_cast<std::size_t>(x) * (ny + 1) + y) * nz + z] =
              shut ? 0.0F : velocity.y;
        }
        if (x < nx && y < ny) {
          const auto shut = closed(
              z, nz, [&](std::uint32_t at) { return solid(x, y, at); }, spec.z_lower.kind,
              spec.z_upper.kind);
          field.z_faces[(static_cast<std::size_t>(x) * ny + y) * (nz + 1) + z] =
              shut ? 0.0F : velocity.z;
        }
      }
    }
  }
  return field;
}
