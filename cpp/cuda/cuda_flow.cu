#include <cuda_runtime.h>

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <functional>
#include <limits>
#include <memory>
#include <span>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

#include "core/conjugate_gradient.hpp"
#include "core/flexible_gmres.hpp"
#include "core/flow_depth_system.hpp"
#include "core/flow_multigrid.hpp"
#include "core/flow_resolved_system.hpp"
#include "core/flow_solve_probe.hpp"
#include "cuda_buffer.cuh"
#include "cuda_flow.cuh"
#include "cuda_flow_kernels.hpp"
#include "cuda_graph.cuh"
#include "cuda_packed_inputs.cuh"
#include "kernels/flow.cuh"
#include "kernels/flow_depth.cuh"

namespace microsimulator::cuda {
namespace {

void check_cuda(cudaError_t result, const char* operation) {
  if (result != cudaSuccess) {
    throw std::runtime_error(std::string(operation) + ": " + cudaGetErrorString(result));
  }
}

void check_launch(const char* operation) {
  check_cuda(cudaGetLastError(), operation);
}

std::uint32_t checked_count(std::size_t count, const char* description) {
  if (count == 0 || count > std::numeric_limits<std::uint32_t>::max()) {
    throw std::overflow_error(std::string("CUDA flow ") + description +
                              " must fit the nonzero uint32 index space");
  }
  return static_cast<std::uint32_t>(count);
}

// The inverse square spacing of each axis, computed in binary64 and handed to
// the depth-averaged kernels.
DepthFlowScales depth_flow_scales(const detail::FlowGridLayout& layout) {
  const auto spacing = layout.spacing();
  DepthFlowScales scales{};
  for (std::size_t axis = 0; axis < 3; ++axis) {
    scales.inverse_square[axis] = 1.0 / (static_cast<double>(spacing[axis]) * spacing[axis]);
  }
  return scales;
}

FlowGridParameters make_grid_parameters(const detail::FlowGridLayout& layout) {
  const auto site_count = checked_count(layout.site_count(), "site count");
  const auto face_count = checked_count(layout.total_face_count(), "face count");
  const auto offsets = layout.face_offsets();
  const auto counts = layout.face_counts();
  for (const auto value : offsets) {
    static_cast<void>(checked_count(value == 0 ? 1 : value, "face offset"));
  }
  for (const auto value : counts) {
    static_cast<void>(checked_count(value, "component face count"));
  }
  const auto spacing = layout.spacing();
  FlowGridParameters result{};
  for (std::size_t axis = 0; axis < 3; ++axis) {
    result.dimensions[axis] = layout.dimensions()[axis];
    result.spacing[axis] = spacing[axis];
    result.inverse_spacing_squared[axis] = 1.0F / (spacing[axis] * spacing[axis]);
    result.face_offsets[axis] = static_cast<std::uint32_t>(offsets[axis]);
    result.face_counts[axis] = static_cast<std::uint32_t>(counts[axis]);
  }
  result.face_offsets[3] = face_count;
  result.face_counts[3] = face_count;
  result.site_count = site_count;
  result.total_face_count = face_count;
  return result;
}

template <typename T>
class DeviceBuffer {
 public:
  DeviceBuffer() = default;
  void resize(std::size_t count, const char* description) {
    reusable_.reserve(count, description);
    count_ = count;
  }
  DeviceBuffer(std::size_t count, const char* description) : count_(count) {
    if (count == 0 || count > std::numeric_limits<std::size_t>::max() / sizeof(T)) {
      throw std::overflow_error(std::string("invalid CUDA flow buffer size for ") + description);
    }
    // Resolved hierarchies know their final sizes at construction.
    reusable_.reserve(count, description, true);
  }

  [[nodiscard]] T* data() noexcept {
    return reusable_.data();
  }
  [[nodiscard]] const T* data() const noexcept {
    return reusable_.data();
  }
  [[nodiscard]] std::size_t count() const noexcept {
    return count_;
  }

 private:
  CudaBuffer<T> reusable_;
  std::size_t count_{0};
};

template <typename T>
void upload(DeviceBuffer<T>& destination, std::span<const T> source, cudaStream_t stream,
            const char* operation) {
  if (destination.count() != source.size()) {
    throw std::logic_error(std::string(operation) + ": buffer size mismatch");
  }
  check_cuda(cudaMemcpyAsync(destination.data(), source.data(), source.size_bytes(),
                             cudaMemcpyHostToDevice, stream),
             operation);
}

template <typename T>
std::vector<T> download(const DeviceBuffer<T>& source, cudaStream_t stream, const char* operation) {
  std::vector<T> result(source.count());
  check_cuda(cudaMemcpyAsync(result.data(), source.data(), result.size() * sizeof(T),
                             cudaMemcpyDeviceToHost, stream),
             operation);
  check_cuda(cudaStreamSynchronize(stream), operation);
  return result;
}

struct PcgReport {
  std::uint32_t iterations{0};
  float relative_residual{0.0F};
};

struct DepthProgress {
  double scalars[depth_scalar_count];
  std::uint32_t counters[depth_counter_count];
};

struct DepthPcgWorkspace {
  void resize(std::uint32_t count) {
    residual.resize(count, "CUDA depth residual");
    preconditioned.resize(count, "CUDA depth preconditioned residual");
    direction.resize(count, "CUDA depth direction");
    transformed.resize(count, "CUDA depth transformed vector");
    partials.resize((count + flow_reduction_width - 1) / flow_reduction_width,
                    "CUDA depth reduction partials");
    // Only a resident grid needs two sets of partials at the same time.
    const auto extra =
        count > depth_group_sites && count <= depth_cooperative_sites ? partials.count() : 0;
    paired.reserve(partials.count() + extra, "depth paired sums");
    folded.resize((partials.count() + depth_fold_width - 1) / depth_fold_width,
                  "CUDA depth folded partials");
    progress.resize(1, "CUDA depth progress");
  }
  CudaBuffer<double2> paired;
  DeviceBuffer<double> residual, preconditioned, direction, transformed, partials, folded;
  // The solve's scalars and counters, kept on the device so that the host
  // waits once for each batch of iterations.
  DeviceBuffer<DepthProgress> progress;
  LaunchGraph initialize;
  int cooperative_capacity{-1};
};

// Launches the dot product of two vectors, left among the solve's scalars at
// `place`.
void launch_depth_dot(const double* left, const double* right, std::uint32_t count,
                      DepthPcgWorkspace& workspace, std::uint32_t place, cudaStream_t stream) {
  launch_depth_flow_dot_partial(left, right, workspace.partials.data(), count, stream);
  check_launch("failed to launch CUDA depth reduction");
  launch_depth_flow_sum(workspace.partials.data(), workspace.folded.data(),
                        workspace.progress.data()->scalars,
                        static_cast<std::uint32_t>(workspace.partials.count()), place, stream);
  check_launch("failed to launch CUDA depth reduction sum");
}

// Iterations of the depth-averaged solve launched before the host waits.
constexpr std::uint32_t depth_batch = 64;
// Resident blocks can exit on the exact converged iteration without
// submitting any unused work. Bound each launch on display GPUs.
constexpr std::uint32_t depth_resident_batch = 512;

// The depth-averaged pressure solve over a system's active sites.
PcgReport solve_depth_pcg(LaunchGraph& graph, const double* right_hand_side, const float* diagonal,
                          const std::uint32_t* neighbors, const float* conductance,
                          const float* boundary_conductance, double* solution,
                          DepthPcgWorkspace& workspace, DepthFlowScales scales, std::uint32_t count,
                          float tolerance, std::uint32_t max_iterations, cudaStream_t stream) {
  const bool eligible = count > depth_group_sites && count <= depth_cooperative_sites;
  if (eligible && workspace.cooperative_capacity < 0)
    check_cuda(depth_cooperative_capacity(workspace.cooperative_capacity),
               "CUDA depth occupancy query failed");
  const bool cooperative =
      eligible && depth_cooperative_blocks(count) <= workspace.cooperative_capacity;
  auto* scalars = workspace.progress.data()->scalars;
  auto* counters = workspace.progress.data()->counters;
  const auto read_state = [&](const char* operation) {
    DepthProgress progress{};
    check_cuda(cudaMemcpyAsync(&progress, workspace.progress.data(), sizeof(progress),
                               cudaMemcpyDeviceToHost, stream),
               operation);
    check_cuda(cudaStreamSynchronize(stream), operation);
    return progress;
  };
  const detail::BatchedConjugateGradientOperations operations{
      .initialize =
          [&] {
            workspace.initialize.run(
                stream,
                [&] {
                  check_cuda(
                      cudaMemsetAsync(workspace.progress.data(), 0, sizeof(DepthProgress), stream),
                      "failed to clear CUDA depth progress");
                  launch_depth_flow_pcg_initialize(
                      right_hand_side, diagonal, solution, workspace.residual.data(),
                      workspace.preconditioned.data(), workspace.direction.data(), count, stream);
                  check_launch("failed to initialize CUDA depth PCG");
                  launch_depth_dot(workspace.residual.data(), workspace.residual.data(), count,
                                   workspace, depth_residual_squared, stream);
                  launch_depth_dot(workspace.residual.data(), workspace.preconditioned.data(),
                                   count, workspace, depth_rho, stream);
                },
                count, right_hand_side, diagonal, solution);
            return read_state("CUDA depth PCG initialization failed")
                .scalars[depth_residual_squared];
          },
      .iterate =
          [&](std::uint32_t iterations, double threshold) {
            if (count <= depth_group_sites) {
              launch_depth_flow_pcg_group(
                  solution, workspace.residual.data(), workspace.preconditioned.data(),
                  workspace.direction.data(), workspace.transformed.data(), diagonal, neighbors,
                  conductance, boundary_conductance, scalars, counters, scales, count, threshold,
                  iterations, stream);
              check_launch("failed to launch CUDA grouped depth PCG");
            } else if (cooperative) {
              check_cuda(launch_depth_cooperative(solution, workspace.residual.data(),
                                                  workspace.direction.data(), diagonal, neighbors,
                                                  conductance, boundary_conductance, scalars,
                                                  counters, scales, count, iterations,
                                                  workspace.paired.data(), threshold, stream),
                         "failed to launch cooperative depth PCG");
            } else {
              check_cuda(cudaMemcpyAsync(scalars + depth_threshold, &threshold, sizeof(threshold),
                                         cudaMemcpyHostToDevice, stream),
                         "CUDA depth threshold upload failed");
              graph.run(
                  stream,
                  [&] {
                    launch_depth_flow_pcg_batch(
                        solution, workspace.residual.data(), workspace.preconditioned.data(),
                        workspace.direction.data(), workspace.transformed.data(), diagonal,
                        neighbors, conductance, boundary_conductance, scalars, counters, scales,
                        count, iterations, workspace.paired.data(), stream);
                    check_launch("failed to launch CUDA depth batch");
                  },
                  count, scales, iterations);
            }
            const auto [scalar_values, counter_values] =
                read_state("CUDA depth PCG iteration failed");
            return detail::ConjugateGradientProgress{
                .iterations = counter_values[depth_iterations],
                .converged = counter_values[depth_converged] != 0,
                .failure =
                    static_cast<detail::ConjugateGradientFailure>(counter_values[depth_failure]),
                .residual_squared = scalar_values[depth_residual_squared],
            };
          },
  };
  const auto report = detail::batched_conjugate_gradient(
      operations, tolerance, max_iterations, cooperative ? depth_resident_batch : depth_batch,
      "CUDA depth-averaged flow");
  return {.iterations = report.iterations,
          .relative_residual = static_cast<float>(report.relative_residual)};
}

}  // namespace
struct DepthFlowState::Impl {
  DepthPcgWorkspace workspace;
  PackedInputs inputs;
  DeviceBuffer<std::uint32_t> site_buffer, neighbor_buffer;
  DeviceBuffer<double> solution_buffer;
  DeviceBuffer<double> pressure_buffer;
  DeviceBuffer<float> velocity_buffer;
  LaunchGraph graph;
  std::vector<std::uint32_t> sites, neighbors;
};
DepthFlowState::DepthFlowState() : impl_(std::make_unique<Impl>()) {
}
DepthFlowState::~DepthFlowState() = default;

namespace {
// Solves one depth-averaged pressure system for the velocity on every face of
// its grid and the pressure at every site.
detail::DepthSystemSolve solve_depth_system(DepthFlowState::Impl& buffers,
                                            const detail::DepthAveragedFlowSystem& system,
                                            float tolerance, std::uint32_t max_iterations,
                                            PcgReport& report, cudaStream_t stream) {
  const auto grid = make_grid_parameters(system.layout());
  const auto& active = system.active();
  const auto count = checked_count(active.size(), "depth active site count");
  // The graph reads offsets within the packed input. Rebuild on a layout change.
  if (count != buffers.solution_buffer.count() ||
      grid.site_count != buffers.pressure_buffer.count() ||
      grid.total_face_count != buffers.velocity_buffer.count() ||
      active.neighbors.size() != buffers.neighbor_buffer.count()) {
    buffers.graph.reset();
    buffers.workspace.initialize.reset();
    buffers.sites.clear();
    buffers.neighbors.clear();
  }
  const DrainOnFailure drain{stream};
  const std::vector<double> rhs(active.right_hand_side.begin(), active.right_hand_side.end());
  const auto [mobility, diagonal, boundary, conductance, face_conductance, face_pressure, forcing] =
      buffers.inputs.upload<float, float, float, float, float, float, double>(
          stream, system.mobility(), active.diagonal, active.boundary_conductance,
          active.conductance, system.face_conductance(), system.face_pressure(), rhs);
  auto& site_buffer = buffers.site_buffer;
  site_buffer.resize(count, "failed to allocate CUDA depth active sites");
  auto& neighbor_buffer = buffers.neighbor_buffer;
  neighbor_buffer.resize(active.neighbors.size(), "failed to allocate CUDA depth neighbors");
  auto& solution_buffer = buffers.solution_buffer;
  solution_buffer.resize(count, "failed to allocate CUDA depth active pressure");
  auto& pressure_buffer = buffers.pressure_buffer;
  pressure_buffer.resize(grid.site_count, "failed to allocate CUDA depth pressure");
  auto& velocity_buffer = buffers.velocity_buffer;
  velocity_buffer.resize(grid.total_face_count, "failed to allocate CUDA depth velocity");
  const bool topology_changed =
      buffers.sites != active.sites || buffers.neighbors != active.neighbors;
  if (topology_changed) {
    buffers.sites.clear();
    buffers.neighbors.clear();
    upload(site_buffer, std::span<const std::uint32_t>(active.sites), stream,
           "failed to upload CUDA depth active sites");
    upload(neighbor_buffer, std::span<const std::uint32_t>(active.neighbors), stream,
           "failed to upload CUDA depth neighbors");
  }
  const auto scales = depth_flow_scales(system.layout());
  auto& workspace = buffers.workspace;
  workspace.resize(count);
  report = solve_depth_pcg(buffers.graph, forcing, diagonal, neighbor_buffer.data(), conductance,
                           boundary, solution_buffer.data(), workspace, scales, count, tolerance,
                           max_iterations, stream);
  // The velocity kernel reads a pressure at every site of the grid; it is
  // zero at a site that is not active.
  check_cuda(cudaMemsetAsync(pressure_buffer.data(), 0, grid.site_count * sizeof(double), stream),
             "failed to clear CUDA depth pressure");
  launch_depth_flow_scatter(solution_buffer.data(), site_buffer.data(), pressure_buffer.data(),
                            count, stream);
  check_launch("failed to launch CUDA depth pressure scatter");
  launch_depth_flow_velocity_double(pressure_buffer.data(), mobility, face_conductance,
                                    face_pressure, velocity_buffer.data(), grid, stream);
  check_launch("failed to launch CUDA depth-averaged velocity reconstruction");
  detail::DepthSystemSolve result;
  result.velocity.resize(velocity_buffer.count());
  result.pressure.resize(pressure_buffer.count());
  check_cuda(
      cudaMemcpyAsync(result.velocity.data(), velocity_buffer.data(),
                      result.velocity.size() * sizeof(float), cudaMemcpyDeviceToHost, stream),
      "CUDA depth velocity download failed");
  check_cuda(
      cudaMemcpyAsync(result.pressure.data(), pressure_buffer.data(),
                      result.pressure.size() * sizeof(double), cudaMemcpyDeviceToHost, stream),
      "CUDA depth pressure download failed");
  check_cuda(cudaStreamSynchronize(stream), "CUDA depth download failed");
  if (topology_changed) {
    buffers.neighbors = active.neighbors;
    buffers.sites = active.sites;
  }
  return result;
}

}  // namespace

DepthAveragedPortFlowResult solve_depth_averaged_port_flow(
    DepthFlowState& storage, const SignalGridSpec& spec, std::span<const FlowPort> ports,
    std::span<const float> mobility, const DepthAveragedPortFlowParameters& parameters,
    cudaStream_t stream) {
  parameters.validate();
  const detail::ShallowPortFlow flow(spec, ports, mobility, parameters.cells);
  DepthAveragedPortFlowReport report;
  const auto solution = flow.solve(
      parameters.viscosity,
      [&](const detail::DepthAveragedFlowSystem& system) {
        PcgReport solve;
        auto solved = solve_depth_system(storage.impl(), system, parameters.relative_tolerance,
                                         parameters.max_iterations, solve, stream);
        report.iterations += solve.iterations;
        report.relative_residual = std::max(report.relative_residual, solve.relative_residual);
        return solved;
      },
      parameters.keep_basis);
  report.solves = solution.solves;
  report.max_speed = solution.max_speed;
  return {
      .field =
          detail::make_velocity_field(spec, flow.reduction().original_layout(), solution.velocity),
      .pressure = solution.pressure,
      .report = report,
      .ports = solution.ports,
      .basis = solution.basis,
  };
}

DepthAveragedFlowResult solve_depth_averaged_flow(DepthFlowState& storage,
                                                  const SignalGridSpec& spec,
                                                  std::span<const float> mobility,
                                                  const DepthAveragedFlowParameters& parameters,
                                                  cudaStream_t stream) {
  return detail::solve_shallow_axis_flow(
      spec, mobility, parameters,
      [&](const detail::DepthAveragedFlowSystem& system, DepthAveragedFlowReport& report) {
        PcgReport solve;
        auto solved = solve_depth_system(storage.impl(), system, parameters.relative_tolerance,
                                         parameters.max_iterations, solve, stream);
        report.iterations += solve.iterations;
        report.relative_residual = std::max(report.relative_residual, solve.relative_residual);
        return solved;
      });
}

// What the device keeps of a resolved block system between solves.
struct ResolvedFlowState::Impl {
  // One level of a hierarchy on the device.
  struct Level {
    Level(const detail::PressureLevel& level, const std::array<std::uint32_t, 3>& coarse,
          cudaStream_t stream)
        : diagonal(level.site_count(), "CUDA multigrid level diagonal"),
          lower(3 * level.site_count(), "CUDA multigrid level lower weights"),
          upper(3 * level.site_count(), "CUDA multigrid level upper weights"),
          sought(level.site_count(), "CUDA multigrid level right-hand side"),
          correction(level.site_count(), "CUDA multigrid level correction"),
          scratch(level.site_count(), "CUDA multigrid level scratch") {
      for (std::size_t axis = 0; axis < 3; ++axis) {
        data.dimensions[axis] = level.dimensions[axis];
        data.halved[axis] = level.halved[axis];
        data.shift[axis] = level.shift[axis];
        data.coarse_dimensions[axis] = coarse[axis];
      }
      data.site_count = checked_count(level.site_count(), "CUDA multigrid level");
      data.weight = detail::pressure_smoothing_weight;
      if (!level.inverse.empty()) {
        inverse = std::make_unique<DeviceBuffer<float>>(level.inverse.size(),
                                                        "CUDA multigrid coarsest inverse");
        upload(*inverse, std::span<const float>(level.inverse), stream,
               "failed to upload CUDA multigrid coarsest inverse");
      }
      upload(diagonal, std::span<const float>(level.diagonal), stream,
             "failed to upload CUDA multigrid level diagonal");
      upload(lower, std::span<const float>(level.lower), stream,
             "failed to upload CUDA multigrid level lower weights");
      upload(upper, std::span<const float>(level.upper), stream,
             "failed to upload CUDA multigrid level upper weights");
      // The uploads read the host's arrays, which do not outlive this call.
      check_cuda(cudaStreamSynchronize(stream), "failed to upload a CUDA multigrid level");
    }

    PressureLevelParameters data{};
    // The coarsest level's inverse, and empty on every other.
    std::unique_ptr<DeviceBuffer<float>> inverse;
    DeviceBuffer<float> diagonal, lower, upper, sought, correction, scratch;
  };
  using Levels = std::vector<std::unique_ptr<Level>>;

  // The vectors of one conjugate-gradient solve that iterates on the device,
  // where it keeps its scalars and counters, and the iterations its next run
  // launches.
  struct Solve {
    Solve(std::uint32_t count, std::uint32_t budget, float* scalars, std::uint32_t* counters)
        : count(count),
          budget(budget),
          scalars(scalars),
          counters(counters),
          residual(count, "CUDA flow residual"),
          preconditioned(count, "CUDA flow preconditioned residual"),
          direction(count, "CUDA flow direction"),
          transformed(count, "CUDA flow transformed direction") {
    }

    std::uint32_t count;
    std::uint32_t budget;
    float* scalars;
    std::uint32_t* counters;
    DeviceBuffer<float> residual, preconditioned, direction, transformed;
  };

  // Where an Arnoldi step keeps its two passes of projections, the square of
  // the norm of what remains, and that norm's inverse.
  static constexpr std::uint32_t max_basis = 64;
  static constexpr std::uint32_t max_projections = 2 * max_basis + 2;
  // The three solves of the preconditioner, in the order their scalars and
  // counters stand.
  static constexpr std::uint32_t solve_count = 3;

  // Everything on the device that depends on a block system's operator and
  // not on its right-hand side. Solves of one operator, as the steps of a
  // flow with inertia and the solves of a port basis are, share it.
  struct Prepared {
    Prepared(const detail::ResolvedFlowSystem& system, const FlowGridParameters& grid,
             cudaStream_t stream)
        : fluid_mask(system.fluid()),
          active_mask(system.active()),
          exists_mask(system.exists()),
          face_drag_values(system.face_drag()),
          flux_weight_values(system.flux_weight()),
          grid(grid),
          total(checked_count(static_cast<std::size_t>(grid.total_face_count) + grid.site_count,
                              "CUDA block system size")),
          continuity_scale(static_cast<float>(system.continuity_scale())),
          fluid(grid.site_count, "CUDA fluid mask"),
          active(grid.total_face_count, "CUDA active face mask"),
          exists(grid.total_face_count, "CUDA face existence mask"),
          face_drag(grid.total_face_count, "CUDA face drag"),
          flux_weight(grid.total_face_count, "CUDA face flux weight"),
          face_diagonal(grid.total_face_count, "CUDA momentum diagonal"),
          held(grid.site_count, "CUDA held pressure mask"),
          free_diagonal(grid.site_count, "CUDA free pressure diagonal"),
          gradient(grid.total_face_count, "CUDA block gradient"),
          scaled(grid.total_face_count, "CUDA scaled gradient"),
          sought(grid.site_count, "CUDA commutator right-hand side"),
          first(grid.site_count, "CUDA commutator first solve"),
          second(grid.site_count, "CUDA commutator second solve"),
          work(total, "CUDA Arnoldi remainder"),
          partials(blocks_of(total), "CUDA flow reduction partials"),
          // Each velocity component leaves its own blocks.
          weighed(blocks_of(total) + 3, "CUDA flow preconditioned reduction partials"),
          projections(max_projections, "CUDA Arnoldi projections"),
          scalars(solve_count * flow_scalar_count, "CUDA flow solve scalars"),
          counters(solve_count * flow_counter_count, "CUDA flow solve counters"),
          momentum(grid.total_face_count, 8, scalars.data(), counters.data()),
          pressure_first(grid.site_count, 6, scalars.data() + flow_scalar_count,
                         counters.data() + flow_counter_count),
          pressure_second(grid.site_count, 6, scalars.data() + 2 * flow_scalar_count,
                          counters.data() + 2 * flow_counter_count) {
      const auto commutator = detail::pressure_preconditioner(system);
      upload(fluid, std::span<const std::uint8_t>(system.fluid()), stream,
             "failed to upload CUDA fluid mask");
      upload(active, std::span<const std::uint8_t>(system.active()), stream,
             "failed to upload CUDA active face mask");
      upload(exists, std::span<const std::uint8_t>(system.exists()), stream,
             "failed to upload CUDA face existence mask");
      upload(face_drag, std::span<const float>(system.face_drag()), stream,
             "failed to upload CUDA face drag");
      upload(flux_weight, std::span<const float>(system.flux_weight()), stream,
             "failed to upload CUDA face flux weight");
      upload(face_diagonal, std::span<const float>(system.diagonal()), stream,
             "failed to upload CUDA momentum diagonal");
      upload(held, std::span<const float>(commutator.held), stream,
             "failed to upload CUDA held pressure mask");
      upload(free_diagonal, std::span<const float>(commutator.free_diagonal), stream,
             "failed to upload CUDA free pressure diagonal");
      // The uploads read the host's arrays, which do not outlive this call.
      check_cuda(cudaStreamSynchronize(stream), "failed to upload a CUDA block system");
      const auto place = [&](const std::vector<detail::PressureLevel>& host, Levels& target) {
        for (std::size_t index = 0; index < host.size(); ++index) {
          target.push_back(std::make_unique<Level>(host[index],
                                                   index + 1 < host.size()
                                                       ? host[index + 1].dimensions
                                                       : std::array<std::uint32_t, 3>{1, 1, 1},
                                                   stream));
        }
      };
      place(detail::make_pressure_levels(system, commutator.held), levels);
      const auto momentum_host = detail::make_momentum_levels(system);
      for (std::size_t component = 0; component < 3; ++component) {
        place(momentum_host[component], momentum_levels[component]);
      }
    }

    std::vector<std::uint8_t> fluid_mask;
    std::vector<std::uint8_t> active_mask;
    std::vector<std::uint8_t> exists_mask;
    std::vector<float> face_drag_values;
    std::vector<float> flux_weight_values;
    FlowGridParameters grid;
    std::uint32_t total;
    float continuity_scale;
    DeviceBuffer<std::uint8_t> fluid, active, exists;
    DeviceBuffer<float> face_drag, flux_weight, face_diagonal, held, free_diagonal;
    // Face and site scratch, and what the operator makes of a direction.
    DeviceBuffer<float> gradient, scaled, sought, first, second, work;
    // The block partials of a dot product, those of a residual's dot with
    // what preconditions it, and an Arnoldi step's projections.
    DeviceBuffer<float> partials, weighed, projections;
    // The scalars and counters of the three solves, each in one buffer so
    // that the host reads them in one copy.
    DeviceBuffer<float> scalars;
    DeviceBuffer<std::uint32_t> counters;
    Solve momentum, pressure_first, pressure_second;
    Levels levels;
    // The levels of the momentum operator, for each velocity component.
    std::array<Levels, 3> momentum_levels;
    // Krylov vectors not in use.
    std::vector<std::unique_ptr<DeviceBuffer<float>>> pool;
    // Krylov buffers return to this operator's pool. Each solution address
    // identifies one of the two pressure solves or a momentum output.
    std::unordered_map<float*, LaunchGraph> iterations;
  };

  // The blocks a reduction over `count` values leaves partials for.
  static std::uint32_t blocks_of(std::uint32_t count) {
    return (count + flow_reduction_width - 1) / flow_reduction_width;
  }

  // The device's share of a block system, kept from the last solve when the
  // operator is the same.
  Prepared& prepare(const detail::ResolvedFlowSystem& system, cudaStream_t stream) {
    const auto grid = make_grid_parameters(system.layout());
    if (prepared != nullptr && std::memcmp(&prepared->grid, &grid, sizeof(grid)) == 0 &&
        prepared->fluid_mask == system.fluid() && prepared->active_mask == system.active() &&
        prepared->exists_mask == system.exists() &&
        prepared->face_drag_values == system.face_drag() &&
        prepared->flux_weight_values == system.flux_weight()) {
      return *prepared;
    }
    prepared.reset();
    prepared = std::make_unique<Prepared>(system, grid, stream);
    return *prepared;
  }

  std::unique_ptr<Prepared> prepared;
};

ResolvedFlowState::ResolvedFlowState() : impl_(std::make_unique<Impl>()) {
}

ResolvedFlowState::~ResolvedFlowState() = default;

namespace {

using Prepared = ResolvedFlowState::Impl::Prepared;
using Level = ResolvedFlowState::Impl::Level;
using Levels = ResolvedFlowState::Impl::Levels;
using Solve = ResolvedFlowState::Impl::Solve;

std::uint32_t blocks_of(std::uint32_t count) {
  return ResolvedFlowState::Impl::blocks_of(count);
}

// target = alpha * source + beta * target.
void combine(const float* source, float* target, double alpha, float beta, std::uint32_t count,
             cudaStream_t stream) {
  if (!std::isfinite(alpha) || std::abs(alpha) > std::numeric_limits<float>::max()) {
    throw std::runtime_error("non-finite CUDA Krylov coefficient");
  }
  launch_flow_vector_combine(source, target, static_cast<float>(alpha), beta, count, stream);
  check_launch("CUDA Krylov vector update");
}

// output = input / diagonal where the diagonal is positive, else zero.
void divide(const float* input, const float* diagonal, float* output, std::uint32_t count,
            cudaStream_t stream) {
  launch_flow_pcg_precondition(input, diagonal, output, count, stream);
  check_launch("CUDA flow scaling");
}

// Launches one multigrid cycle over the levels of an operator, from a
// residual into what preconditions it, and leaves in `partials` the block
// partials of the dot of the two. Returns how many blocks those are. The
// finest level works in the two vectors themselves. A level's two sweeps
// from zero are one kernel, its coarse correction is added within the first
// sweep after it, and the finest level's last sweep reduces as it goes, so a
// level is passed over four times a cycle.
std::uint32_t launch_cycle(Levels& levels, const float* residual, float* preconditioned,
                           float* partials, cudaStream_t stream) {
  static_assert(detail::pressure_smoothing_sweeps == 2);
  const auto sought = [&](std::size_t index) -> const float* {
    return index == 0 ? residual : levels[index]->sought.data();
  };
  const auto correction = [&](std::size_t index) {
    return index == 0 ? preconditioned : levels[index]->correction.data();
  };
  const auto finest_count = levels.front()->data.site_count;
  // Which levels start from zero, and which wait for a coarse correction.
  std::vector<std::uint8_t> fresh(levels.size(), 0);
  std::vector<std::uint8_t> waiting(levels.size(), 0);
  detail::pressure_cycle(
      levels.size(), [&](std::size_t index) { fresh[index] = 1; },
      [&](std::size_t index, std::uint32_t) {
        auto& level = *levels[index];
        if (fresh[index] != 0) {
          fresh[index] = 0;
          launch_pressure_smooth_pair(sought(index), correction(index), level.diagonal.data(),
                                      level.lower.data(), level.upper.data(), level.data, stream);
          check_launch("CUDA multigrid first sweeps");
          return;
        }
        if (waiting[index] == 0) {
          throw std::logic_error("a multigrid level was smoothed out of turn");
        }
        waiting[index] = 0;
        launch_pressure_prolong_smooth(sought(index), correction(index),
                                       levels[index + 1]->correction.data(), level.scratch.data(),
                                       level.diagonal.data(), level.lower.data(),
                                       level.upper.data(), level.data, stream);
        check_launch("CUDA multigrid prolongation");
        if (index == 0) {
          launch_pressure_smooth_dot(sought(index), level.scratch.data(), correction(index),
                                     level.diagonal.data(), level.lower.data(), level.upper.data(),
                                     partials, level.data, stream);
        } else {
          launch_pressure_smooth(sought(index), level.scratch.data(), correction(index),
                                 level.diagonal.data(), level.lower.data(), level.upper.data(),
                                 level.data, stream);
        }
        check_launch("CUDA multigrid last sweep");
      },
      [&](std::size_t index) {
        auto& level = *levels[index];
        launch_pressure_restrict(sought(index), correction(index), level.diagonal.data(),
                                 level.lower.data(), level.upper.data(),
                                 levels[index + 1]->sought.data(), level.data, stream);
        check_launch("CUDA multigrid restriction");
      },
      [&](std::size_t index) { waiting[index] = 1; },
      [&](std::size_t index) {
        auto& level = *levels[index];
        launch_pressure_dense_solve(sought(index), level.inverse->data(), correction(index),
                                    level.data.site_count, stream);
        check_launch("CUDA multigrid coarsest solve");
      });
  if (levels.size() == 1) {
    launch_flow_dot_partial(residual, preconditioned, partials, finest_count, stream);
    check_launch("CUDA multigrid reduction");
  }
  return blocks_of(finest_count);
}

// Launches a whole conjugate-gradient solve: its start and as many
// iterations as its budget. The step lengths and direction weights are
// computed on the device, and an iteration after the solve has reached its
// tolerance changes nothing, so the host does not wait between iterations.
// `apply(direction, transformed)` launches the operator and leaves the block
// partials of the dot of the two in the system's partials.
// `precondition(residual, preconditioned)` launches what stands in for the
// operator's inverse, leaves the block partials of the dot of those two in
// the system's second partials, and returns how many blocks they are.
template <typename Apply, typename Precondition>
void launch_solve(Prepared& system, const float* right_hand_side, float* solution, Solve& solve,
                  float tolerance, cudaStream_t stream, Apply&& apply,
                  Precondition&& precondition) {
  const auto count = solve.count;
  const auto blocks = blocks_of(count);
  const auto turn = [&] {
    launch_flow_pcg_turn(solve.preconditioned.data(), solve.direction.data(), solve.scalars,
                         solve.counters, count, stream);
    check_launch("CUDA flow direction");
  };
  launch_flow_pcg_initialize(right_hand_side, solution, solve.residual.data(),
                             system.partials.data(), count, stream);
  check_launch("CUDA flow solve start");
  const std::uint32_t first_weighed =
      precondition(solve.residual.data(), solve.preconditioned.data());
  launch_flow_pcg_begin(solve.scalars, solve.counters, tolerance * tolerance,
                        system.partials.data(), system.weighed.data(), blocks, first_weighed,
                        stream);
  check_launch("CUDA flow solve start");
  turn();
  auto& graph = system.iterations[solution];
  for (std::uint32_t iteration = 0; iteration < solve.budget; ++iteration) {
    graph.run(
        stream,
        [&] {
          apply(solve.direction.data(), solve.transformed.data());
          launch_flow_pcg_step_length(solve.scalars, solve.counters, system.partials.data(), blocks,
                                      stream);
          check_launch("CUDA flow step length");
          launch_flow_pcg_step(solution, solve.residual.data(), solve.direction.data(),
                               solve.transformed.data(), solve.scalars, system.partials.data(),
                               count, stream);
          check_launch("CUDA flow step");
          const std::uint32_t weighed =
              precondition(solve.residual.data(), solve.preconditioned.data());
          launch_flow_pcg_step_weight(solve.scalars, solve.counters, system.partials.data(),
                                      system.weighed.data(), blocks, weighed, stream);
          check_launch("CUDA flow step weight");
          turn();
        },
        solve.scalars);
  }
}

// Sets the iterations a solve's next run launches from how its last went: a
// little more than it took, or twice as many if it did not reach its
// tolerance. A preconditioner may stop short; the outer iteration allows for
// one that varies. Returns the iterations the last run took.
std::uint32_t settle(Solve& solve, const std::uint32_t* counters, std::uint32_t limit,
                     const char* label) {
  const auto iterations = counters[flow_iterations];
  static constexpr std::array<const char*, 6> failures{
      "",
      "encountered non-positive curvature",
      "produced a non-finite step",
      "produced a non-finite residual",
      "encountered a preconditioner breakdown",
      "produced a non-finite direction",
  };
  const auto failure = counters[flow_failure];
  if (failure != 0) {
    throw std::runtime_error(std::string(label) + " conjugate gradient " +
                             failures[std::min<std::uint32_t>(failure, 5)]);
  }
  if (counters[flow_converged] != 0) {
    solve.budget = iterations + std::max<std::uint32_t>(2, iterations / 4);
  } else {
    solve.budget = solve.budget > limit / 2 ? limit : 2 * solve.budget;
  }
  solve.budget = std::clamp<std::uint32_t>(solve.budget, 2, limit);
  return iterations;
}

// Launches the block preconditioner from one block vector into another. The
// pressure answers the least-squares commutator, and the velocity then
// answers that pressure, which makes the preconditioner block triangular.
void launch_precondition(Prepared& system, const float* input, float* output, float tolerance,
                         cudaStream_t stream) {
  const auto& grid = system.grid;
  const auto faces = grid.total_face_count;
  const auto sites = grid.site_count;
  const auto* input_pressure = input + faces;
  auto* output_pressure = output + faces;
  const auto solve_pressure = [&](const float* right_hand_side, float* solution, Solve& solve) {
    auto& level = *system.levels.front();
    launch_solve(
        system, right_hand_side, solution, solve, tolerance, stream,
        [&](const float* x, float* y) {
          // L = -D M^-1 G over the sites an open face holds, as the finest
          // level's stencil.
          launch_pressure_operator_dot(x, y, level.diagonal.data(), level.lower.data(),
                                       level.upper.data(), system.partials.data(), solve.counters,
                                       level.data, stream);
          check_launch("CUDA pressure operator");
        },
        [&](const float* residual, float* preconditioned) {
          return launch_cycle(system.levels, residual, preconditioned, system.weighed.data(),
                              stream);
        });
  };
  const auto gradient = [&](const float* pressure) {
    launch_resolved_flow_gradient(pressure, system.fluid.data(), system.active.data(),
                                  system.gradient.data(), grid, stream);
    check_launch("CUDA preconditioner gradient");
  };
  divide(input_pressure, system.held.data(), system.sought.data(), sites, stream);
  solve_pressure(system.sought.data(), system.first.data(), system.pressure_first);
  gradient(system.first.data());
  divide(system.gradient.data(), system.face_diagonal.data(), system.scaled.data(), faces, stream);
  launch_resolved_flow_momentum(system.scaled.data(), system.active.data(), system.exists.data(),
                                system.face_drag.data(), system.gradient.data(), grid, stream);
  check_launch("CUDA preconditioner commutator");
  divide(system.gradient.data(), system.face_diagonal.data(), system.scaled.data(), faces, stream);
  launch_resolved_flow_divergence(system.scaled.data(), system.flux_weight.data(),
                                  system.fluid.data(), system.second.data(), grid, stream);
  check_launch("CUDA preconditioner divergence");
  divide(system.second.data(), system.held.data(), system.sought.data(), sites, stream);
  solve_pressure(system.sought.data(), system.second.data(), system.pressure_second);
  divide(input_pressure, system.free_diagonal.data(), output_pressure, sites, stream);
  combine(system.second.data(), output_pressure, -1.0 / system.continuity_scale,
          -1.0F / system.continuity_scale, sites, stream);
  gradient(output_pressure);
  launch_flow_vector_subtract(input, system.gradient.data(), system.scaled.data(), faces, stream);
  check_launch("CUDA preconditioner reduction");
  launch_solve(
      system, system.scaled.data(), output, system.momentum, tolerance, stream,
      [&](const float* x, float* y) {
        launch_resolved_flow_momentum_dot(x, system.active.data(), system.exists.data(),
                                          system.face_drag.data(), y, system.partials.data(),
                                          system.momentum.counters, grid, stream);
        check_launch("CUDA preconditioner momentum");
      },
      [&](const float* residual, float* preconditioned) {
        // One cycle for each velocity component, over its own faces. Each
        // leaves its blocks after those of the component before.
        std::uint32_t blocks = 0;
        for (std::size_t component = 0; component < 3; ++component) {
          const auto offset = grid.face_offsets[component];
          blocks += launch_cycle(system.momentum_levels[component], residual + offset,
                                 preconditioned + offset, system.weighed.data() + blocks, stream);
        }
        return blocks;
      });
}

// output = K input for the block system.
void launch_block_operator(Prepared& system, const float* input, float* output,
                           cudaStream_t stream) {
  launch_resolved_flow_block_operator(input, system.active.data(), system.exists.data(),
                                      system.face_drag.data(), system.flux_weight.data(),
                                      system.fluid.data(), output, system.continuity_scale,
                                      system.grid, stream);
  check_launch("CUDA resolved-flow operator");
}

// Solves one resolved block system and returns its velocity on every face
// and its pressure at every site. A block vector is one buffer, the faces
// and then the sites. Each step of the outer iteration is launched whole:
// the preconditioner with its three inner solves, the operator, and the
// projections of what it makes on the vectors before, and the host then
// waits once to read how the solves went and what the projections were. The
// refinement that calls this measures the solution's residual and
// divergence, so the result carries only what the solve alone knows.
detail::ResolvedSystemSolve solve_resolved_system(ResolvedFlowState& state,
                                                  const detail::ResolvedFlowSystem& system,
                                                  const detail::ResolvedSolveControls& parameters,
                                                  cudaStream_t stream) {
  using Impl = ResolvedFlowState::Impl;
  auto& held = state.impl().prepare(system, stream);
  const auto faces = held.grid.total_face_count;
  const auto sites = held.grid.site_count;
  const auto total = held.total;
  auto* pool = &held.pool;
  struct Block {
    std::unique_ptr<DeviceBuffer<float>> buffer;
  };
  using Vector = std::shared_ptr<Block>;
  detail::FlexibleKrylovOperations<Vector> ops;
  ops.make_zero = [&]() -> Vector {
    std::unique_ptr<DeviceBuffer<float>> buffer;
    if (pool->empty()) {
      buffer = std::make_unique<DeviceBuffer<float>>(total, "CUDA Krylov vector");
    } else {
      buffer = std::move(pool->back());
      pool->pop_back();
    }
    check_cuda(
        cudaMemsetAsync(buffer->data(), 0, static_cast<std::size_t>(total) * sizeof(float), stream),
        "zero CUDA Krylov vector");
    // A vector returns to the pool when the solve lets go of it.
    return Vector(new Block{std::move(buffer)}, [pool](Block* block) {
      pool->push_back(std::move(block->buffer));
      delete block;
    });
  };
  ops.copy = [&](const Vector& source, Vector& target) {
    combine(source->buffer->data(), target->buffer->data(), 1, 0, total, stream);
  };
  ops.axpy = [&](Vector& target, double alpha, const Vector& source) {
    combine(source->buffer->data(), target->buffer->data(), alpha, 1, total, stream);
  };
  std::vector<float> host_partials(blocks_of(total));
  // The norm that judges convergence is summed in binary64.
  const auto read_partials = [&] {
    check_cuda(
        cudaMemcpyAsync(host_partials.data(), held.partials.data(),
                        host_partials.size() * sizeof(float), cudaMemcpyDeviceToHost, stream),
        "failed to download CUDA flow reduction");
    check_cuda(cudaStreamSynchronize(stream), "CUDA flow reduction failed");
    double sum = 0.0;
    for (const auto value : host_partials) {
      sum += value;
    }
    return sum;
  };
  ops.dot = [&](const Vector& a, const Vector& b) {
    launch_flow_dot_partial(a->buffer->data(), b->buffer->data(), held.partials.data(), total,
                            stream);
    check_launch("failed to launch CUDA flow reduction");
    return read_partials();
  };
  ops.apply = [&](const Vector& input, Vector& output) {
    launch_block_operator(held, input->buffer->data(), output->buffer->data(), stream);
  };
  std::uint64_t inner_iterations = 0;
  std::array<std::uint32_t, Impl::solve_count * flow_counter_count> counters{};
  // Waits for what was launched and reads how the three inner solves went.
  const auto settle_all = [&] {
    check_cuda(
        cudaMemcpyAsync(counters.data(), held.counters.data(),
                        counters.size() * sizeof(std::uint32_t), cudaMemcpyDeviceToHost, stream),
        "failed to download CUDA flow solve counters");
    check_cuda(cudaStreamSynchronize(stream), "CUDA resolved-flow preconditioner failed");
    inner_iterations +=
        settle(held.momentum, counters.data(), parameters.max_inner_iterations, "CUDA momentum");
    inner_iterations += settle(held.pressure_first, counters.data() + flow_counter_count,
                               parameters.max_inner_iterations, "CUDA pressure");
    inner_iterations += settle(held.pressure_second, counters.data() + 2 * flow_counter_count,
                               parameters.max_inner_iterations, "CUDA pressure");
  };
  ops.precondition = [&](const Vector& input, Vector& output) {
    launch_precondition(held, input->buffer->data(), output->buffer->data(),
                        parameters.inner_relative_tolerance, stream);
    settle_all();
  };
  std::array<float, Impl::max_projections> projections{};
  ops.arnoldi = [&](const std::vector<Vector>& basis, Vector& direction, Vector& next) {
    if (basis.size() > Impl::max_basis) {
      throw std::logic_error("a Krylov basis outgrew the CUDA projections");
    }
    const auto count = static_cast<std::uint32_t>(basis.size());
    auto* work = held.work.data();
    launch_precondition(held, basis.back()->buffer->data(), direction->buffer->data(),
                        parameters.inner_relative_tolerance, stream);
    launch_block_operator(held, direction->buffer->data(), work, stream);
    // Twice-modified Gram-Schmidt limits loss of orthogonality in binary32.
    // Taking out one projection and reducing the next are one pass over the
    // remainder; the last reduces its norm.
    const auto steps = 2 * count;
    const auto norm_place = steps;
    const auto inverse_place = norm_place + 1;
    const auto reduce = [&](std::uint32_t place) {
      launch_flow_partial_reduce(held.partials.data(), held.projections.data(), blocks_of(total),
                                 place, stream);
      check_launch("CUDA Arnoldi reduction");
    };
    launch_flow_dot_partial(basis.front()->buffer->data(), work, held.partials.data(), total,
                            stream);
    check_launch("CUDA Arnoldi projection");
    for (std::uint32_t step = 0; step < steps; ++step) {
      reduce(step);
      const float* following =
          step + 1 == steps ? nullptr : basis[(step + 1) % count]->buffer->data();
      launch_flow_vector_project_dot(basis[step % count]->buffer->data(), work, following,
                                     held.projections.data(), held.partials.data(), step, total,
                                     stream);
      check_launch("CUDA Arnoldi projection");
    }
    reduce(norm_place);
    launch_flow_scalar_inverse_root(held.projections.data(), norm_place, inverse_place, stream);
    check_launch("CUDA Arnoldi norm");
    launch_flow_vector_scale(work, next->buffer->data(), held.projections.data(), inverse_place,
                             total, stream);
    check_launch("CUDA Arnoldi vector");
    // Read the two packed projection passes and the squared norm.
    check_cuda(cudaMemcpyAsync(projections.data(), held.projections.data(),
                               (norm_place + 1) * sizeof(float), cudaMemcpyDeviceToHost, stream),
               "failed to download CUDA Arnoldi projections");
    settle_all();
    std::vector<double> column(count + 1, 0.0);
    for (std::uint32_t index = 0; index < count; ++index) {
      column[index] =
          static_cast<double>(projections[index]) + static_cast<double>(projections[count + index]);
    }
    column[count] = std::sqrt(std::max(0.0, static_cast<double>(projections[norm_place])));
    return column;
  };
  ops.residual = [&](const Vector& solution, const Vector& right, Vector& residual) {
    launch_block_operator(held, solution->buffer->data(), held.work.data(), stream);
    launch_flow_vector_subtract(right->buffer->data(), held.work.data(), residual->buffer->data(),
                                total, stream);
    check_launch("CUDA resolved-flow residual");
    launch_flow_dot_partial(residual->buffer->data(), residual->buffer->data(),
                            held.partials.data(), total, stream);
    check_launch("CUDA resolved-flow residual norm");
    return read_partials();
  };
  ops.advance = [&](Vector& solution, const std::vector<double>& weights,
                    const std::vector<Vector>& directions) {
    for (std::size_t index = 0; index < weights.size(); ++index) {
      combine(directions[index]->buffer->data(), solution->buffer->data(), weights[index], 1, total,
              stream);
    }
  };
  std::vector<float> host(total, 0.0F);
  std::copy(system.force().begin(), system.force().end(), host.begin());
  if (!system.continuity().empty()) {
    std::copy(system.continuity().begin(), system.continuity().end(), host.begin() + faces);
  }
  auto rhs = ops.make_zero();
  upload(*rhs->buffer, std::span<const float>(host), stream,
         "failed to upload CUDA block right-hand side");
  // The upload reads the host's array, which the download below overwrites.
  check_cuda(cudaStreamSynchronize(stream), "failed to upload CUDA block right-hand side");
  const auto solution = detail::flexible_gmres(ops, rhs, parameters.relative_tolerance,
                                               parameters.max_outer_iterations);
  host = download(*solution.solution->buffer, stream, "failed to download CUDA block solution");
  return {
      .velocity = {host.begin(), host.begin() + faces},
      .pressure = {host.begin() + faces, host.begin() + faces + sites},
      .outer_iterations = solution.iterations,
      .inner_iterations = inner_iterations,
      .relative_residual = static_cast<float>(solution.relative_residual),
      .momentum_relative_residual = 0.0F,
      .divergence_rms = 0.0,
  };
}

}  // namespace

ResolvedFlowResult solve_resolved_flow(ResolvedFlowState& state, const SignalGridSpec& spec,
                                       std::span<const float> drag,
                                       const ResolvedFlowParameters& parameters,
                                       cudaStream_t stream) {
  return detail::solve_resolved_axis_flow(
      spec, drag, parameters,
      [&](const detail::ResolvedFlowSystem& system, const detail::ResolvedSolveControls& controls) {
        return solve_resolved_system(state, system, controls, stream);
      });
}

ResolvedPortFlowResult solve_resolved_port_flow(ResolvedFlowState& state,
                                                const SignalGridSpec& spec,
                                                std::span<const FlowPort> ports,
                                                std::span<const float> drag,
                                                const ResolvedPortFlowParameters& parameters,
                                                cudaStream_t stream) {
  return detail::solve_resolved_port_flow(
      spec, ports, drag, parameters,
      [&](const detail::ResolvedFlowSystem& system, const detail::ResolvedSolveControls& controls) {
        return solve_resolved_system(state, system, controls, stream);
      });
}

namespace {

// div(u u) at every face of a system that carries flow.
std::vector<float> convect(ResolvedFlowState& state, const detail::ResolvedFlowSystem& system,
                           std::span<const float> velocity, cudaStream_t stream) {
  auto& held = state.impl().prepare(system, stream);
  upload(held.scaled, velocity, stream, "failed to upload CUDA convected velocity");
  launch_resolved_flow_convection(held.scaled.data(), held.active.data(), held.exists.data(),
                                  held.gradient.data(), held.grid, stream);
  check_launch("CUDA resolved-flow convection");
  return download(held.gradient, stream, "failed to download CUDA momentum flux divergence");
}

}  // namespace

InertialFlowResult advance_inertial_flow(ResolvedFlowState& state, const SignalGridSpec& spec,
                                         std::span<const FlowPort> ports,
                                         std::span<const float> drag, const FlowState& flow,
                                         const InertialFlowParameters& parameters,
                                         cudaStream_t stream) {
  return detail::advance_inertial_port_flow(
      spec, ports, drag, flow, parameters,
      [&](const detail::ResolvedFlowSystem& system, const detail::ResolvedSolveControls& controls) {
        return solve_resolved_system(state, system, controls, stream);
      },
      [&](const detail::ResolvedFlowSystem& system, std::span<const float> velocity) {
        return convect(state, system, velocity, stream);
      });
}

std::vector<float> wall_shear_stress(const SignalGridSpec& spec, float viscosity,
                                     cudaStream_t stream) {
  spec.validate();
  if (!std::isfinite(viscosity) || viscosity <= 0.0F) {
    throw std::invalid_argument("flow viscosity must be finite and positive");
  }
  if (!spec.velocity_field.has_value()) {
    throw std::invalid_argument("wall shear stress needs a velocity field");
  }
  const detail::FlowGridLayout layout(spec);
  const auto grid = make_grid_parameters(layout);
  const auto inputs = detail::wall_shear_inputs(spec, layout);
  std::vector<std::uint8_t> fluid(layout.site_count());
  for (std::size_t site = 0; site < fluid.size(); ++site) {
    fluid[site] = spec.solid_site(site) ? 0 : 1;
  }
  const auto periodic = [](const GridBoundary& boundary) {
    return boundary.kind == GridBoundaryKind::periodic ? 1U : 0U;
  };
  const WallShearParameters parameters{
      .periodic = {periodic(spec.x_lower), periodic(spec.y_lower), periodic(spec.z_lower)},
      .viscosity = viscosity,
  };
  DeviceBuffer<float> velocity_buffer(grid.total_face_count,
                                      "failed to allocate CUDA wall shear velocity");
  DeviceBuffer<std::uint8_t> fluid_buffer(grid.site_count,
                                          "failed to allocate CUDA wall shear fluid mask");
  DeviceBuffer<float> reach_buffer(grid.site_count, "failed to allocate CUDA wall shear reach");
  DeviceBuffer<float> shear_buffer(grid.site_count, "failed to allocate CUDA wall shear");
  upload(velocity_buffer, std::span<const float>(inputs.velocity), stream,
         "failed to upload CUDA wall shear velocity");
  upload(reach_buffer, std::span<const float>(inputs.reach), stream,
         "failed to upload CUDA wall shear reach");
  upload(fluid_buffer, std::span<const std::uint8_t>(fluid), stream,
         "failed to upload CUDA wall shear fluid mask");
  launch_resolved_flow_wall_shear(velocity_buffer.data(), fluid_buffer.data(), reach_buffer.data(),
                                  shear_buffer.data(), grid, parameters, stream);
  check_launch("failed to launch CUDA wall shear stress");
  return download(shear_buffer, stream, "failed to download CUDA wall shear");
}

// Each flow kernel CUDA computes, by its name across the engine.
detail::ProbeOutputs probe_flow_kernel(std::uint32_t device_index,
                                       const detail::KernelProbe& probe) {
  probe.spec.validate();
  const detail::FlowGridLayout layout(probe.spec);
  const auto grid = make_grid_parameters(layout);
  const auto faces = layout.total_face_count();
  check_cuda(cudaSetDevice(static_cast<int>(device_index)), "failed to select the CUDA device");
  cudaStream_t stream = nullptr;
  check_cuda(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking),
             "failed to create a CUDA probe stream");
  const std::unique_ptr<CUstream_st, decltype(&cudaStreamDestroy)> owned(stream,
                                                                         &cudaStreamDestroy);
  const auto uploaded = [&]<typename T>(const std::vector<T>& values, const char* description) {
    auto buffer = std::make_unique<DeviceBuffer<T>>(values.size(), description);
    upload(*buffer, std::span<const T>(values), stream, description);
    return buffer;
  };
  if (probe.kernel == "resolved_flow_momentum") {
    const auto input = uploaded(probe.floats("input"), "CUDA probe input");
    const auto active = uploaded(probe.mask("active"), "CUDA probe active mask");
    const auto exists = uploaded(probe.mask("exists"), "CUDA probe face mask");
    const auto drag = uploaded(probe.floats("face_drag"), "CUDA probe face drag");
    DeviceBuffer<float> output(faces, "CUDA probe output");
    launch_resolved_flow_momentum(input->data(), active->data(), exists->data(), drag->data(),
                                  output.data(), grid, stream);
    check_launch("failed to launch the CUDA resolved momentum probe");
    return {{"output", detail::widen(download(output, stream, "CUDA probe output"))}};
  }
  if (probe.kernel == "resolved_flow_gradient") {
    const auto pressure = uploaded(probe.floats("pressure"), "CUDA probe pressure");
    const auto fluid = uploaded(probe.mask("fluid"), "CUDA probe fluid mask");
    const auto active = uploaded(probe.mask("active"), "CUDA probe active mask");
    DeviceBuffer<float> gradient(faces, "CUDA probe gradient");
    launch_resolved_flow_gradient(pressure->data(), fluid->data(), active->data(), gradient.data(),
                                  grid, stream);
    check_launch("failed to launch the CUDA resolved gradient probe");
    return {{"gradient", detail::widen(download(gradient, stream, "CUDA probe gradient"))}};
  }
  if (probe.kernel == "resolved_flow_divergence") {
    const auto velocity = uploaded(probe.floats("velocity"), "CUDA probe velocity");
    const auto fluid = uploaded(probe.mask("fluid"), "CUDA probe fluid mask");
    const auto weight = uploaded(probe.floats("weight"), "CUDA probe face weight");
    DeviceBuffer<float> divergence(layout.site_count(), "CUDA probe divergence");
    launch_resolved_flow_divergence(velocity->data(), weight->data(), fluid->data(),
                                    divergence.data(), grid, stream);
    check_launch("failed to launch the CUDA resolved divergence probe");
    return {{"divergence", detail::widen(download(divergence, stream, "CUDA probe divergence"))}};
  }
  if (probe.kernel == "resolved_flow_convection") {
    const auto velocity = uploaded(probe.floats("velocity"), "CUDA probe velocity");
    const auto active = uploaded(probe.mask("active"), "CUDA probe active mask");
    const auto exists = uploaded(probe.mask("exists"), "CUDA probe face mask");
    DeviceBuffer<float> output(faces, "CUDA probe output");
    launch_resolved_flow_convection(velocity->data(), active->data(), exists->data(), output.data(),
                                    grid, stream);
    check_launch("failed to launch the CUDA resolved convection probe");
    return {{"output", detail::widen(download(output, stream, "CUDA probe output"))}};
  }
  if (probe.kernel == "resolved_flow_wall_shear") {
    const auto flag = [&](const char* name) { return probe.scalar(name) != 0.0F ? 1U : 0U; };
    const WallShearParameters parameters{
        .periodic = {flag("periodic_x"), flag("periodic_y"), flag("periodic_z")},
        .viscosity = probe.scalar("viscosity"),
    };
    const auto velocity = uploaded(probe.floats("velocity"), "CUDA probe velocity");
    const auto fluid = uploaded(probe.mask("fluid"), "CUDA probe fluid mask");
    const auto reach = uploaded(probe.floats("reach"), "CUDA probe reach");
    DeviceBuffer<float> shear(grid.site_count, "CUDA probe shear");
    launch_resolved_flow_wall_shear(velocity->data(), fluid->data(), reach->data(), shear.data(),
                                    grid, parameters, stream);
    check_launch("failed to launch the CUDA wall shear probe");
    return {{"shear", detail::widen(download(shear, stream, "CUDA probe shear"))}};
  }
  if (probe.kernel == "resolved_flow_block_operator") {
    const auto input = uploaded(probe.floats("input"), "CUDA probe input");
    const auto active = uploaded(probe.mask("active"), "CUDA probe active mask");
    const auto exists = uploaded(probe.mask("exists"), "CUDA probe face mask");
    const auto drag = uploaded(probe.floats("face_drag"), "CUDA probe face drag");
    const auto weight = uploaded(probe.floats("weight"), "CUDA probe face weight");
    const auto fluid = uploaded(probe.mask("fluid"), "CUDA probe fluid mask");
    DeviceBuffer<float> output(faces + layout.site_count(), "CUDA probe output");
    launch_resolved_flow_block_operator(input->data(), active->data(), exists->data(), drag->data(),
                                        weight->data(), fluid->data(), output.data(),
                                        probe.scalar("continuity_scale"), grid, stream);
    check_launch("failed to launch the CUDA resolved block operator probe");
    return {{"output", detail::widen(download(output, stream, "CUDA probe output"))}};
  }
  if (probe.kernel == "resolved_flow_solve") {
    ResolvedFlowState state;
    return detail::probe_resolved_solve(probe, [&](const detail::ResolvedFlowSystem& system,
                                                   const detail::ResolvedSolveControls& controls) {
      return solve_resolved_system(state, system, controls, stream);
    });
  }
  if (probe.kernel == "pressure_operator_dot") {
    // The finest level of a pressure hierarchy over the grid, and the block
    // partials of the dot added as a solve's step length adds them.
    const auto sites = checked_count(layout.site_count(), "pressure probe site count");
    const auto& dimensions = layout.dimensions();
    PressureLevelParameters level{};
    for (std::size_t axis = 0; axis < 3; ++axis) {
      level.dimensions[axis] = dimensions[axis];
      level.coarse_dimensions[axis] = 1;
    }
    level.site_count = sites;
    level.weight = detail::pressure_smoothing_weight;
    const auto input = uploaded(probe.floats("input"), "CUDA probe input");
    const auto diagonal = uploaded(probe.floats("diagonal"), "CUDA probe diagonal");
    const auto lower = uploaded(probe.floats("lower"), "CUDA probe lower weights");
    const auto upper = uploaded(probe.floats("upper"), "CUDA probe upper weights");
    const std::uint32_t blocks = (sites + flow_reduction_width - 1) / flow_reduction_width;
    DeviceBuffer<float> output(sites, "CUDA probe output");
    DeviceBuffer<float> partials(blocks, "CUDA probe partials");
    DeviceBuffer<float> scalars(1, "CUDA probe dot");
    launch_pressure_operator_dot(input->data(), output.data(), diagonal->data(), lower->data(),
                                 upper->data(), partials.data(), nullptr, level, stream);
    check_launch("failed to launch the CUDA pressure operator probe");
    launch_flow_partial_reduce(partials.data(), scalars.data(), blocks, 0, stream);
    check_launch("failed to launch the CUDA pressure operator probe's reduction");
    return {{"output", detail::widen(download(output, stream, "CUDA probe output"))},
            {"dot", detail::widen(download(scalars, stream, "CUDA probe dot"))}};
  }
  if (probe.kernel == "depth_flow_operator") {
    const auto count = checked_count(probe.input("input").size(), "depth probe active site count");
    const auto input = uploaded(probe.input("input"), "CUDA probe input");
    const auto neighbors = uploaded(probe.indices("neighbors"), "CUDA probe neighbors");
    const auto conductance = uploaded(probe.floats("conductance"), "CUDA probe conductance");
    const auto boundary =
        uploaded(probe.floats("boundary_conductance"), "CUDA probe boundary conductance");
    DeviceBuffer<double> output(count, "CUDA probe output");
    launch_depth_flow_operator_double(input->data(), neighbors->data(), conductance->data(),
                                      boundary->data(), output.data(), depth_flow_scales(layout),
                                      count, stream);
    check_launch("failed to launch the CUDA depth-averaged operator probe");
    return {{"output", download(output, stream, "CUDA probe output")}};
  }
  if (probe.kernel == "depth_flow_velocity") {
    const auto pressure = uploaded(probe.input("pressure"), "CUDA probe pressure");
    const auto mobility = uploaded(probe.floats("mobility"), "CUDA probe mobility");
    const auto face_conductance =
        uploaded(probe.floats("face_conductance"), "CUDA probe face conductance");
    const auto face_pressure = uploaded(probe.floats("face_pressure"), "CUDA probe face pressure");
    DeviceBuffer<float> velocity(faces, "CUDA probe velocity");
    launch_depth_flow_velocity_double(pressure->data(), mobility->data(), face_conductance->data(),
                                      face_pressure->data(), velocity.data(), grid, stream);
    check_launch("failed to launch the CUDA depth-averaged velocity probe");
    return {{"velocity", detail::widen(download(velocity, stream, "CUDA probe velocity"))}};
  }
  throw detail::unknown_probe_kernel("CUDA", probe.kernel);
}

}  // namespace microsimulator::cuda
