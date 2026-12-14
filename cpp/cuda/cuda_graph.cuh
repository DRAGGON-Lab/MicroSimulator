#pragma once
#include <cuda_runtime.h>

#include <stdexcept>
#include <string>
#include <type_traits>

namespace microsimulator::cuda {
// One executable per stable sequence. The owning workspace fixes the stream,
// device and any arguments omitted from the key for the lifetime of the graph.
class LaunchGraph {
 public:
  LaunchGraph() = default;
  LaunchGraph(const LaunchGraph&) = delete;
  LaunchGraph& operator=(const LaunchGraph&) = delete;
  ~LaunchGraph() {
    reset();
  }

  void reset() noexcept {
    if (exec_) cudaGraphExecDestroy(exec_);
    exec_ = nullptr;
  }

  template <class Launch, class... Args>
  void run(cudaStream_t stream, Launch launch, const Args&... args) {
    static_assert((std::is_trivially_copyable_v<Args> && ...));
    scratch_.clear();
    (scratch_.append(reinterpret_cast<const char*>(&args), sizeof(args)), ...);
    if (exec_ && scratch_ != key_) reset();
    if (!exec_) {
      if (unsupported_) return launch();
      auto status = cudaStreamBeginCapture(stream, cudaStreamCaptureModeThreadLocal);
      if (unsupported(status)) {
        cudaGetLastError();
        unsupported_ = true;
        return launch();
      }
      check(status);
      cudaGraph_t graph{};
      try {
        launch();
      } catch (...) {
        cudaStreamEndCapture(stream, &graph);
        if (graph) cudaGraphDestroy(graph);
        throw;
      }
      check(cudaStreamEndCapture(stream, &graph));
      cudaGraphExec_t executable{};
      status = cudaGraphInstantiate(&executable, graph, 0);
      cudaGraphDestroy(graph);
      if (unsupported(status)) {
        cudaGetLastError();
        unsupported_ = true;
        return launch();
      }
      check(status);
      exec_ = executable;
      key_.swap(scratch_);
    }
    check(cudaGraphLaunch(exec_, stream));
  }

 private:
  static bool unsupported(cudaError_t status) {
    return status == cudaErrorNotSupported || status == cudaErrorStreamCaptureUnsupported;
  }
  static void check(cudaError_t status) {
    if (status != cudaSuccess)
      throw std::runtime_error(std::string("CUDA graph: ") + cudaGetErrorString(status));
  }
  cudaGraphExec_t exec_{};
  std::string key_, scratch_;
  bool unsupported_{};
};
}  // namespace microsimulator::cuda
