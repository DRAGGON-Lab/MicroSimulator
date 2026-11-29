#pragma once

#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <span>
#include <stdexcept>
#include <string_view>

#include "microsimulator/checkpoint_file.hpp"

// Replay export: an ordered sequence of checkpoints as a folder of scenes a
// viewer plays back. The export reads data alone. It loads no model source
// and steps nothing.
namespace microsimulator {

inline constexpr std::string_view replay_format = "microsimulator-replay";
inline constexpr std::uint32_t replay_format_version = 1;

// Raised when an ordered recording cannot be exported without loss.
class ReplayExportError : public std::invalid_argument {
 public:
  using std::invalid_argument::invalid_argument;
};

// The bounds an export holds its input and output to.
struct ReplayLimits {
  std::size_t max_frames{100'000};
  std::size_t max_manifest_bytes{std::size_t{16} * 1024 * 1024};
  std::size_t max_checkpoint_bytes{microsimulator::max_checkpoint_bytes};
};

struct ReplayExportSummary {
  // The bundle's folder, as an absolute path.
  std::filesystem::path output;
  std::size_t frame_count{0};
};

// Writes a replay bundle: `manifest.json` and one scene per checkpoint under
// `frames/`, each scene captured on the CPU from exactly the checkpoint bytes
// whose digest the manifest records.
//
// The order given is the order played. Equal times remain distinct frames,
// and a time before the frame ahead of it is refused. A scene states the
// backend that wrote its checkpoint. The destination must not exist, even as
// an empty folder: the bundle is assembled beside it and moved into place
// whole, and nothing is left behind when the export fails.
[[nodiscard]] ReplayExportSummary export_replay(std::span<const std::filesystem::path> checkpoints,
                                                const std::filesystem::path& output,
                                                const ReplayLimits& limits = {});

}  // namespace microsimulator
