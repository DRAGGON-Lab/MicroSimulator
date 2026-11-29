#pragma once

#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>

#include "microsimulator/constraints.hpp"
#include "microsimulator/contact_graph.hpp"
#include "microsimulator/types.hpp"

// Analysis datasets: an ordered sequence of checkpoints as tables and arrays
// that analysis tools read without the engine.
//
// A dataset is a folder. `frames.parquet`, `cells.parquet`, and
// `species.parquet` hold one row for each frame, each cell of each frame, and
// each species level of each cell; `contacts.parquet` and
// `external_contacts.parquet` hold the contacts of each frame when asked for.
// `signals.zarr` holds the signal grids, one group for each run of frames
// that share a grid. `manifest.json` names the sources and options, states
// each table's rows, columns, and SHA-256, and carries the dataset's
// identity: the SHA-256 of the RFC 8785 canonical JSON of everything else it
// states.
namespace microsimulator {

inline constexpr std::string_view analysis_format = "microsimulator-analysis";
inline constexpr std::uint32_t analysis_format_version = 4;

// Raised when an analysis dataset cannot be constructed safely.
class AnalysisError : public std::invalid_argument {
 public:
  using std::invalid_argument::invalid_argument;
};

struct AnalysisOptions {
  // The backend each checkpoint's simulation is continued on to be read.
  Backend backend{};
  // Finds the contacts between cells of each frame and writes them.
  bool include_contacts{false};
  // Finds the contacts between cells and constraints and writes them.
  bool include_external_contacts{false};
  ContactParameters contact_parameters{};
  ConstraintContactParameters constraint_parameters{};
  // Names each source by its whole path in place of its file name.
  bool path_provenance{false};
  // Replaces a dataset already at the destination.
  bool replace{false};
};

struct AnalysisSummary {
  std::filesystem::path output;
  std::string dataset_id;
  std::size_t frame_count{0};
  std::size_t cell_rows{0};
  std::size_t species_rows{0};
  std::size_t contact_rows{0};
  std::size_t external_contact_rows{0};
  std::size_t signal_epochs{0};
};

// Writes the dataset of the checkpoints, in the order given, which is the
// order of its frames. A checkpoint at a time before the one ahead of it is
// refused. The dataset is assembled beside its destination and moved into
// place whole, and nothing is left behind when the export fails. Equal
// checkpoints and options give an equal dataset, byte for byte.
[[nodiscard]] AnalysisSummary export_dataset(std::span<const std::filesystem::path> checkpoints,
                                             const std::filesystem::path& output,
                                             const AnalysisOptions& options = {});

}  // namespace microsimulator
