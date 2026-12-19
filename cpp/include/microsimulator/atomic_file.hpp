#pragma once

#include <cstddef>
#include <filesystem>
#include <stdexcept>
#include <string>
#include <string_view>

namespace microsimulator {

// Raised when a file cannot be read or written.
class FileError : public std::runtime_error {
 public:
  using std::runtime_error::runtime_error;
};

// The path as UTF-8 text, for use in messages.
[[nodiscard]] std::string path_text(const std::filesystem::path& path);

// Replaces the destination with the contents in one step. The bytes are
// written to a hidden sibling named ".<name>.<random>.tmp", flushed to
// storage, and renamed over the destination, so a reader sees either the
// previous file or the complete new one. The sibling is removed on failure.
void write_file_atomically(const std::filesystem::path& destination, std::string_view contents);

// Writes a file in place, for one inside a folder no reader sees yet.
void write_file(const std::filesystem::path& path, std::string_view contents);

// A hidden folder beside a destination, filled and then moved into its place.
// It is removed unless it is published.
class StagedFolder {
 public:
  explicit StagedFolder(std::filesystem::path destination);
  StagedFolder(const StagedFolder&) = delete;
  StagedFolder& operator=(const StagedFolder&) = delete;
  ~StagedFolder();

  [[nodiscard]] const std::filesystem::path& path() const noexcept {
    return path_;
  }

  // Moves the folder to the destination, which must be vacant unless `replace`
  // is set. What is there then moves aside first, returns if the move fails,
  // and is removed once it succeeds.
  void publish(bool replace = false);

 private:
  std::filesystem::path destination_;
  std::filesystem::path path_;
};

// Reads at most limit bytes from the start of the file.
[[nodiscard]] std::string read_file_prefix(const std::filesystem::path& source, std::size_t limit);

}  // namespace microsimulator
