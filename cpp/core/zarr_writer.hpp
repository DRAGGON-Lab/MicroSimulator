#pragma once

#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "microsimulator/json.hpp"

namespace microsimulator::detail {

// A Zarr format 3 store on disk, written a node at a time.
//
// Every array is little-endian in C order, cut into regular chunks under the
// default chunk keys, and each chunk is a Zstandard frame at level 7 that
// ends with a checksum. A chunk at the far edge of an array is padded with
// zeros to the whole chunk shape.
class ZarrStore {
 public:
  // Makes the store's folder and its root group with the attributes.
  ZarrStore(std::filesystem::path root, const JsonValue& attributes);

  // Adds a group at a path under the root, such as "epoch-0000".
  void add_group(const std::string& path, const JsonValue& attributes);

  // Adds an array at a path under the root. `data_type` is its Zarr name,
  // such as "float32", and `bytes` holds `item_size` bytes for each element
  // of `shape`.
  void add_array(const std::string& path, std::string_view data_type, std::size_t item_size,
                 const std::vector<std::size_t>& shape, const std::vector<std::size_t>& chunks,
                 const std::vector<std::string>& dimension_names, std::string_view bytes);

  // The SHA-256 of the store's tree: for each file in order of its path's
  // elements, the length of its relative path as eight big-endian bytes, the
  // path with `/` between its elements, and the SHA-256 of its contents.
  [[nodiscard]] std::string tree_digest() const;

 private:
  void write(const std::string& relative, std::string_view bytes);

  std::filesystem::path root_;
  // Each file written, by its relative path, with the digest of its contents.
  std::vector<std::pair<std::string, std::string>> files_;
};

}  // namespace microsimulator::detail
