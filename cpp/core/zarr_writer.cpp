#include "zarr_writer.hpp"

#include <algorithm>
#include <cstring>
#include <fstream>
#include <stdexcept>

#include "microsimulator/atomic_file.hpp"
#include "microsimulator/sha256.hpp"
#include "zstd_frame.hpp"

namespace microsimulator::detail {

namespace {

constexpr int compression_level = 7;

[[nodiscard]] JsonValue counts_json(const std::vector<std::size_t>& counts) {
  JsonValue::Array items;
  for (const auto count : counts) {
    items.push_back(JsonValue::integer(std::uint64_t{count}));
  }
  return JsonValue::array(std::move(items));
}

[[nodiscard]] JsonValue named(std::string name, JsonValue configuration) {
  return JsonValue::object({
      {"name", JsonValue::string(std::move(name))},
      {"configuration", std::move(configuration)},
  });
}

[[nodiscard]] std::string bytes_of_hex(std::string_view hex) {
  const auto nibble = [](char digit) {
    return static_cast<unsigned>(digit <= '9' ? digit - '0' : digit - 'a' + 10);
  };
  std::string bytes;
  for (std::size_t index = 0; index + 1 < hex.size(); index += 2) {
    bytes.push_back(static_cast<char>((nibble(hex[index]) << 4U) | nibble(hex[index + 1])));
  }
  return bytes;
}

}  // namespace

ZarrStore::ZarrStore(std::filesystem::path root, const JsonValue& attributes)
    : root_(std::move(root)) {
  std::filesystem::create_directories(root_);
  add_group("", attributes);
}

void ZarrStore::write(const std::string& relative, std::string_view bytes) {
  const auto path = root_ / std::filesystem::path(relative);
  std::filesystem::create_directories(path.parent_path());
  std::ofstream file(path, std::ios::binary | std::ios::trunc);
  file.write(bytes.data(), static_cast<std::streamsize>(bytes.size()));
  file.flush();
  if (!file) {
    throw FileError("could not write " + path_text(path));
  }
  files_.emplace_back(relative, sha256_hex(bytes));
}

void ZarrStore::add_group(const std::string& path, const JsonValue& attributes) {
  write((path.empty() ? std::string() : path + "/") + "zarr.json",
        pretty_json(JsonValue::object({
            {"zarr_format", JsonValue::integer(std::uint64_t{3})},
            {"node_type", JsonValue::string("group")},
            {"attributes", attributes},
        })));
}

void ZarrStore::add_array(const std::string& path, std::string_view data_type,
                          std::size_t item_size, const std::vector<std::size_t>& shape,
                          const std::vector<std::size_t>& chunks,
                          const std::vector<std::string>& dimension_names, std::string_view bytes) {
  const std::size_t rank = shape.size();
  std::size_t elements = 1;
  std::size_t chunk_elements = 1;
  for (std::size_t axis = 0; axis < rank; ++axis) {
    elements *= shape[axis];
    chunk_elements *= chunks[axis];
  }
  if (rank == 0 || chunks.size() != rank || dimension_names.size() != rank || chunk_elements == 0 ||
      bytes.size() != elements * item_size) {
    throw std::invalid_argument("a Zarr array's shape, chunks, names, and bytes do not agree");
  }

  JsonValue::Array names;
  for (const auto& name : dimension_names) {
    names.push_back(JsonValue::string(name));
  }
  write(path + "/zarr.json",
        pretty_json(JsonValue::object({
            {"zarr_format", JsonValue::integer(std::uint64_t{3})},
            {"node_type", JsonValue::string("array")},
            {"shape", counts_json(shape)},
            {"data_type", JsonValue::string(std::string(data_type))},
            {"chunk_grid",
             named("regular", JsonValue::object({{"chunk_shape", counts_json(chunks)}}))},
            {"chunk_key_encoding",
             named("default", JsonValue::object({{"separator", JsonValue::string("/")}}))},
            {"fill_value", JsonValue::integer(std::uint64_t{0})},
            {"codecs",
             JsonValue::array({
                 named("bytes", JsonValue::object({{"endian", JsonValue::string("little")}})),
                 named("zstd", JsonValue::object({
                                   {"level", JsonValue::integer(std::int64_t{compression_level})},
                                   {"checksum", JsonValue::boolean(true)},
                               })),
             })},
            {"attributes", JsonValue::object({})},
            {"dimension_names", JsonValue::array(std::move(names))},
            {"storage_transformers", JsonValue::array({})},
        })));
  if (elements == 0) {
    return;
  }

  // The stride, in elements, of each axis of the array and of a chunk.
  std::vector<std::size_t> strides(rank, 1);
  std::vector<std::size_t> chunk_strides(rank, 1);
  for (std::size_t axis = rank - 1; axis > 0; --axis) {
    strides[axis - 1] = strides[axis] * shape[axis];
    chunk_strides[axis - 1] = chunk_strides[axis] * chunks[axis];
  }

  std::vector<std::size_t> chunk_index(rank, 0);
  std::string chunk;
  while (true) {
    chunk.assign(chunk_elements * item_size, '\0');
    // The part of this chunk that lies inside the array, copied a run along
    // the last axis at a time.
    std::vector<std::size_t> extent(rank);
    for (std::size_t axis = 0; axis < rank; ++axis) {
      const auto start = chunk_index[axis] * chunks[axis];
      extent[axis] = std::min(chunks[axis], shape[axis] - start);
    }
    std::vector<std::size_t> within(rank, 0);
    while (true) {
      std::size_t source = 0;
      std::size_t target = 0;
      for (std::size_t axis = 0; axis < rank; ++axis) {
        source += (chunk_index[axis] * chunks[axis] + within[axis]) * strides[axis];
        target += within[axis] * chunk_strides[axis];
      }
      std::memcpy(chunk.data() + target * item_size, bytes.data() + source * item_size,
                  extent[rank - 1] * item_size);
      // Advance every axis but the last.
      std::size_t axis = rank - 1;
      while (axis > 0) {
        --axis;
        if (++within[axis] < extent[axis]) {
          break;
        }
        within[axis] = 0;
        if (axis == 0) {
          axis = rank;
          break;
        }
      }
      if (rank == 1 || axis == rank) {
        break;
      }
    }

    std::string key = path + "/c";
    for (const auto index : chunk_index) {
      key += "/" + std::to_string(index);
    }
    write(key, zstd_frame(chunk, compression_level, true));

    // Advance to the next chunk, the last axis fastest.
    std::size_t axis = rank;
    while (axis > 0) {
      --axis;
      const auto count = (shape[axis] + chunks[axis] - 1) / chunks[axis];
      if (++chunk_index[axis] < count) {
        break;
      }
      chunk_index[axis] = 0;
      if (axis == 0) {
        return;
      }
    }
  }
}

std::string ZarrStore::tree_digest() const {
  // Paths order by their elements, so that a folder's files stay together.
  std::vector<std::pair<std::filesystem::path, const std::pair<std::string, std::string>*>> order;
  order.reserve(files_.size());
  for (const auto& file : files_) {
    order.emplace_back(std::filesystem::path(file.first), &file);
  }
  std::ranges::sort(order, [](const auto& left, const auto& right) {
    return std::ranges::lexicographical_compare(
        left.first, right.first,
        [](const auto& a, const auto& b) { return a.native() < b.native(); });
  });
  std::string message;
  for (const auto& [path, file] : order) {
    const std::uint64_t length = file->first.size();
    for (int shift = 56; shift >= 0; shift -= 8) {
      message.push_back(static_cast<char>((length >> static_cast<unsigned>(shift)) & 0xFFU));
    }
    message.append(file->first);
    message.append(bytes_of_hex(file->second));
  }
  return sha256_hex(message);
}

}  // namespace microsimulator::detail
