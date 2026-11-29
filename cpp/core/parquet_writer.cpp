#include "parquet_writer.hpp"

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstring>
#include <limits>
#include <optional>
#include <stdexcept>
#include <utility>

#include "zstd_frame.hpp"

namespace microsimulator::detail {

namespace {

// The engine's binary32 and binary64 values are written as they are held.
static_assert(std::endian::native == std::endian::little);

constexpr int compression_level = 7;

// Identifiers of the Parquet format's Thrift definitions.
enum class Physical : std::int32_t {
  boolean = 0,
  int32 = 1,
  int64 = 2,
  real32 = 4,
  real64 = 5,
  bytes = 6
};
constexpr std::int32_t encoding_plain = 0;
constexpr std::int32_t encoding_rle = 3;
constexpr std::int32_t codec_zstd = 6;
constexpr std::int32_t page_data = 0;
constexpr std::int32_t repetition_required = 0;
constexpr std::int32_t repetition_optional = 1;
constexpr std::int32_t converted_utf8 = 0;
constexpr std::int32_t converted_uint8 = 11;
constexpr std::int32_t converted_uint32 = 13;
constexpr std::int32_t converted_uint64 = 14;
constexpr std::int16_t logical_string = 1;
constexpr std::int16_t logical_integer = 10;

// Thrift's compact protocol, as far as the Parquet metadata needs it.
class Thrift {
 public:
  [[nodiscard]] std::string take() {
    return std::move(bytes_);
  }

  void begin_struct() {
    last_ids_.push_back(0);
  }
  void end_struct() {
    bytes_.push_back('\0');
    last_ids_.pop_back();
  }
  void i32(std::int16_t id, std::int32_t value) {
    header(id, 5);
    zigzag(value);
  }
  void i64(std::int16_t id, std::int64_t value) {
    header(id, 6);
    zigzag(value);
  }
  void i8(std::int16_t id, std::int8_t value) {
    header(id, 3);
    bytes_.push_back(static_cast<char>(value));
  }
  void boolean(std::int16_t id, bool value) {
    header(id, value ? 1 : 2);
  }
  void binary(std::int16_t id, std::string_view value) {
    header(id, 8);
    text(value);
  }
  // A field that holds a struct: follow with its fields and `end_struct`.
  void begin_field_struct(std::int16_t id) {
    header(id, 12);
    begin_struct();
  }
  // A field that holds a list: follow with `size` elements.
  void begin_list(std::int16_t id, std::size_t size, std::uint8_t element_type) {
    header(id, 9);
    if (size < 15) {
      bytes_.push_back(static_cast<char>((size << 4U) | element_type));
    } else {
      bytes_.push_back(static_cast<char>(0xF0U | element_type));
      varint(size);
    }
  }
  void list_i32(std::int32_t value) {
    zigzag(value);
  }
  void list_binary(std::string_view value) {
    text(value);
  }

  static constexpr std::uint8_t type_i32 = 5;
  static constexpr std::uint8_t type_binary = 8;
  static constexpr std::uint8_t type_struct = 12;

 private:
  void header(std::int16_t id, std::uint8_t type) {
    const int delta = id - last_ids_.back();
    if (delta > 0 && delta <= 15) {
      bytes_.push_back(static_cast<char>((static_cast<unsigned>(delta) << 4U) | type));
    } else {
      bytes_.push_back(static_cast<char>(type));
      zigzag(id);
    }
    last_ids_.back() = id;
  }
  void varint(std::uint64_t value) {
    while (value >= 0x80U) {
      bytes_.push_back(static_cast<char>((value & 0x7FU) | 0x80U));
      value >>= 7U;
    }
    bytes_.push_back(static_cast<char>(value));
  }
  void zigzag(std::int64_t value) {
    varint((static_cast<std::uint64_t>(value) << 1U) ^ static_cast<std::uint64_t>(value >> 63));
  }
  void text(std::string_view value) {
    varint(value.size());
    bytes_.append(value);
  }

  std::string bytes_;
  std::vector<std::int16_t> last_ids_;
};

template <typename Value>
void append(std::string& bytes, Value value) {
  char held[sizeof(Value)];
  std::memcpy(held, &value, sizeof(Value));
  bytes.append(held, sizeof(Value));
}

[[nodiscard]] Physical physical_of(ParquetType type) noexcept {
  switch (type) {
    case ParquetType::boolean:
      return Physical::boolean;
    case ParquetType::int32:
    case ParquetType::uint8:
    case ParquetType::uint32:
      return Physical::int32;
    case ParquetType::uint64:
      return Physical::int64;
    case ParquetType::float32:
      return Physical::real32;
    case ParquetType::float64:
      return Physical::real64;
    case ParquetType::string:
      return Physical::bytes;
  }
  return Physical::bytes;
}

[[nodiscard]] bool is_real(ParquetType type) noexcept {
  return type == ParquetType::float32 || type == ParquetType::float64;
}

// A number as its plain encoding.
[[nodiscard]] std::string plain(ParquetType type, std::uint64_t integer, double real) {
  std::string bytes;
  switch (type) {
    case ParquetType::boolean:
      bytes.push_back(static_cast<char>(integer & 1U));
      break;
    case ParquetType::int32:
    case ParquetType::uint8:
    case ParquetType::uint32:
      append(bytes, static_cast<std::uint32_t>(integer));
      break;
    case ParquetType::uint64:
      append(bytes, integer);
      break;
    case ParquetType::float32:
      append(bytes, static_cast<float>(real));
      break;
    case ParquetType::float64:
      append(bytes, real);
      break;
    case ParquetType::string:
      break;
  }
  return bytes;
}

// The plain encoding of the values of rows [begin, end) that hold one.
[[nodiscard]] std::string plain_values(const ParquetColumn& column, std::size_t begin,
                                       std::size_t end) {
  const auto held = [&column](std::size_t row) {
    return !column.nullable || column.valid[row] != 0;
  };
  std::string bytes;
  if (column.type == ParquetType::boolean) {
    std::uint8_t packed = 0;
    std::size_t count = 0;
    for (std::size_t row = begin; row < end; ++row) {
      if (!held(row)) {
        continue;
      }
      packed = static_cast<std::uint8_t>(packed | ((column.integers[row] & 1U) << (count % 8)));
      if (++count % 8 == 0) {
        bytes.push_back(static_cast<char>(packed));
        packed = 0;
      }
    }
    if (count % 8 != 0) {
      bytes.push_back(static_cast<char>(packed));
    }
    return bytes;
  }
  for (std::size_t row = begin; row < end; ++row) {
    if (!held(row)) {
      continue;
    }
    if (column.type == ParquetType::string) {
      append(bytes, static_cast<std::uint32_t>(column.strings[row].size()));
      bytes.append(column.strings[row]);
    } else if (is_real(column.type)) {
      bytes.append(plain(column.type, 0, column.reals[row]));
    } else {
      bytes.append(plain(column.type, column.integers[row], 0.0));
    }
  }
  return bytes;
}

// Which rows hold a value, as run-length runs of one-bit levels behind their
// length.
[[nodiscard]] std::string definition_levels(const ParquetColumn& column, std::size_t begin,
                                            std::size_t end) {
  std::string runs;
  std::size_t row = begin;
  while (row < end) {
    const bool present = column.valid[row] != 0;
    std::size_t length = 1;
    while (row + length < end && (column.valid[row + length] != 0) == present) {
      ++length;
    }
    std::uint64_t header = static_cast<std::uint64_t>(length) << 1U;
    while (header >= 0x80U) {
      runs.push_back(static_cast<char>((header & 0x7FU) | 0x80U));
      header >>= 7U;
    }
    runs.push_back(static_cast<char>(header));
    runs.push_back(present ? '\1' : '\0');
    row += length;
  }
  std::string bytes;
  append(bytes, static_cast<std::uint32_t>(runs.size()));
  bytes.append(runs);
  return bytes;
}

struct Statistics {
  std::int64_t null_count{0};
  // The plain encodings of the least and the greatest value, when stated.
  std::optional<std::pair<std::string, std::string>> bounds;
};

[[nodiscard]] Statistics statistics_of(const ParquetColumn& column, std::size_t begin,
                                       std::size_t end) {
  Statistics statistics;
  bool any = false;
  bool unordered = false;
  std::uint64_t least_integer = 0;
  std::uint64_t greatest_integer = 0;
  double least_real = 0.0;
  double greatest_real = 0.0;
  const std::string* least_text = nullptr;
  const std::string* greatest_text = nullptr;
  // A signed column orders by its value and every other by its bits.
  const auto below = [&column](std::uint64_t left, std::uint64_t right) {
    return column.type == ParquetType::int32
               ? static_cast<std::int64_t>(left) < static_cast<std::int64_t>(right)
               : left < right;
  };
  for (std::size_t row = begin; row < end; ++row) {
    if (column.nullable && column.valid[row] == 0) {
      ++statistics.null_count;
      continue;
    }
    if (column.type == ParquetType::string) {
      const auto& value = column.strings[row];
      least_text = !any || value < *least_text ? &value : least_text;
      greatest_text = !any || *greatest_text < value ? &value : greatest_text;
    } else if (is_real(column.type)) {
      const double value = column.reals[row];
      unordered = unordered || std::isnan(value);
      least_real = !any || value < least_real ? value : least_real;
      greatest_real = !any || value > greatest_real ? value : greatest_real;
    } else {
      const auto value = column.integers[row];
      least_integer = !any || below(value, least_integer) ? value : least_integer;
      greatest_integer = !any || below(greatest_integer, value) ? value : greatest_integer;
    }
    any = true;
  }
  if (!any || unordered) {
    return statistics;
  }
  if (column.type == ParquetType::string) {
    statistics.bounds = {*least_text, *greatest_text};
  } else if (is_real(column.type)) {
    // A zero bound is negative as a minimum and positive as a maximum, so
    // that it bounds zeros of both signs.
    least_real = least_real == 0.0 ? -0.0 : least_real;
    greatest_real = greatest_real == 0.0 ? 0.0 : greatest_real;
    statistics.bounds = {plain(column.type, 0, least_real), plain(column.type, 0, greatest_real)};
  } else {
    statistics.bounds = {plain(column.type, least_integer, 0.0),
                         plain(column.type, greatest_integer, 0.0)};
  }
  return statistics;
}

struct Chunk {
  std::int64_t offset{0};
  std::int64_t compressed_size{0};
  std::int64_t uncompressed_size{0};
  std::int64_t values{0};
  Statistics statistics;
};

[[nodiscard]] std::int32_t size32(std::size_t size) {
  if (size > static_cast<std::size_t>(std::numeric_limits<std::int32_t>::max())) {
    throw std::length_error("a Parquet page exceeds two gibibytes");
  }
  return static_cast<std::int32_t>(size);
}

void write_schema(Thrift& footer, const std::vector<ParquetColumn>& columns) {
  footer.begin_list(2, columns.size() + 1, Thrift::type_struct);
  footer.begin_struct();
  footer.binary(4, "schema");
  footer.i32(5, size32(columns.size()));
  footer.end_struct();
  for (const auto& column : columns) {
    footer.begin_struct();
    footer.i32(1, static_cast<std::int32_t>(physical_of(column.type)));
    footer.i32(3, column.nullable ? repetition_optional : repetition_required);
    footer.binary(4, column.name);
    const auto unsigned_of = [&footer](std::int32_t converted, std::int8_t bits) {
      footer.i32(6, converted);
      footer.begin_field_struct(10);
      footer.begin_field_struct(logical_integer);
      footer.i8(1, bits);
      footer.boolean(2, false);
      footer.end_struct();
      footer.end_struct();
    };
    switch (column.type) {
      case ParquetType::uint8:
        unsigned_of(converted_uint8, 8);
        break;
      case ParquetType::uint32:
        unsigned_of(converted_uint32, 32);
        break;
      case ParquetType::uint64:
        unsigned_of(converted_uint64, 64);
        break;
      case ParquetType::string:
        footer.i32(6, converted_utf8);
        footer.begin_field_struct(10);
        footer.begin_field_struct(logical_string);
        footer.end_struct();
        footer.end_struct();
        break;
      default:
        break;
    }
    footer.end_struct();
  }
}

}  // namespace

std::string_view parquet_type_name(ParquetType type) noexcept {
  switch (type) {
    case ParquetType::boolean:
      return "bool";
    case ParquetType::int32:
      return "int32";
    case ParquetType::uint8:
      return "uint8";
    case ParquetType::uint32:
      return "uint32";
    case ParquetType::uint64:
      return "uint64";
    case ParquetType::float32:
      return "float";
    case ParquetType::float64:
      return "double";
    case ParquetType::string:
      return "string";
  }
  return "";
}

std::size_t ParquetColumn::rows() const noexcept {
  if (type == ParquetType::string) {
    return strings.size();
  }
  return is_real(type) ? reals.size() : integers.size();
}

std::string encode_parquet(const std::vector<ParquetColumn>& columns) {
  const std::size_t rows = columns.empty() ? 0 : columns.front().rows();
  for (const auto& column : columns) {
    if (column.rows() != rows || (column.nullable && column.valid.size() != rows)) {
      throw std::invalid_argument("the columns of a table hold different numbers of rows");
    }
  }

  std::string file = "PAR1";
  struct Group {
    std::size_t rows{0};
    std::vector<Chunk> chunks;
  };
  std::vector<Group> groups;
  for (std::size_t begin = 0; begin < rows; begin += parquet_row_group_rows) {
    const std::size_t end = std::min(rows, begin + parquet_row_group_rows);
    Group group{.rows = end - begin, .chunks = {}};
    for (const auto& column : columns) {
      std::string page = column.nullable ? definition_levels(column, begin, end) : std::string();
      page.append(plain_values(column, begin, end));
      const auto compressed = zstd_frame(page, compression_level);

      Thrift header;
      header.begin_struct();
      header.i32(1, page_data);
      header.i32(2, size32(page.size()));
      header.i32(3, size32(compressed.size()));
      header.begin_field_struct(5);
      header.i32(1, size32(end - begin));
      header.i32(2, encoding_plain);
      header.i32(3, encoding_rle);
      header.i32(4, encoding_rle);
      header.end_struct();
      header.end_struct();
      const auto encoded_header = header.take();

      group.chunks.push_back(
          {.offset = static_cast<std::int64_t>(file.size()),
           .compressed_size = static_cast<std::int64_t>(encoded_header.size() + compressed.size()),
           .uncompressed_size = static_cast<std::int64_t>(encoded_header.size() + page.size()),
           .values = static_cast<std::int64_t>(end - begin),
           .statistics = statistics_of(column, begin, end)});
      file.append(encoded_header);
      file.append(compressed);
    }
    groups.push_back(std::move(group));
  }

  Thrift footer;
  footer.begin_struct();
  footer.i32(1, 2);
  write_schema(footer, columns);
  footer.i64(3, static_cast<std::int64_t>(rows));
  footer.begin_list(4, groups.size(), Thrift::type_struct);
  for (const auto& group : groups) {
    std::int64_t uncompressed = 0;
    std::int64_t compressed = 0;
    footer.begin_struct();
    footer.begin_list(1, columns.size(), Thrift::type_struct);
    for (std::size_t index = 0; index < columns.size(); ++index) {
      const auto& column = columns[index];
      const auto& chunk = group.chunks[index];
      uncompressed += chunk.uncompressed_size;
      compressed += chunk.compressed_size;
      footer.begin_struct();
      footer.i64(2, chunk.offset);
      footer.begin_field_struct(3);
      footer.i32(1, static_cast<std::int32_t>(physical_of(column.type)));
      footer.begin_list(2, 2, Thrift::type_i32);
      footer.list_i32(encoding_plain);
      footer.list_i32(encoding_rle);
      footer.begin_list(3, 1, Thrift::type_binary);
      footer.list_binary(column.name);
      footer.i32(4, codec_zstd);
      footer.i64(5, chunk.values);
      footer.i64(6, chunk.uncompressed_size);
      footer.i64(7, chunk.compressed_size);
      footer.i64(9, chunk.offset);
      footer.begin_field_struct(12);
      footer.i64(3, chunk.statistics.null_count);
      if (chunk.statistics.bounds.has_value()) {
        footer.binary(5, chunk.statistics.bounds->second);
        footer.binary(6, chunk.statistics.bounds->first);
      }
      footer.end_struct();
      footer.end_struct();
      footer.end_struct();
    }
    footer.i64(2, uncompressed);
    footer.i64(3, static_cast<std::int64_t>(group.rows));
    footer.i64(5, group.chunks.empty() ? 0 : group.chunks.front().offset);
    footer.i64(6, compressed);
    footer.end_struct();
  }
  footer.binary(6, "MicroSimulator");
  // Every column orders its statistics as its type does.
  footer.begin_list(7, columns.size(), Thrift::type_struct);
  for (std::size_t index = 0; index < columns.size(); ++index) {
    footer.begin_struct();
    footer.begin_field_struct(1);
    footer.end_struct();
    footer.end_struct();
  }
  footer.end_struct();

  const auto encoded_footer = footer.take();
  file.append(encoded_footer);
  append(file, static_cast<std::uint32_t>(encoded_footer.size()));
  file.append("PAR1");
  return file;
}

}  // namespace microsimulator::detail
