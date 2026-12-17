#pragma once

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

namespace microsimulator::detail {

// The value types a table column holds, by the name a dataset manifest gives
// each.
enum class ParquetType : std::uint8_t {
  boolean,
  int32,
  uint8,
  uint32,
  uint64,
  float32,
  float64,
  string,
};

// The name of a type in a dataset manifest: bool, int32, uint8, uint32,
// uint64, float, double, or string.
[[nodiscard]] std::string_view parquet_type_name(ParquetType type) noexcept;

// One column of a table. Exactly one of `integers`, `reals`, and `strings`
// holds a value for every row, by the column's type: integers for the
// Boolean and integer types, as their two's complement bits, and reals for
// the floating-point types. A nullable column also says, in `valid`, which
// rows hold a value.
struct ParquetColumn {
  std::string name;
  ParquetType type{ParquetType::uint32};
  bool nullable{false};
  std::vector<std::uint64_t> integers{};
  std::vector<double> reals{};
  std::vector<std::string> strings{};
  std::vector<std::uint8_t> valid{};

  void push(std::uint64_t value) {
    integers.push_back(value);
  }
  void push(std::int32_t value) {
    integers.push_back(static_cast<std::uint64_t>(static_cast<std::int64_t>(value)));
  }
  void push(std::uint32_t value) {
    integers.push_back(value);
  }
  void push(std::uint8_t value) {
    integers.push_back(value);
  }
  void push(bool value) {
    integers.push_back(value ? 1U : 0U);
  }
  void push(float value) {
    reals.push_back(static_cast<double>(value));
  }
  void push(double value) {
    reals.push_back(value);
  }
  void push(std::string_view value) {
    strings.emplace_back(value);
  }

  [[nodiscard]] std::size_t rows() const noexcept;
};

// The rows of each row group but the last.
inline constexpr std::size_t parquet_row_group_rows = 131'072;

// A Parquet file of the columns, which hold the same number of rows.
//
// The file has a flat schema. Each column chunk is one data page of plain
// values, compressed as a Zstandard frame at level 7, with the minimum,
// maximum, and null count of its values. A floating-point chunk that holds a
// value that is not a number states no minimum or maximum.
[[nodiscard]] std::string encode_parquet(const std::vector<ParquetColumn>& columns);

}  // namespace microsimulator::detail
