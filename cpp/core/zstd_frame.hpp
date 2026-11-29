#pragma once

#include <string>
#include <string_view>

namespace microsimulator::detail {

// The bytes as one Zstandard frame that states their size, compressed on one
// thread so that equal input gives equal output. With `checksum`, the frame
// ends with a checksum of the bytes.
[[nodiscard]] std::string zstd_frame(std::string_view bytes, int level, bool checksum = false);

}  // namespace microsimulator::detail
