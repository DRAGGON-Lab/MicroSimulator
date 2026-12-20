#include "microsimulator/sha256.hpp"

#include <picosha2/picosha2.h>

namespace microsimulator {

std::string sha256_hex(std::string_view bytes) {
  return picosha2::hash256_hex_string(bytes.begin(), bytes.end());
}

}  // namespace microsimulator
