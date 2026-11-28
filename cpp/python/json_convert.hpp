#pragma once

#include <nanobind/nanobind.h>

#include "microsimulator/json.hpp"

namespace microsimulator::python {

// Converts Python data made of None, bool, int, float, str, list, tuple, and
// dict with string keys. Throws JsonError for anything else.
[[nodiscard]] JsonValue to_json(nanobind::handle value);

[[nodiscard]] nanobind::object from_json(const JsonValue& value);

}  // namespace microsimulator::python
