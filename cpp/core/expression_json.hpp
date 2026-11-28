#pragma once

#include "core/json_reader.hpp"
#include "microsimulator/expression.hpp"

namespace microsimulator::detail {

// Decodes an expression that sits at the given path of a larger document, so
// a failure names where in that document the expression went wrong.
[[nodiscard]] Expr decode_expression(const JsonValue& value, const JsonPath& path);

}  // namespace microsimulator::detail
