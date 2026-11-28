#pragma once

#include <optional>
#include <string>
#include <string_view>

// Model and run documents spell an enumerated value in PascalCase, such as
// "LessEqual", where the engine's own name for it is "less_equal". These
// functions convert between the two spellings.
namespace microsimulator::detail {

[[nodiscard]] inline std::string pascal_case(std::string_view snake) {
  std::string text;
  text.reserve(snake.size());
  bool capitalize = true;
  for (const char letter : snake) {
    if (letter == '_') {
      capitalize = true;
    } else if (capitalize && letter >= 'a' && letter <= 'z') {
      text += static_cast<char>(letter - 'a' + 'A');
      capitalize = false;
    } else {
      text += letter;
      capitalize = false;
    }
  }
  return text;
}

[[nodiscard]] inline std::string snake_case(std::string_view pascal) {
  std::string text;
  text.reserve(pascal.size() + 4);
  for (const char letter : pascal) {
    if (letter >= 'A' && letter <= 'Z') {
      if (!text.empty()) {
        text += '_';
      }
      text += static_cast<char>(letter - 'A' + 'a');
    } else {
      text += letter;
    }
  }
  return text;
}

// Parses a document value with one of the engine's name parsers. A value that
// is not the PascalCase spelling of a name the parser knows gives no result.
template <typename Parse>
[[nodiscard]] auto parse_pascal(std::string_view value, Parse&& parse)
    -> decltype(parse(std::string_view{})) {
  const auto snake = snake_case(value);
  if (pascal_case(snake) != value) {
    return std::nullopt;
  }
  return parse(snake);
}

}  // namespace microsimulator::detail
