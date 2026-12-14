#include <algorithm>
#include <string_view>
#include <utility>

#include "core/json_reader.hpp"
#include "microsimulator/model.hpp"

namespace microsimulator {
namespace {

// Only document output needs the schemas. The typed readers, normalizer and
// checkpoint writer do not depend on this pass.
const JsonValue& model_schema() {
  static constexpr unsigned char bytes[] = {
#include "model_schema.inc"
  };
  static const auto schema = parse_json({reinterpret_cast<const char*>(bytes), sizeof(bytes)});
  return schema;
}

const JsonValue& run_schema() {
  static constexpr unsigned char bytes[] = {
#include "run_schema.inc"
  };
  static const auto schema = parse_json({reinterpret_cast<const char*>(bytes), sizeof(bytes)});
  return schema;
}

// Both schemas reference definitions in model.schema.json. Device variants
// have their own defaults, selected by the required type discriminator.
const JsonValue& shape(const JsonValue& schema, const JsonValue& value) {
  if (const auto* ref = schema.find("$ref")) {
    const auto& path = ref->as_string();
    const auto key = std::string_view(path).substr(path.rfind('/') + 1);
    const auto* definition = model_schema().find("$defs")->find(key);
    if (!definition) throw std::logic_error("unknown model schema reference: " + path);
    return shape(*definition, value);
  }
  const auto* choices = schema.find("oneOf");
  const auto* type = value.is_object() ? value.find("type") : nullptr;
  if (choices && type && !schema.find("properties")) {
    for (const auto& choice : choices->as_array()) {
      const auto* fields = choice.find("properties");
      const auto* tag = fields ? fields->find("type") : nullptr;
      const auto* name = tag ? tag->find("const") : nullptr;
      if (name && *name == *type) return choice;
    }
  }
  return schema;
}

// A decimal default and the binary32 value the solver writes for it can
// differ. Use exact equality for both spellings, never a tolerance.
bool matches(const JsonValue& value, const JsonValue& fallback) {
  if (value == fallback) return true;
  if ((value.is_number() || value.is_integer()) &&
      (fallback.is_number() || fallback.is_integer())) {
    const auto held = detail::expect_number(value, {});
    const auto stated = detail::expect_number(fallback, {});
    return held == stated || held == static_cast<float>(stated);
  }
  if (value.is_array() && fallback.is_array()) {
    return std::ranges::equal(value.as_array(), fallback.as_array(), matches);
  }
  if (!value.is_object() || !fallback.is_object()) return false;
  const auto& held = value.as_object();
  const auto& stated = fallback.as_object();
  return held.size() == stated.size() && std::ranges::all_of(held, [&](const auto& member) {
           const auto* other = fallback.find(member.key);
           return other && matches(member.value, *other);
         });
}

JsonValue compact(const JsonValue& value, const JsonValue& schema) {
  if (value.is_array()) {
    const auto* items = schema.find("items");
    if (!items) return value;
    JsonValue::Array result;
    result.reserve(value.as_array().size());
    for (const auto& item : value.as_array()) result.push_back(compact(item, shape(*items, item)));
    return JsonValue::array(std::move(result));
  }
  if (!value.is_object()) return value;
  const auto* properties = schema.find("properties");
  if (!properties) return value;
  JsonValue::Object result;
  for (const auto& member : value.as_object()) {
    const auto* field = properties->find(member.key);
    if (!field) {
      result.push_back(member);
      continue;
    }
    auto child = compact(member.value, shape(*field, member.value));
    const auto* fallback = field->find("default");
    if (fallback && matches(child, *fallback)) continue;
    result.push_back({member.key, std::move(child)});
  }
  return JsonValue::object(std::move(result));
}

}  // namespace

JsonValue compact_document(const JsonValue& document) {
  const auto* kind = document.is_object() ? document.find("kind") : nullptr;
  if (!kind || !kind->is_string()) return document;
  if (kind->as_string() == "Model") return compact(document, model_schema());
  if (kind->as_string() == "Run") return compact(document, run_schema());
  if (kind->as_string() != "List") return document;
  auto members = document.as_object();
  for (auto& [key, value] : members) {
    if (key != "items" || !value.is_array()) continue;
    JsonValue::Array items;
    for (const auto& item : value.as_array()) items.push_back(compact_document(item));
    value = JsonValue::array(std::move(items));
  }
  return JsonValue::object(std::move(members));
}

}  // namespace microsimulator
