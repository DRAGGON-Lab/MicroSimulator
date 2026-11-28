#include "core/json_reader.hpp"

#include <cassert>
#include <string>
#include <string_view>

#include "core/expression_json.hpp"
#include "core/wire_names.hpp"
#include "microsimulator/names.hpp"

namespace {

namespace ms = microsimulator;
using ms::detail::JsonPath;
using ms::detail::LocatedJsonError;
using ms::detail::ObjectReader;

template <typename Function>
void assert_located(Function&& function, std::string_view path, std::string_view reason) {
  bool rejected = false;
  try {
    function();
  } catch (const LocatedJsonError& error) {
    rejected = error.path() == path && error.reason() == reason &&
               std::string(error.what()) == std::string(path) + ": " + std::string(reason);
  }
  assert(rejected);
}

void test_object_reader() {
  const JsonPath root;
  const auto document = ms::parse_json(R"({"drag": 2.5, "limit": 7})");
  float drag = 1.0F;
  float stiffness = 4.0F;
  {
    const auto path = root["mechanics"];
    ObjectReader reader(document, path);
    reader.read("drag", drag, ms::detail::expect_float);
    reader.read("stiffness", stiffness, ms::detail::expect_float);
    assert(ms::detail::expect_count(reader.require("limit"), reader.at("limit"), 0, 10) == 7);
    reader.finish();
  }
  // A present member replaces the target and an absent one leaves it.
  assert(drag == 2.5F);
  assert(stiffness == 4.0F);

  assert_located(
      [&] {
        ObjectReader reader(document, root);
        static_cast<void>(reader.find("drag"));
        reader.finish();
      },
      "$", "unknown keys ['limit']");
  assert_located(
      [&] {
        ObjectReader reader(document, root);
        static_cast<void>(reader.require("radius"));
      },
      "$", "missing keys ['radius']");
  assert_located([&] { ObjectReader reader(ms::parse_json("[]"), root); }, "$",
                 "expected an object");
}

void test_counts() {
  const JsonPath root;
  const auto path = root["steps"];
  const auto count = [&](std::string_view text) {
    return ms::detail::expect_count(ms::parse_json(text), path, 1, 100);
  };
  assert(count("3") == 3);
  assert(count("3.0") == 3);
  assert(count("1e2") == 100);
  assert_located([&] { static_cast<void>(count("2.5")); }, "$.steps", "expected an integer");
  assert_located([&] { static_cast<void>(count("\"3\"")); }, "$.steps", "expected an integer");
  assert_located([&] { static_cast<void>(count("0")); }, "$.steps",
                 "integer is outside [1, 100]");
  assert_located([&] { static_cast<void>(count("101.0")); }, "$.steps",
                 "integer is outside [1, 100]");
  assert_located([&] { static_cast<void>(count("-1.0")); }, "$.steps",
                 "integer is outside [1, 100]");
}

void test_document_names() {
  using ms::detail::pascal_case;
  using ms::detail::snake_case;
  assert(pascal_case("less_equal") == "LessEqual");
  assert(pascal_case("x") == "X");
  assert(snake_case("BackwardEuler") == "backward_euler");
  assert(ms::detail::parse_pascal("VanLeer", ms::parse_signal_advection_kind) ==
         ms::SignalAdvectionKind::van_leer);
  // Only the PascalCase spelling of a name is accepted.
  assert(!ms::detail::parse_pascal("van_leer", ms::parse_signal_advection_kind).has_value());
  assert(!ms::detail::parse_pascal("vanLeer", ms::parse_signal_advection_kind).has_value());
  assert(!ms::detail::parse_pascal("Van_Leer", ms::parse_signal_advection_kind).has_value());

  // Every operation an expression can hold survives the document spelling.
#define MICROSIMULATOR_RATE_OP(name, code)                                        \
  assert(ms::detail::parse_pascal(pascal_case(ms::rate_op_name(ms::RateOp::name)), \
                                  ms::parse_rate_op) == ms::RateOp::name);
#include "microsimulator/rate_ops.def"
#undef MICROSIMULATOR_RATE_OP
}

void test_expression_paths() {
  const JsonPath root;
  const auto path = root["growth"];
  assert_located(
      [&] { static_cast<void>(ms::detail::decode_expression(ms::parse_json("true"), path)); },
      "$.growth", "expected a number or an expression object");
  assert_located(
      [&] {
        static_cast<void>(ms::detail::decode_expression(
            ms::parse_json(R"({"op": "Add", "args": [1, {"cell": "Mass"}]})"), path));
      },
      "$.growth.args[1].cell", "unknown cell terminal 'Mass'");
}

}  // namespace

int main() {
  test_object_reader();
  test_counts();
  test_document_names();
  test_expression_paths();
  return 0;
}
