#include <cassert>
#include <cmath>
#include <limits>
#include <string>
#include <vector>

#include "microsimulator/expression.hpp"
#include "microsimulator/simulation.hpp"

namespace {

namespace ms = microsimulator;

template <typename Function>
std::string model_error(Function&& function) {
  try {
    function();
  } catch (const ms::ModelError& error) {
    return error.what();
  }
  return {};
}

// The value of an expression for one cell of a small simulation.
float evaluate(const ms::Expr& expression) {
  ms::Simulation simulation({.species_count = 2, .property_count = 1});
  ms::SignalGridSpec grid;
  grid.signal_count = 1;
  grid.shape = {.x = 3, .y = 3, .z = 3};
  grid.diffusion = {1.0F};
  grid.advection = {{}};
  simulation.configure_signal_grid(grid, std::vector<float>(27, 6.0F));
  simulation.add_cell({.position = {1.0F, 1.5F, 0.5F},
                       .length = 4.0F,
                       .radius = 0.5F,
                       .growth_rate = 0.25F,
                       .cell_type = 2,
                       .species = {3.0F, 8.0F},
                       .properties = {3.5F}});
  const ms::SymbolTable symbols{
      .species = {"gfp", "rfp"}, .signals = {"nutrient"}, .properties = {"target"}};
  ms::ExprCompiler compiler(symbols);
  const auto output = compiler.add(expression);
  const ms::CellRulePlan plan(2, 1, 1, compiler.take_instructions(), {output});
  return simulation.evaluate_cell_rules(plan)[0];
}

bool close(float actual, float expected) {
  return std::abs(actual - expected) <= 1.0e-5F * (1.0F + std::abs(expected));
}

void test_operators_and_functions() {
  const ms::Signal nutrient{"nutrient"};
  const ms::Species gfp{"gfp"};
  const ms::Species rfp{"rfp"};
  const ms::Property target{"target"};

  assert(close(evaluate(nutrient / (2.0F + nutrient)), 0.75F));
  assert(close(evaluate(1 + gfp * 2 - rfp / 4.0), 5.0F));
  assert(close(evaluate(-gfp), -3.0F));
  assert(close(evaluate(pow(gfp, 2)), 9.0F));
  assert(close(evaluate(min(gfp, rfp) + max(gfp, 10.0F)), 13.0F));
  assert(close(evaluate(exp(log(rfp))), 8.0F));
  assert(close(evaluate(abs(gfp - rfp)), 5.0F));
  assert(evaluate(ms::cell::length > target) == 1.0F);
  assert(evaluate(ms::cell::length < target) == 0.0F);
  assert(evaluate(ms::cell::length >= 4.0F) == 1.0F);
  assert(evaluate(ms::cell::length <= 3.0F) == 0.0F);
  assert(evaluate(ms::cell::type == 2) == 1.0F);
  assert(close(evaluate(select(gfp > rfp, 1.0F, target)), 3.5F));
  assert(evaluate(gfp > 1 && rfp > 1) == 1.0F);
  assert(evaluate(gfp > 5 && rfp > 1) == 0.0F);
  assert(evaluate(gfp > 5 || rfp > 1) == 1.0F);
  assert(evaluate(!(gfp > 5)) == 1.0F);
  assert(close(evaluate(ms::cell::x + ms::cell::y + ms::cell::z), 3.0F));
  assert(close(evaluate(ms::cell::radius * ms::cell::growth_rate), 0.125F));
  assert(close(evaluate(ms::cell::volume / ms::cell::surface_area), 0.25F));

  // Arithmetic on plain numbers is still arithmetic on numbers.
  static_assert(std::same_as<decltype(std::pow(4.0F, 3)), double> ||
                std::same_as<decltype(std::pow(4.0F, 3)), float>);
}

void test_text_and_json_round_trip() {
  const ms::Signal nutrient{"nutrient"};
  const ms::Property target{"target"};
  const ms::Expr growth = max(nutrient, 0.0F) / (5.0F + max(nutrient, 0.0F));
  assert(ms::to_string(growth) == "(max(nutrient, 0) / (5 + max(nutrient, 0)))");
  assert(ms::to_string(ms::cell::length > target) == "(cell.length > target)");
  assert(ms::to_string(select(-ms::Expr(nutrient), 1.0F, 2.5F)) == "select(-nutrient, 1, 2.5)");

  const ms::Expr expression =
      select(ms::cell::y > 2.0F || ms::cell::length > target, exp(-growth), pow(nutrient, 3));
  const auto encoded = ms::expression_to_json(expression);
  const auto decoded = ms::expression_from_json(ms::parse_json(ms::canonical_json(encoded)));
  assert(ms::expression_to_json(decoded) == encoded);
  assert(ms::to_string(decoded) == ms::to_string(expression));
  assert(evaluate(decoded) == evaluate(expression));

  for (const char* invalid :
       {"\"nutrient\"", "{}", "{\"signal\": 3}", "{\"signal\": \"a\", \"extra\": 1}",
        "{\"cell\": \"mass\"}", "{\"cell\": \"length\"}", "{\"op\": \"Add\", \"args\": [1]}",
        "{\"op\": \"add\", \"args\": [1, 2]}", "{\"op\": \"Signal\", \"args\": []}",
        "{\"op\": \"Frobnicate\", \"args\": [1, 2]}", "1e60"}) {
    bool rejected = false;
    try {
      static_cast<void>(ms::expression_from_json(ms::parse_json(invalid)));
    } catch (const ms::JsonError&) {
      rejected = true;
    }
    assert(rejected);
  }
}

void test_compiler_shares_and_reports() {
  const ms::Signal nutrient{"nutrient"};
  const ms::SymbolTable symbols{.species = {}, .signals = {"nutrient"}, .properties = {}};
  ms::ExprCompiler compiler(symbols);
  const ms::Expr fed = max(nutrient, 0.0F);
  const auto first = compiler.add(fed / (5.0F + fed));
  // signal, 0, max, 5, add, divide.
  assert(compiler.instructions().size() == 6);
  // An equal expression built separately lowers to the same instructions.
  const auto second = compiler.add(max(nutrient, 0.0F) / (5.0F + max(nutrient, 0.0F)));
  assert(first == second);
  assert(compiler.instructions().size() == 6);

  assert(ms::reads(fed, ms::RateOp::signal));
  assert(!ms::reads(fed, ms::RateOp::species));
  assert(ms::reads(ms::cell::volume_change_rate / 2.0F, ms::RateOp::cell_volume_change_rate));

  assert(model_error([&] { compiler.add(ms::Species{"gfp"} + 1.0F); }) ==
         "it reads species 'gfp', which the model does not declare");
  assert(model_error([&] { compiler.add(ms::Signal{"AHL"}); }) ==
         "it reads signal 'AHL', which the model does not declare");
  assert(!model_error([] { static_cast<void>(ms::Expr(std::numeric_limits<double>::infinity())); })
              .empty());
  assert(!model_error([] { static_cast<void>(ms::Expr(1.0e60)); }).empty());
}

}  // namespace

int main() {
  test_operators_and_functions();
  test_text_and_json_round_trip();
  test_compiler_shares_and_reports();
  return 0;
}
