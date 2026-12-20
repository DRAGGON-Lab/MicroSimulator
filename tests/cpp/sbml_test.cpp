// An SBML model of the supported subset compiles to the rates of change of
// its species, and anything outside the subset is refused by name.

#include <cassert>
#include <cmath>
#include <cstdio>
#include <filesystem>
#include <string>
#include <string_view>
#include <vector>

#include "microsimulator/sbml.hpp"

namespace {

namespace ms = microsimulator;

// One reaction, A -> 2 B, at rate k A.
const std::string conversion = R"(<?xml version="1.0" encoding="UTF-8"?>
<sbml xmlns="http://www.sbml.org/sbml/level3/version2/core" level="3" version="2">
  <model id="conversion" name="A to B">
    <listOfCompartments>
      <compartment id="cell" size="1" constant="true"/>
    </listOfCompartments>
    <listOfSpecies>
      <species id="A" name="substrate" compartment="cell" initialConcentration="3"
               hasOnlySubstanceUnits="false" boundaryCondition="false" constant="false"/>
      <species id="B" name="product" compartment="cell" initialAmount="0.25"
               hasOnlySubstanceUnits="false" boundaryCondition="false" constant="false"/>
    </listOfSpecies>
    <listOfParameters>
      <parameter id="k" value="0.5" constant="true"/>
    </listOfParameters>
    <listOfReactions>
      <reaction id="convert" reversible="false">
        <listOfReactants>
          <speciesReference species="A" stoichiometry="1" constant="true"/>
        </listOfReactants>
        <listOfProducts>
          <speciesReference species="B" stoichiometry="2" constant="true"/>
        </listOfProducts>
        <kineticLaw>
          <math xmlns="http://www.w3.org/1998/Math/MathML"><apply><times/><ci> k </ci><ci>A</ci></apply></math>
        </kineticLaw>
      </reaction>
    </listOfReactions>
  </model>
</sbml>
)";

[[nodiscard]] std::string with(std::string text, std::string_view from, std::string_view to) {
  const auto at = text.find(from);
  assert(at != std::string::npos);
  return text.replace(at, from.size(), to);
}

[[nodiscard]] std::string with_law(std::string_view math) {
  return with(conversion, "<apply><times/><ci> k </ci><ci>A</ci></apply>", math);
}

void assert_refused(const std::string& source, std::string_view fragment) {
  std::string said = "nothing: the document compiled";
  try {
    (void)ms::parse_sbml(source);
  } catch (const ms::SBMLImportError& error) {
    said = error.what();
  }
  if (said.find(fragment) == std::string::npos) {
    std::fprintf(stderr, "expected a refusal holding \"%s\", and the importer said \"%s\"\n",
                 std::string(fragment).c_str(), said.c_str());
    assert(false);
  }
}

// The operations of an expression, each after its operands.
void operations(const ms::Expr& expression, std::vector<ms::RateOp>& held) {
  for (const auto& operand : expression.operands()) {
    operations(operand, held);
  }
  held.push_back(expression.operation());
}

[[nodiscard]] std::vector<ms::RateOp> operations(const ms::Expr& expression) {
  std::vector<ms::RateOp> held;
  operations(expression, held);
  return held;
}

// The value a kinetic law of literals alone compiles to: the reactant loses
// it from zero.
[[nodiscard]] float value_of(std::string_view math) {
  const auto model = ms::parse_sbml(with_law(math));
  return model.species_rates[0].operands()[1].value();
}

void test_a_model_compiles_to_its_species_rates() {
  using enum ms::RateOp;
  const auto model = ms::parse_sbml(conversion);
  assert(model.model_id == "conversion" && model.model_name == "A to B");
  assert((model.species_ids == std::vector<std::string>{"A", "B"}));
  assert((model.species_names == std::vector<std::string>{"substrate", "product"}));
  assert((model.initial_levels == std::vector<double>{3.0, 0.25}));
  // From zero, A loses k A once, and B gains it twice.
  const auto& loss = model.species_rates[0];
  const auto& gain = model.species_rates[1];
  assert((operations(loss) == std::vector<ms::RateOp>{constant, constant, species, multiply,
                                                      subtract}));
  assert((operations(gain) == std::vector<ms::RateOp>{constant, constant, constant, species,
                                                      multiply, multiply, add}));
  assert(loss.operands()[1].operands()[0].value() == 0.5F);
  assert(loss.operands()[1].operands()[1].symbol() == "substrate");
  assert(gain.operands()[1].operands()[0].value() == 2.0F);

  const auto symbols = model.species();
  assert(symbols[0].name == "substrate" && symbols[1].name == "product");
  const auto rates = model.rates();
  assert(rates.size() == 2 && rates[1].first.name == "product");
  assert(rates[1].second.operation() == add);
  assert(model.channel_metadata().species->at(0) == "substrate");
  ms::Strain strain("cell");
  assert(&model.apply(strain) == &strain);

  // A blank name falls back to the identifier, and a shared label gives way
  // to identifiers for the symbols.
  const auto blank = ms::parse_sbml(with(conversion, "name=\"substrate\"", "name=\" \""));
  assert(blank.channel_metadata().species->at(0) == "A");
  const auto shared = ms::parse_sbml(with(conversion, "name=\"substrate\"", "name=\"product\""));
  assert(shared.species()[0].name == "A" && shared.species()[1].name == "B");

  // A boundary species keeps its level.
  const auto bounded = ms::parse_sbml(
      with(conversion, "initialAmount=\"0.25\"\n               hasOnlySubstanceUnits=\"false\" "
                       "boundaryCondition=\"false\"",
           "initialAmount=\"0.25\"\n               hasOnlySubstanceUnits=\"false\" "
           "boundaryCondition=\"true\""));
  assert(bounded.species_rates[1].operation() == ms::RateOp::constant);
  assert(bounded.species_rates[1].value() == 0.0F);
}

void test_kinetic_laws_take_arithmetic_over_names_and_literals() {
  using enum ms::RateOp;
  const auto law = ms::parse_sbml(with_law(
      "<apply><plus/>"
      "<apply><minus/><ci>A</ci></apply>"
      "<apply><divide/><apply><power/><ci>A</ci><cn type=\"integer\">2</cn></apply>"
      "<ci>cell</ci></apply>"
      "<apply><exp/><apply><ln/><ci>A</ci></apply></apply>"
      "</apply>"));
  assert((operations(law.species_rates[0]) ==
          std::vector<ms::RateOp>{constant, species, negate, species, constant, power, constant,
                                  divide, add, species, logarithm, exponential, add, subtract}));
  assert(value_of("<cn> 1.5e1 </cn>") == 15.0F);
  assert(value_of("<cn type=\"e-notation\">2<sep/>3</cn>") == 2000.0F);
  assert(value_of("<cn type=\"rational\">1<sep/>4</cn>") == 0.25F);
  assert(std::abs(value_of("<exponentiale/>") - 2.7182817F) < 1.0e-6F);
  assert(std::abs(value_of("<pi/>") - 3.1415927F) < 1.0e-6F);
  // A local parameter stands ahead of a global one of its name.
  const auto local = ms::parse_sbml(with(
      conversion, "<kineticLaw>",
      "<kineticLaw><listOfLocalParameters><localParameter id=\"k\" value=\"2\"/>"
      "</listOfLocalParameters>"));
  assert(local.species_rates[0].operands()[1].operands()[0].value() == 2.0F);
  // Annotated and prefixed MathML reads as the expression it holds.
  assert(value_of("<semantics><cn>7</cn><annotation>seven</annotation></semantics>") == 7.0F);
  assert(value_of("<m:cn xmlns:m=\"http://www.w3.org/1998/Math/MathML\">7</m:cn>") == 7.0F);
}

void test_what_is_outside_the_subset_is_refused() {
  assert_refused("", "nonempty");
  assert_refused("<sbml>", "SBML document is invalid: line 1");
  assert_refused("<model/>", "root element is not sbml");
  assert_refused(with(conversion, "level=\"3\" version=\"2\"", "level=\"2\" version=\"5\""),
                 "Level 3 Version 2");
  assert_refused(with(conversion, "version=\"2\">", "version=\"2\" xmlns:fbc=\"x\" "
                                                   "fbc:required=\"true\">"),
                 "SBML package 'fbc' is required");
  assert_refused(with(conversion, "<model id=\"conversion\" name=\"A to B\">", "<notmodel>"),
                 "invalid");
  assert_refused(with(conversion, "size=\"1\"", "size=\"2\""), "must have size 1");
  assert_refused(with(conversion, "size=\"1\" ", ""), "must declare size 1");
  assert_refused(with(conversion, "<compartment id=\"cell\" size=\"1\" constant=\"true\"/>",
                      "<compartment id=\"cell\" size=\"1\" constant=\"true\"/>"
                      "<compartment id=\"other\" size=\"1\" constant=\"true\"/>"),
                 "exactly one compartment");
  assert_refused(with(conversion, "value=\"0.5\" constant=\"true\"",
                      "value=\"0.5\" constant=\"false\""),
                 "global parameter 'k' must be constant");
  assert_refused(with(conversion, "value=\"0.5\" constant=\"true\"", "value=\"0.5\""),
                 "must state constant as true or false");
  assert_refused(with(conversion, "value=\"0.5\"", "value=\"1e40\""), "finite float32");
  assert_refused(with(conversion, "initialConcentration=\"3\"", "initialConcentration=\"-3\""),
                 "must be non-negative");
  assert_refused(with(conversion, "initialConcentration=\"3\"", ""), "exactly one initial");
  assert_refused(with(conversion, "compartment=\"cell\" initialConcentration",
                      "compartment=\"elsewhere\" initialConcentration"),
                 "is not in compartment 'cell'");
  assert_refused(with(conversion, "species=\"A\" stoichiometry=\"1\"",
                      "species=\"C\" stoichiometry=\"1\""),
                 "references unknown species 'C'");
  assert_refused(with(conversion, "stoichiometry=\"2\" constant=\"true\"",
                      "stoichiometry=\"2\" constant=\"false\""),
                 "uses dynamic stoichiometry");
  assert_refused(with(conversion, "stoichiometry=\"2\" ", ""), "finite float32");
  assert_refused(with(conversion, "</listOfReactions>",
                      "</listOfReactions><listOfRules><assignmentRule variable=\"k\"/>"
                      "</listOfRules><listOfEvents><event/></listOfEvents>"),
                 "unsupported SBML constructs: rules, events");
  assert_refused(with_law(""), "kinetic law must contain MathML");
  assert_refused(with_law("<apply><sin/><ci>A</ci></apply>"), "unsupported MathML node type sin");
  assert_refused(with_law("<piecewise/>"), "unsupported MathML node type piecewise");
  assert_refused(with_law("<ci>absent</ci>"), "unresolved identifier 'absent'");
  assert_refused(with_law("<apply><divide/><ci>A</ci></apply>"), "division requires two");
  assert_refused(with_law("<cn type=\"rational\">1<sep/>0</cn>"), "zero denominator");
  assert_refused(with_law("<cn>INF</cn>"), "finite float32");
  assert_refused(with_law("<cn>one</cn>"), "finite float32");
  assert_refused(
      with_law("<csymbol definitionURL=\"http://www.sbml.org/sbml/symbols/time\">t</csymbol>"),
      "time-dependent kinetic laws");
  // Nesting beyond the bound is refused before the document is parsed.
  std::string deep;
  for (int level = 0; level < 300; ++level) {
    deep += "<apply><minus/>";
  }
  deep += "<ci>A</ci>";
  for (int level = 0; level < 300; ++level) {
    deep += "</apply>";
  }
  assert_refused(with_law(deep), "elements nest too deeply");
}

void test_the_repressilator_file_compiles(const std::filesystem::path& file) {
  const auto model = ms::load_sbml(file);
  assert(model.model_id == "repressilator");
  assert((model.species_ids == std::vector<std::string>{"LacI", "TetR", "cI"}));
  assert((model.initial_levels == std::vector<double>{4.0, 1.0, 0.2}));
  assert(model.rates().size() == 3);
  bool refused = false;
  try {
    (void)ms::load_sbml(file.parent_path() / "absent.xml");
  } catch (const ms::SBMLImportError& error) {
    refused = std::string_view(error.what()).starts_with("could not read SBML file");
  }
  assert(refused);
}

}  // namespace

int main(int argument_count, char** arguments) {
  assert(argument_count == 2);
  test_a_model_compiles_to_its_species_rates();
  test_kinetic_laws_take_arithmetic_over_names_and_literals();
  test_what_is_outside_the_subset_is_refused();
  test_the_repressilator_file_compiles(arguments[1]);
  return 0;
}
