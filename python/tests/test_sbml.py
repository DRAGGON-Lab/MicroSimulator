from __future__ import annotations

import math
from pathlib import Path

import microsimulator as ms
import numpy as np
import pytest
from microsimulator import (
    BackendKind,
    ModelContext,
    SBMLImportError,
    backend_available,
    build_model,
    load_sbml,
    parse_sbml,
)

_EXAMPLE = Path(__file__).resolve().parents[2] / "examples" / "sbml_repressilator.py"


def _model_xml(
    *,
    compartment_size: str = "1",
    kinetic_math: str = "<apply><times/><ci>k</ci><ci>A</ci></apply>",
    local_parameters: str = "",
    extra_model: str = "",
    product_boundary: str = "false",
    parameter_constant: str = "true",
    reactant_id: str = "",
) -> str:
    reactant_id_attribute = f' id="{reactant_id}"' if reactant_id else ""
    return f"""<?xml version="1.0" encoding="UTF-8"?>
<sbml xmlns="http://www.sbml.org/sbml/level3/version2/core" level="3" version="2">
  <model id="conversion" name="A to B">
    <listOfCompartments>
      <compartment id="cell" size="{compartment_size}" constant="true"/>
    </listOfCompartments>
    <listOfSpecies>
      <species id="A" name="substrate" compartment="cell" initialConcentration="3"
               hasOnlySubstanceUnits="false" boundaryCondition="false" constant="false"/>
      <species id="B" name="product" compartment="cell" initialConcentration="0"
               hasOnlySubstanceUnits="false" boundaryCondition="{product_boundary}"
               constant="false"/>
    </listOfSpecies>
    <listOfParameters>
      <parameter id="k" value="0.5" constant="{parameter_constant}"/>
    </listOfParameters>
    <listOfReactions>
      <reaction id="conversion_reaction" reversible="false">
        <listOfReactants>
          <speciesReference{reactant_id_attribute} species="A" stoichiometry="1" constant="true"/>
        </listOfReactants>
        <listOfProducts>
          <speciesReference species="B" stoichiometry="2" constant="true"/>
        </listOfProducts>
        <kineticLaw>
          {local_parameters}
          <math xmlns="http://www.w3.org/1998/Math/MathML">{kinetic_math}</math>
        </kineticLaw>
      </reaction>
    </listOfReactions>
    {extra_model}
  </model>
</sbml>
"""


def _levels_after_a_step(
    source: str, backend: BackendKind = BackendKind.CPU
) -> tuple[float, float]:
    """The levels of a cell that holds the SBML model's species, a step of 0.1 on."""
    rates = parse_sbml(source)
    model = (
        ms.Model.builder("conversion")
        .on(ms.Backend(backend))
        .inoculate(rates.apply(ms.Strain("cell")).grows(0.0), [ms.Founder()])
        .without_mechanics()
        .build()
    )
    model.step(0.1)
    substrate, product = rates.species
    return float(model.levels(substrate)[0]), float(model.levels(product)[0])


def test_sbml_compiles_to_species_rates_on_available_backends() -> None:
    model = parse_sbml(_model_xml())
    assert model.model_id == "conversion"
    assert model.model_name == "A to B"
    assert model.species_ids == ("A", "B")
    assert model.species_names == ("substrate", "product")
    assert model.initial_levels == (3.0, 0.0)
    assert model.species_count == 2

    for backend in BackendKind:
        if not backend_available(backend):
            continue
        substrate, product = _levels_after_a_step(_model_xml(), backend)
        assert math.isclose(substrate, 2.85, rel_tol=1.0e-6, abs_tol=1.0e-6)
        assert math.isclose(product, 0.3, rel_tol=1.0e-6, abs_tol=1.0e-6)


def test_local_parameter_shadows_global_parameter() -> None:
    local = '<listOfLocalParameters><localParameter id="k" value="2"/></listOfLocalParameters>'
    substrate, product = _levels_after_a_step(_model_xml(local_parameters=local))
    assert math.isclose(substrate, 2.4, rel_tol=1.0e-6, abs_tol=1.0e-6)
    assert math.isclose(product, 1.2, rel_tol=1.0e-6, abs_tol=1.0e-6)


def test_arithmetic_power_exponential_and_logarithm_compile() -> None:
    kinetic_math = """
<apply>
  <plus/>
  <apply><times/><ci>k</ci><apply><power/><ci>A</ci><cn>2</cn></apply></apply>
  <apply><exp/><apply><ln/><ci>A</ci></apply></apply>
</apply>
"""
    substrate, product = _levels_after_a_step(_model_xml(kinetic_math=kinetic_math))
    assert math.isclose(substrate, 2.25, rel_tol=1.0e-6, abs_tol=1.0e-6)
    assert math.isclose(product, 1.5, rel_tol=1.0e-6, abs_tol=1.0e-6)


def test_boundary_species_has_zero_derivative() -> None:
    _, product = _levels_after_a_step(_model_xml(product_boundary="true"))
    assert product == 0.0


def test_sbml_file_loader_matches_string_loader(tmp_path: Path) -> None:
    path = tmp_path / "conversion.xml"
    path.write_text(_model_xml(), encoding="utf-8")
    loaded = load_sbml(path)
    parsed = parse_sbml(_model_xml())
    assert loaded.species_ids == parsed.species_ids
    assert loaded.initial_levels == parsed.initial_levels
    assert [rate.to_json() for rate in loaded.rates().values()] == [
        rate.to_json() for rate in parsed.rates().values()
    ]


@pytest.mark.parametrize(
    ("source", "message"),
    [
        (_model_xml(compartment_size="2"), "size 1"),
        (
            _model_xml(
                parameter_constant="false",
                extra_model='<listOfRules><assignmentRule variable="k"><math '
                'xmlns="http://www.w3.org/1998/Math/MathML"><cn>1</cn></math>'
                "</assignmentRule></listOfRules>",
            ),
            "rules",
        ),
        (_model_xml(kinetic_math="<apply><sin/><ci>A</ci></apply>"), "unsupported MathML"),
        (
            _model_xml(kinetic_math="<ci>reactant_ref</ci>", reactant_id="reactant_ref"),
            "unresolved identifier",
        ),
    ],
)
def test_unsupported_sbml_semantics_fail_explicitly(source: str, message: str) -> None:
    with pytest.raises(SBMLImportError, match=message):
        parse_sbml(source)


def test_malformed_or_empty_sbml_fails_explicitly() -> None:
    with pytest.raises(SBMLImportError, match="nonempty"):
        parse_sbml("")
    with pytest.raises(SBMLImportError, match="invalid"):
        parse_sbml("<sbml>")

    level_two = (
        _model_xml()
        .replace('level="3" version="2"', 'level="2" version="5"')
        .replace("/level3/version2/core", "/level2/version5")
    )
    with pytest.raises(SBMLImportError, match="Level 3 Version 2"):
        parse_sbml(level_two)


def test_sbml_channel_metadata_uses_names_and_identifier_fallback() -> None:
    source = _model_xml().replace('name="substrate"', 'name=""')
    model = parse_sbml(source)
    assert model.channel_metadata.species == ("A", "product")
    assert model.channel_metadata.signals is None


def test_sbml_example_oscillates_and_resumes(tmp_path: Path) -> None:
    context = ModelContext(BackendKind.CPU, 0, seed=7)
    model, provenance = build_model(_EXAMPLE, context)
    assert model.species_names == ["LacI", "TetR", "cI"]
    species = [ms.Species(name) for name in model.species_names]
    declared = load_sbml(_EXAMPLE.with_suffix(".xml")).initial_levels
    assert all(
        math.isclose(float(model.levels(symbol)[0]), expected, rel_tol=1e-6)
        for symbol, expected in zip(species, declared, strict=True)
    )

    # Each protein of the cell in the first slot rises and falls by more than
    # a factor of ten, and the colony grows while it does.
    traces: list[tuple[float, ...]] = []
    for _ in range(1000):
        model.step(0.01)
        traces.append(tuple(float(model.levels(symbol)[0]) for symbol in species))
    assert model.cell_count >= 32
    for levels in zip(*traces, strict=True):
        assert max(levels) > 10.0 * min(levels) > 0.0
    # Daughters share their parent's levels unevenly, so the cells differ.
    assert np.unique(model.levels(species[0])).size > 1

    archive = tmp_path / "repressilator.json"
    model.run(steps=1, dt=0.01, output=archive, provenance=provenance)
    resumed = ms.Model.load(archive)
    assert resumed.species_names == model.species_names
    for _ in range(20):
        model.step(0.01)
        resumed.step(0.01)
    for symbol in species:
        assert np.array_equal(resumed.levels(symbol), model.levels(symbol))
