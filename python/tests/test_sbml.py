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


_CONVERSION = """<?xml version="1.0" encoding="UTF-8"?>
<sbml xmlns="http://www.sbml.org/sbml/level3/version2/core" level="3" version="2">
  <model id="conversion" name="A to B">
    <listOfCompartments>
      <compartment id="cell" size="1" constant="true"/>
    </listOfCompartments>
    <listOfSpecies>
      <species id="A" name="substrate" compartment="cell" initialConcentration="3"
               hasOnlySubstanceUnits="false" boundaryCondition="false" constant="false"/>
      <species id="B" name="product" compartment="cell" initialConcentration="0"
               hasOnlySubstanceUnits="false" boundaryCondition="false" constant="false"/>
    </listOfSpecies>
    <listOfParameters>
      <parameter id="k" value="0.5" constant="true"/>
    </listOfParameters>
    <listOfReactions>
      <reaction id="conversion_reaction" reversible="false">
        <listOfReactants>
          <speciesReference species="A" stoichiometry="1" constant="true"/>
        </listOfReactants>
        <listOfProducts>
          <speciesReference species="B" stoichiometry="2" constant="true"/>
        </listOfProducts>
        <kineticLaw>
          <math xmlns="http://www.w3.org/1998/Math/MathML">
            <apply><times/><ci>k</ci><ci>A</ci></apply>
          </math>
        </kineticLaw>
      </reaction>
    </listOfReactions>
  </model>
</sbml>
"""


def test_sbml_compiles_to_species_rates_on_available_backends() -> None:
    compiled = parse_sbml(_CONVERSION)
    assert (compiled.model_id, compiled.model_name) == ("conversion", "A to B")
    assert compiled.species_ids == ("A", "B")
    assert compiled.species_names == ("substrate", "product")
    assert compiled.channel_metadata.species == ("substrate", "product")
    assert compiled.initial_levels == (3.0, 0.0)

    for backend in BackendKind:
        if not backend_available(backend):
            continue
        model = (
            ms.Model.builder("conversion")
            .on(ms.Backend(backend))
            .inoculate(compiled.apply(ms.Strain("cell")).grows(0.0), [ms.Founder()])
            .without_mechanics()
            .build()
        )
        model.step(0.1)
        substrate, product = (float(model.levels(symbol)[0]) for symbol in compiled.species)
        assert math.isclose(substrate, 2.85, rel_tol=1.0e-6)
        assert math.isclose(product, 0.3, rel_tol=1.0e-6)


def test_what_sbml_cannot_state_is_refused() -> None:
    with pytest.raises(SBMLImportError, match="size 1"):
        parse_sbml(_CONVERSION.replace('size="1"', 'size="2"'))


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
