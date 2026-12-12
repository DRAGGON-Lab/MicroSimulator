"""Check population timing separately from the cost of a dense contact solve."""

from pathlib import Path

import microsimulator as ms
import pytest

_TUTORIALS = Path(__file__).resolve().parents[2] / "examples" / "tutorials"


@pytest.mark.parametrize("filename", ["gene_expression.py", "simbol_circuits.py"])
def test_divisions_are_spread_across_a_generation(filename: str) -> None:
    example, _ = ms.build_model(
        _TUTORIALS / filename, ms.ModelContext(ms.BackendKind.CPU, 0, seed=42)
    )
    # Identical, unconstrained growth isolates the example's division rule.
    definition = example.definition
    spec = definition["spec"]
    assert isinstance(spec, dict)
    spec["mechanics"] = {"enabled": False}
    model = ms.Model.from_definition(definition)
    counts: list[int] = []
    for _ in range(1600):
        model.step(0.01)
        if model.cell_count >= 8192:
            break
        if model.cell_count >= 4096:
            counts.append(model.cell_count)
    assert model.cell_count >= 8192
    assert len(set(counts)) > 60
    assert counts.count(4096) < 5
