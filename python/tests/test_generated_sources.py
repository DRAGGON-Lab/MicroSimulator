"""The programs of tests/source, which the model API for TypeScript writes from models.

Each Python program is run, and the model it builds is held to the model it was written from.
"""

from __future__ import annotations

import json
import struct
from pathlib import Path
from typing import Any, cast

import microsimulator as ms
import pytest

ROOT = Path(__file__).resolve().parents[2]
SOURCES = ROOT / "tests" / "source"
EXAMPLES = ROOT / "spec" / "v1alpha1" / "examples"
PROGRAMS = sorted(SOURCES.glob("*.py"))


def _single(value: Any) -> Any:
    """A document's numbers as the single-precision values the engine holds."""

    if isinstance(value, bool):
        return value
    if isinstance(value, float):
        return struct.unpack("f", struct.pack("f", value))[0]
    if isinstance(value, list):
        items = cast(list[Any], value)
        return [_single(item) for item in items]
    if isinstance(value, dict):
        members = cast(dict[str, Any], value)
        return {key: _single(item) for key, item in members.items()}
    return value


def _stated(document: dict[str, Any]) -> Any:
    """What a builder states of a model: its normalized spec, without its extensions."""

    normalized: Any = ms.normalize_document(document)
    spec = dict(normalized["spec"])
    spec.pop("extensions", None)
    spec.pop("extensionsRequired", None)
    return _single(spec)


def _expected(name: str) -> dict[str, Any]:
    own = SOURCES / f"{name}.model.json"
    path = own if own.exists() else EXAMPLES / f"{name.replace('_', '-')}.model.json"
    return json.loads(path.read_text(encoding="utf-8"))


def test_the_programs_are_found() -> None:
    assert len(PROGRAMS) >= 10


@pytest.mark.parametrize("program", PROGRAMS, ids=lambda path: path.stem)
def test_a_program_builds_the_model_it_was_written_from(program: Path) -> None:
    scope: dict[str, Any] = {}
    exec(compile(program.read_text(encoding="utf-8"), str(program), "exec"), scope)
    context = ms.ModelContext(
        backend=ms.BackendKind.CPU,
        device_index=0,
        seed=0,
        experimental_cell_adhesion=program.stem == "cell_adhesion",
    )
    model = scope["build"](context)
    expected = _expected(program.stem)
    built = dict(model.definition)
    assert built["metadata"]["name"] == expected["metadata"]["name"]
    assert _stated(built) == _stated(expected)
