"""Conformance to the model and run specification under ``spec/v1alpha1``.

The valid documents normalize to their expected forms and build, the invalid
ones are rejected where their index says, the JSON Schemas agree with the
engine about both, and the defaults the schemas state are the defaults the
engine fills in.
"""

from __future__ import annotations

import copy
import json
import subprocess
import sys
from pathlib import Path
from typing import Any, cast

import microsimulator as ms
import numpy as np
import pytest
from jsonschema import Draft202012Validator
from referencing import Registry, Resource

_ROOT = Path(__file__).resolve().parents[2]
_SPEC = _ROOT / "spec" / "v1alpha1"
_EXAMPLES = _SPEC / "examples"
_INVALID = _SPEC / "invalid"
_KINDS = ("model", "run")

Json = Any


def _read(path: Path) -> Json:
    return json.loads(path.read_text(encoding="utf-8"))


_SCHEMAS: dict[str, Json] = {kind: _read(_SPEC / f"{kind}.schema.json") for kind in _KINDS}
# The schema library is typed loosely, so it is used through `Any`.
_REGISTRY: Any = cast(Any, Registry)().with_resources(
    [(schema["$id"], cast(Any, Resource).from_contents(schema)) for schema in _SCHEMAS.values()]
)


def _validator(schema: Json) -> Any:
    return Draft202012Validator(schema, registry=_REGISTRY)


def _valid(validator: Any, document: Json) -> bool:
    return bool(validator.is_valid(document))


_VALIDATORS = {kind: _validator(schema) for kind, schema in _SCHEMAS.items()}


def _documents() -> list[Path]:
    return sorted(
        path for path in _EXAMPLES.iterdir() if path.name.endswith((".model.json", ".run.json"))
    )


def _sibling(document: Path, form: str) -> Path:
    return document.with_name(f"{document.name.removesuffix('.json')}.{form}.json")


def _schema_errors(resource: Json) -> list[str]:
    validator = _VALIDATORS[resource["kind"].lower()]
    return [
        f"{list(error.absolute_path)}: {error.message}" for error in validator.iter_errors(resource)
    ]


@pytest.mark.parametrize("path", _documents(), ids=lambda path: path.name)
def test_valid_document_normalizes_builds_and_satisfies_its_schema(path: Path) -> None:
    document = ms.read_document(path)
    normalized = ms.normalize_document(document)
    expected = _sibling(path, "normalized")
    if expected.exists():
        assert normalized == _read(expected)
    else:
        assert ms.compact_document(normalized) == document
    assert ms.normalize_document(normalized) == normalized
    for full in (document, normalized):
        compact = ms.compact_document(full)
        assert ms.compact_document(compact) == compact
        assert ms.normalize_document(compact) == normalized
    assert [(issue.path, issue.message) for issue in ms.validate_document(document)] == []

    for resource in (_read(path), normalized):
        assert _schema_errors(resource) == []


def test_saves_omit_defaults_and_preserve_explicit_choices(tmp_path: Path) -> None:
    model = (
        ms.Model.builder("defaults")
        .mechanics(ms.Mechanics(axial_stiffness=500))
        .inoculate(
            ms.Strain("rod").divides_at(4.0, ms.Jitter.NONE),
            [ms.Founder(), ms.Founder(position=(5, 0, 0))],
        )
        .build()
    )
    path = tmp_path / "defaults.run.json"
    ms.write_document(path, model.run_definition)
    saved = _read(path)
    assert set(saved["spec"]) == {"model"}
    spec = saved["spec"]["model"]["spec"]
    assert spec["mechanics"] == {"axialStiffness": 500}
    assert "numerics" not in spec and "environment" not in spec
    assert spec["strains"][0]["jitter"] == "None"
    assert spec["strains"][0]["founders"] == [{}, {"position": [5, 0, 0]}]
    assert ms.Model.from_definition(saved).run_definition == model.run_definition

    checkpoint = tmp_path / "state.json"
    model.save(checkpoint)
    definition = _read(checkpoint)["model"]["definition"]
    assert definition == model.run_definition
    assert definition["spec"]["model"]["spec"]["mechanics"]["wallStiffness"] == 20000


def test_compaction_respects_schema_boundaries() -> None:
    document = _read(_EXAMPLES / "colony.model.json")
    document["spec"] = {
        "mechanics": {"enabled": False, "wallStiffness": 20000, "axialStiffness": 500},
        "environment": {"device": {"type": "Chamber", "planes": [{"point": [0, 0, 0]}]}},
        "extensions": {"example.org/physics": {"mechanics": {"wallStiffness": 20000}}},
    }
    before = copy.deepcopy(document)
    saved: Json = ms.compact_document(document)
    assert document == before
    assert saved["spec"]["mechanics"] == {"enabled": False, "axialStiffness": 500}
    assert saved["spec"]["environment"]["device"] == {"type": "Chamber", "planes": [{}]}
    assert saved["spec"]["extensions"] == before["spec"]["extensions"]


def test_the_example_models_are_the_fixtures_generated_from_them() -> None:
    check = subprocess.run(
        [sys.executable, str(_ROOT / "scripts" / "generate_model_fixtures.py"), "--check"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert check.returncode == 0, check.stderr


_INDEX = cast(list[dict[str, Any]], _read(_INVALID / "index.json"))


def test_the_index_lists_every_invalid_document() -> None:
    present = sorted(path.name for path in _INVALID.iterdir() if path.name != "index.json")
    assert [entry["file"] for entry in _INDEX] == present
    for entry in _INDEX:
        assert sorted(entry) == ["file", "path", "reason", "schema", "schemaRejects"]
        assert entry["reason"]


@pytest.mark.parametrize("entry", _INDEX, ids=lambda entry: entry["file"])
def test_invalid_document_is_rejected_where_the_index_says(entry: dict[str, Any]) -> None:
    path = _INVALID / entry["file"]
    if entry["path"] is None:
        # Text that is not JSON never becomes a document.
        with pytest.raises(ValueError):
            ms.read_document(path)
        return
    issues = ms.validate_document(ms.read_document(path))
    assert issues and issues[0].path == entry["path"], [(i.path, i.message) for i in issues]

    # A schema is necessary and not sufficient: it rejects what it can state,
    # and accepts a document only the rest of the specification rules out.
    if entry["schema"] is not None:
        rejects = not _valid(_VALIDATORS[entry["schema"]], _read(path))
        assert rejects == entry["schemaRejects"]


def test_normalizing_keeps_half_a_port_span_for_the_engine_to_reject() -> None:
    document = ms.read_document(_INVALID / "port-with-half-a-span.json")
    normalized = cast(Any, ms.normalize_document(document))
    port = normalized["spec"]["environment"]["device"]["ports"][0]
    assert port["low"] == 2.0 and "high" not in port
    with pytest.raises(ValueError, match="both ends of its span or neither"):
        ms.Model.from_definition(normalized)


def test_the_schemas_are_schemas() -> None:
    for schema in _SCHEMAS.values():
        Draft202012Validator.check_schema(schema)


# --- Defaults ---------------------------------------------------------------
#
# The check below fills a sparse document in from nothing but the schemas, and
# requires the result to equal the engine's normalized form. A default the
# engine and a schema disagree on, in either direction, fails it.

_Location = tuple[str, str]


def _resolve(reference: str, file: str) -> tuple[Json, _Location]:
    target_file, _, pointer = reference.partition("#")
    target_file = target_file or file
    node: Json = _SCHEMAS[target_file.removesuffix(".schema.json")]
    for part in pointer.strip("/").split("/"):
        node = node[part]
    return node, (target_file, pointer)


def _merged(schema: Json, location: _Location) -> tuple[Json, _Location]:
    """A schema with what it refers to, the referring schema's keywords first."""
    while "$ref" in schema:
        target, target_location = _resolve(schema["$ref"], location[0])
        siblings = {key: value for key, value in schema.items() if key != "$ref"}
        schema, location = {**target, **siblings}, target_location
    return schema, location


class _Filler:
    def __init__(self) -> None:
        self.applied: set[_Location] = set()

    def fill(self, schema: Json, value: Json, location: _Location) -> Json:
        unchanged: Json = value
        schema, location = _merged(schema, location)
        union = next((key for key in ("oneOf", "anyOf") if key in schema), None)
        if union is not None and "properties" not in schema:
            identifier = _SCHEMAS[location[0].removesuffix(".schema.json")]["$id"]
            for index, variant in enumerate(schema[union]):
                branch = (location[0], f"{location[1]}/{union}/{index}")
                if _valid(_validator({"$ref": f"{identifier}#{branch[1]}"}), value):
                    return self.fill(variant, value, branch)
            raise AssertionError(f"no variant of {location} holds {value!r}")
        if isinstance(value, dict) and "properties" in schema:
            members = cast(dict[str, Json], value)
            filled: dict[str, Json] = {}
            for name, member in schema["properties"].items():
                where = (location[0], f"{location[1]}/properties/{name}")
                if name in members:
                    filled[name] = self.fill(member, members[name], where)
                elif "default" in _merged(member, where)[0]:
                    self.applied.add(self._default_location(member, where))
                    default = copy.deepcopy(_merged(member, where)[0]["default"])
                    filled[name] = self.fill(member, default, where)
            return filled
        if isinstance(value, list) and "items" in schema:
            where = (location[0], f"{location[1]}/items")
            return [self.fill(schema["items"], item, where) for item in cast(list[Json], value)]
        if isinstance(value, int | float) and not isinstance(value, bool):
            if schema.get("type") == "integer":
                return int(value)
            if schema.get("type") == "number":
                return float(np.float32(value))
        return unchanged

    @staticmethod
    def _default_location(member: Json, where: _Location) -> _Location:
        # A default lives on the property that states it, or on what that
        # property refers to.
        while "default" not in member:
            member, where = _resolve(member["$ref"], where[0])
        return where


def _default_locations() -> set[_Location]:
    found: set[_Location] = set()

    def walk(node: Json, file: str, pointer: str) -> None:
        if isinstance(node, dict):
            members = cast(dict[str, Json], node)
            # A member named "default" is a property; a default is beside a type.
            is_schema = "type" in members or "$ref" in members or "const" in members
            if "default" in members and is_schema:
                found.add((file, pointer))
            for key, member in members.items():
                if key != "default":
                    walk(member, file, f"{pointer}/{key}")
        elif isinstance(node, list):
            for index, member in enumerate(cast(list[Json], node)):
                walk(member, file, f"{pointer}/{index}")

    for kind, schema in _SCHEMAS.items():
        walk(schema, f"{kind}.schema.json", "")
    return found


def _filled(resource: Json, filler: _Filler) -> Json:
    """A resource as the specification normalizes it, using only the schemas."""
    kind = resource["kind"].lower()
    filled = filler.fill(_SCHEMAS[kind], resource, (f"{kind}.schema.json", ""))
    filled.pop("status", None)
    # What the schemas cannot state: a model's title defaults to its name, and
    # an inline model's name to its run's.
    if kind == "model":
        filled["spec"].setdefault("title", filled["metadata"]["name"])
    else:
        model = filled["spec"]["model"]
        model["metadata"] = {"name": filled["metadata"]["name"], **model.get("metadata", {})}
        model["spec"].setdefault("title", model["metadata"]["name"])
        filled["spec"]["model"] = {"metadata": model["metadata"], "spec": model["spec"]}
    return filled


def test_the_defaults_in_the_schemas_are_the_defaults_the_engine_fills_in() -> None:
    filler = _Filler()
    # The adhesion fixture exercises schema defaults even though the
    # well-posedness check excludes it from the standard examples.
    adhesion = _ROOT / "tests" / "source" / "cell_adhesion.model.json"
    assert _schema_errors(_read(adhesion)) == []
    for path in [*_documents(), adhesion]:
        document = _read(path)
        assert _filled(document, filler) == ms.normalize_document(document), path.name

    # A minimal coating uses default decay and reach and has no viscosity law.
    chamber = _read(_EXAMPLES / "chamber.model.json")
    chamber["spec"]["environment"]["media"][0]["coating"] = {
        "density": 1,
        "halfDensity": 0.05,
        "adsorption": {"bindingRate": 0.1, "releaseRate": 0.5, "saturationDensity": 0.5},
    }
    assert _schema_errors(chamber) == []
    assert _filled(chamber, filler) == ms.normalize_document(chamber)

    # Every default a schema states is one some document above left out.
    assert sorted(_default_locations() - filler.applied) == []


def test_eps_media_survive_schema_and_engine_roundtrip(tmp_path: Path) -> None:
    context = ms.ModelContext(ms.BackendKind.CPU, 0, 42, experimental_eps=True)
    model, _ = ms.build_model(_ROOT / "examples/microfluidic_trap_eps.py", context)
    for document in (model.definition, model.run_definition):
        path = tmp_path / f"trap.{document['kind']}.json"
        ms.write_document(path, document)
        saved = _read(path)
        assert _schema_errors(saved) == []
        assert _schema_errors(document) == []
        assert ms.normalize_document(saved) == ms.normalize_document(document)

    media = cast(Json, model.definition)["spec"]["environment"]["media"]
    coating = next(item["coating"] for item in media if item["signal"] == "EPS")
    schema = _validator(
        _SCHEMAS["model"]["$defs"]["coating"] | {"$defs": _SCHEMAS["model"]["$defs"]}
    )
    assert _valid(schema, coating)
    assert _valid(schema, {**coating, "partners": "anyCell"})
    for key in ("adsorption", "partners", "cellAdhesion", "wallAdhesion", "wallAdsorption"):
        assert not _valid(schema, {k: v for k, v in coating.items() if k != key})
    assert not _valid(schema, {**coating, "partners": "unknown"})
    assert not _valid(schema, {**coating, "typo": 1})

    law = ms.viscosity.xanthan_jaafar_dilute(ms.Expr(ms.Signal("EPS"))).to_json()
    assert _valid(schema, {**coating, "relativeViscosity": law})
    assert not _valid(schema, {**coating, "viscosityCoefficient": 0.5})
    assert not _valid(schema, {**coating, "coatingReach": True})
    document = cast(Json, model.definition)
    eps = next(m for m in document["spec"]["environment"]["media"] if m["signal"] == "EPS")
    eps["coating"]["relativeViscosity"] = law
    assert _schema_errors(document) == []
    assert ms.normalize_document(ms.compact_document(document)) == document
    nonlinear = ms.Model.from_definition(document, ms.cpu(experimental_eps=True))
    nonlinear.run(steps=5, dt=0.02)
    assert nonlinear.matrix_state(ms.Signal("EPS"))["mobile_amount"] > 0


@pytest.mark.parametrize("example", ["eps_material_balance", "eps_fragments"])
def test_eps_transfer_document(example: str) -> None:
    context = ms.ModelContext(ms.BackendKind.CPU, 0, 42, experimental_eps=True)
    model, _ = ms.build_model(_ROOT / f"examples/{example}.py", context)
    for document in (model.definition, model.run_definition):
        assert _schema_errors(document) == []
        assert ms.normalize_document(ms.compact_document(document)) == document
    for missing in ("sheddingThickness", "sheddingFraction"):
        doc = cast(Json, model.definition)
        del doc["spec"]["environment"]["media"][0]["coating"][missing]
        assert _schema_errors(doc)
        with pytest.raises((RuntimeError, ValueError), match=missing):
            ms.normalize_document(doc)
