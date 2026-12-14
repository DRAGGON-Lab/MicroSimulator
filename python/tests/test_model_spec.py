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
from jsonschema import Draft4Validator, Draft202012Validator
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
        path
        for path in _EXAMPLES.iterdir()
        if path.name.endswith((".model.json", ".run.json", ".list.json"))
    )


def _sibling(document: Path, form: str) -> Path:
    return document.with_name(f"{document.name.removesuffix('.json')}.{form}.json")


def _resources(document: Json) -> list[Json]:
    """The models and runs a document holds: itself, or a list's items."""
    return cast(list[Json], document["items"]) if document["kind"] == "List" else [document]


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

    for resource in (*_resources(_read(path)), *_resources(normalized)):
        assert _schema_errors(resource) == []

    resolved = _sibling(path, "resolved")
    assert resolved.exists() == path.name.endswith(".list.json")
    if resolved.exists():
        assert ms.resolve_document(document) == _read(resolved)
        # A run that names its model resolves to the run that holds it inline.
        assert ms.Model.from_definition(document).run_definition == _read(resolved)


def test_saves_omit_defaults_and_preserve_explicit_choices(tmp_path: Path) -> None:
    model = (
        ms.Model.builder("defaults")
        .division_orientation(ms.surface_colony_turn())
        .mechanics(ms.Mechanics(pair_resistance=1))
        .inoculate(
            ms.Strain("rod").divides_at(4.0).division_orientation(ms.exact_orientation()),
            [ms.Founder(), ms.Founder(position=(5, 0, 0))],
        )
        .build()
    )
    path = tmp_path / "defaults.run.json"
    ms.write_document(path, model.run_definition)
    saved = _read(path)
    assert set(saved["spec"]) == {"model"}
    spec = saved["spec"]["model"]["spec"]
    assert spec["mechanics"] == {"pairResistance": 1}
    assert "numerics" not in spec and "environment" not in spec
    assert "divisionOrientation" not in spec
    assert spec["strains"][0]["divisionOrientation"] == {"type": "Exact"}
    assert spec["strains"][0]["founders"] == [{}, {"position": [5, 0, 0]}]
    assert ms.Model.from_definition(saved).run_definition == model.run_definition

    checkpoint = tmp_path / "state.json"
    model.save(checkpoint)
    definition = _read(checkpoint)["controller"]["definition"]
    assert definition == model.run_definition
    assert definition["spec"]["model"]["spec"]["mechanics"]["roofFootprint"] == 0.25


def test_compaction_respects_schema_boundaries() -> None:
    document = _read(_EXAMPLES / "colony.model.json")
    document["spec"] = {
        "mechanics": {"enabled": False, "wallStiffness": 20000, "roofPoissonRatio": 0},
        "environment": {"device": {"type": "Chamber", "planes": [{"point": [0, 0, 0]}]}},
        "extensions": {"example.org/physics": {"mechanics": {"wallStiffness": 20000}}},
    }
    before = copy.deepcopy(document)
    saved: Json = ms.compact_document(document)
    assert document == before
    assert saved["spec"]["mechanics"] == {"enabled": False, "roofPoissonRatio": 0}
    assert saved["spec"]["environment"]["device"] == {"type": "Chamber", "planes": [{}]}
    assert saved["spec"]["extensions"] == before["spec"]["extensions"]


def test_a_list_and_its_inline_twin_run_the_same_model() -> None:
    listed = ms.Model.from_definition(ms.read_document(_EXAMPLES / "sweep.list.json"))
    inline = ms.Model.from_definition(
        ms.read_document(_EXAMPLES / "sweep.list.resolved.json"), ms.Backend()
    )
    for model in (listed, inline):
        model.run(steps=80, dt=0.05)
    assert listed.cell_count == inline.cell_count > 1
    assert listed.lengths().tolist() == inline.lengths().tolist()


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


def _kept_metadata(metadata: Json) -> Json:
    return {
        key: value
        for key, value in metadata.items()
        if key in ("name", "namespace", "labels", "annotations")
    }


def _filled(resource: Json, filler: _Filler) -> Json:
    """A resource as the specification normalizes it, using only the schemas."""
    kind = resource["kind"].lower()
    filled = filler.fill(_SCHEMAS[kind], resource, (f"{kind}.schema.json", ""))
    filled.pop("status", None)
    filled["metadata"] = _kept_metadata(filled["metadata"])
    # What the schemas cannot state: a model's title defaults to its name, and
    # an inline model's name to its run's.
    if kind == "model":
        filled["spec"].setdefault("title", filled["metadata"]["name"])
    elif "model" in filled["spec"]:
        model = filled["spec"]["model"]
        model["metadata"] = _kept_metadata(
            {"name": filled["metadata"]["name"], **model.get("metadata", {})}
        )
        model["spec"].setdefault("title", model["metadata"]["name"])
        filled["spec"]["model"] = {"metadata": model["metadata"], "spec": model["spec"]}
    return filled


def test_the_defaults_in_the_schemas_are_the_defaults_the_engine_fills_in() -> None:
    filler = _Filler()
    for path in _documents():
        document = _read(path)
        normalized = _resources(ms.normalize_document(document))
        for resource, expected in zip(_resources(document), normalized, strict=True):
            assert _filled(resource, filler) == expected, path.name

    # Every default a schema states is one some document above left out.
    assert sorted(_default_locations() - filler.applied) == []


# --- CustomResourceDefinitions ----------------------------------------------


def test_the_resource_definitions_are_current_and_accept_normalized_documents() -> None:
    check = subprocess.run(
        [sys.executable, str(_ROOT / "scripts" / "generate_crds.py"), "--check"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert check.returncode == 0, check.stderr

    validators: dict[str, Any] = {}
    for kind in _KINDS:
        definition = _read(_SPEC / f"{kind}.crd.json")
        assert definition["metadata"]["name"] == f"{kind}s.microsimulator.org"
        (version,) = definition["spec"]["versions"]
        assert version["name"] == ms.API_VERSION.split("/")[1]
        schema = version["schema"]["openAPIV3Schema"]
        Draft4Validator.check_schema(schema)
        validators[kind] = Draft4Validator(schema)
    for path in _documents():
        for resource in _resources(ms.normalize_document(ms.read_document(path))):
            validator = validators[resource["kind"].lower()]
            assert _valid(validator, resource), path.name
