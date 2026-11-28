"""Derive the CustomResourceDefinitions of the model and run documents.

The JSON Schemas under ``spec/v1alpha1`` say what a document holds. A
Kubernetes API server reads a narrower schema language, so each definition
here restates its schema in the structural form a server accepts:

- a reference is replaced by what it refers to;
- an expression, which nests to any depth, is left open;
- a value with several shapes, such as a device, keeps its ``type`` member
  and is otherwise left open;
- a list of named entries is keyed by name.

A definition therefore accepts the normalized form of every document its
schema accepts, and some documents the schema rejects. ``--check`` reports a
definition that is out of date.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, cast

SPEC = Path(__file__).resolve().parents[1] / "spec" / "v1alpha1"
GROUP = "microsimulator.org"
VERSION = "v1alpha1"
KINDS = {"model": "Model", "run": "Run"}

Schema = dict[str, Any]

_OPEN = "x-kubernetes-preserve-unknown-fields"
_DROPPED = ("$schema", "$id", "$defs", "title", "additionalProperties", "propertyNames")


def _load(name: str) -> Schema:
    return cast(Schema, json.loads((SPEC / f"{name}.schema.json").read_text(encoding="utf-8")))


class _Structural:
    """Rewrites schemas, resolving references against the files that hold them."""

    def __init__(self) -> None:
        self._files = {f"{name}.schema.json": _load(name) for name in KINDS}

    def _resolve(self, reference: str, current: str) -> tuple[Schema, str, str]:
        file, _, pointer = reference.partition("#")
        file = file or current
        target: Any = self._files[file]
        name = ""
        for name in pointer.strip("/").split("/"):
            target = target[name]
        return cast(Schema, target), file, name

    def convert(self, schema: Schema, current: str) -> Schema:
        if "$ref" in schema:
            target, file, name = self._resolve(cast(str, schema["$ref"]), current)
            siblings = {key: value for key, value in schema.items() if key != "$ref"}
            if name == "expression":
                merged: Schema = {_OPEN: True}
                for key in ("description", "default"):
                    if key in siblings or key in target:
                        merged[key] = siblings.get(key, target.get(key))
                return merged
            return self.convert({**target, **siblings}, file)

        variants = cast(list[Schema] | None, schema.get("oneOf") or schema.get("anyOf"))
        if variants is not None and all("required" not in v or "properties" in v for v in variants):
            return self._open_union(schema, variants, current)

        out: Schema = {}
        for key, value in schema.items():
            if key == "additionalProperties" and isinstance(value, dict):
                # A map from any key to values of one schema.
                out[key] = self.convert(cast(Schema, value), current)
                continue
            if key in _DROPPED or key == "uniqueItems":
                continue
            if key == "const":
                out["type"] = "boolean" if isinstance(value, bool) else "string"
                out["enum"] = [value]
            elif key == "exclusiveMinimum":
                out["minimum"] = value
                out["exclusiveMinimum"] = True
            elif key == "properties":
                # A member with no schema of its own is one a cluster fills in.
                out[key] = {
                    name: self.convert(cast(Schema, member), current)
                    for name, member in cast(dict[str, Schema], value).items()
                    if member
                }
            elif key == "items":
                out[key] = self.convert(cast(Schema, value), current)
            else:
                out[key] = value
        if out.get("type") == "integer":
            out["format"] = "int64"
        if out.get("type") == "object" and "properties" not in out:
            out[_OPEN] = True
        if out.get("type") == "array":
            self._key_list(out, unique=bool(schema.get("uniqueItems")))
        return out

    def _open_union(self, schema: Schema, variants: list[Schema], current: str) -> Schema:
        """A value with several object shapes keeps only its discriminator."""
        types: list[str] = []
        for variant in variants:
            resolved = self.convert(variant, current)
            discriminator = cast(dict[str, Schema], resolved.get("properties", {})).get("type")
            if discriminator is None:
                raise ValueError("a union's variants are objects with a `type` member")
            types.extend(cast(list[str], discriminator["enum"]))
        out: Schema = {}
        for key in ("description", "default"):
            if key in schema:
                out[key] = schema[key]
        out.update(
            {
                "type": "object",
                "properties": {"type": {"type": "string", "enum": types}},
                "required": ["type"],
                _OPEN: True,
            }
        )
        return out

    @staticmethod
    def _key_list(array: Schema, *, unique: bool) -> None:
        items = cast(Schema, array.get("items", {}))
        required = cast(list[str], items.get("required", []))
        for key in ("name", "signal"):
            if items.get("type") == "object" and key in required:
                array["x-kubernetes-list-type"] = "map"
                array["x-kubernetes-list-map-keys"] = [key]
                return
        if unique:
            array["x-kubernetes-list-type"] = "set"


def definition(name: str) -> Schema:
    """The CustomResourceDefinition of one kind."""
    kind = KINDS[name]
    file = f"{name}.schema.json"
    structural = _Structural()
    schema = _load(name)
    properties = cast(dict[str, Schema], schema["properties"])
    open_schema: Schema = {
        "description": schema["description"],
        "type": "object",
        "properties": {
            "apiVersion": {"type": "string"},
            "kind": {"type": "string"},
            "metadata": {"type": "object"},
            "spec": structural.convert(properties["spec"], file),
            "status": {"type": "object", _OPEN: True},
        },
    }
    if "spec" in cast(list[str], schema["required"]):
        open_schema["required"] = ["spec"]
    plural = f"{name}s"
    return {
        "apiVersion": "apiextensions.k8s.io/v1",
        "kind": "CustomResourceDefinition",
        "metadata": {"name": f"{plural}.{GROUP}"},
        "spec": {
            "group": GROUP,
            "scope": "Namespaced",
            "names": {
                "kind": kind,
                "listKind": f"{kind}List",
                "plural": plural,
                "singular": name,
            },
            "versions": [
                {
                    "name": VERSION,
                    "served": True,
                    "storage": True,
                    "schema": {"openAPIV3Schema": open_schema},
                    "subresources": {"status": {}},
                }
            ],
        },
    }


def encoded(name: str) -> str:
    return json.dumps(definition(name), indent=2) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true", help="fail when a definition is stale")
    arguments = parser.parse_args()
    stale: list[str] = []
    for name in KINDS:
        path = SPEC / f"{name}.crd.json"
        text = encoded(name)
        if arguments.check:
            if not path.is_file() or path.read_text(encoding="utf-8") != text:
                stale.append(path.name)
        else:
            path.write_text(text, encoding="utf-8")
    if stale:
        print(f"stale: {', '.join(stale)}; run scripts/generate_crds.py", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
