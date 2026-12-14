"""Write the Model documents of the example models into the specification's fixtures.

Each source in ``model_fixture_sources.json`` is a model file with the seed
and parameters to build it with. Its fixture is the compact document a user
would save. ``--check`` reports a fixture that differs from
what its source builds.

The C++ examples state their models in C++. ``--cpp-checkpoints`` takes a
directory of checkpoints they wrote, named ``cpp-<example>.json``, and writes
the model each one holds.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, cast

import microsimulator as ms

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "spec" / "v1alpha1" / "examples"
SOURCES = Path(__file__).with_name("model_fixture_sources.json")

Json = dict[str, Any]


def sources() -> list[Json]:
    return cast(list[Json], json.loads(SOURCES.read_text(encoding="utf-8")))


def built(source: Json) -> Json:
    """The Model document of one source."""
    context = ms.ModelContext(
        ms.BackendKind.CPU, 0, seed=source["seed"], parameters=source["parameters"]
    )
    model, _ = ms.build_model(ROOT / source["model"], context)
    return cast(Json, model.definition)


def held(checkpoint: Path) -> Json:
    """The Model document of the model a checkpoint holds."""
    controller = json.loads(checkpoint.read_text(encoding="utf-8"))["controller"]
    template = cast(Json, ms.resolve_document(controller["definition"])["spec"])["model"]
    return ms.normalize_document({"apiVersion": ms.API_VERSION, "kind": "Model", **template})


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    parser.add_argument("--check", action="store_true", help="fail when a fixture is stale")
    parser.add_argument(
        "--cpp-checkpoints", type=Path, help="directory of checkpoints the C++ examples wrote"
    )
    arguments = parser.parse_args()

    documents = {f"{source['fixture']}.model.json": built(source) for source in sources()}
    if arguments.cpp_checkpoints is not None:
        for checkpoint in sorted(arguments.cpp_checkpoints.glob("cpp-*.json")):
            documents[f"{checkpoint.stem}.model.json"] = held(checkpoint)

    stale: list[str] = []
    for name, document in documents.items():
        path = EXAMPLES / name
        if arguments.check:
            if not path.is_file() or ms.read_document(path) != ms.compact_document(document):
                stale.append(name)
        else:
            ms.write_document(path, document)
    if stale:
        print(f"stale: {', '.join(stale)}; run scripts/generate_model_fixtures.py", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
