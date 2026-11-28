"""Command-line entry point for MicroSimulator batch work."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any, NoReturn, cast

from ._core import (  # pyright: ignore[reportMissingModuleSource]
    Backend,
    BackendKind,
    Model,
    RunReport,
    Simulation,
    backend_available,
    backend_device_count,
    read_document,
    resolve_document,
    validate_document,
    write_document,
)
from .checkpoint import CheckpointError, JSONValue
from .runner import BatchError, ModelContext, build_model

_UINT64_MAX = (1 << 64) - 1
_BACKENDS = {
    "cpu": BackendKind.CPU,
    "metal": BackendKind.METAL,
    "cuda": BackendKind.CUDA,
}
# The command-line name of each backend a run document can state.
_DOCUMENT_BACKENDS = {"CPU": "cpu", "Metal": "metal", "CUDA": "cuda"}


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="microsimulator", description="MicroSimulator batch runner"
    )
    commands = parser.add_subparsers(dest="command", required=True)

    devices = commands.add_parser("devices", help="list available native compute devices")
    devices.add_argument("--json", action="store_true", help="emit machine-readable JSON")

    run = commands.add_parser("run", help="run a model or resume a checkpoint")
    _add_source_arguments(run)
    run.add_argument("--steps", type=int, help="required unless a run document states stop.steps")
    run.add_argument(
        "--dt", type=float, help="required unless the model or run states a time step"
    )
    run.add_argument(
        "--output", type=Path, help="required unless a run document states an output path"
    )
    run.add_argument("--checkpoint-every", type=int)
    run.add_argument(
        "--stop-cell-count",
        type=int,
        help="stop after the first step reaching this many cells",
    )
    run.add_argument("--progress-every", type=int, default=100)
    run.add_argument("--overwrite", action="store_true")
    run.add_argument("--quiet", action="store_true")

    view = commands.add_parser("view", help="control a model in the local scene viewer")
    _add_source_arguments(view)
    view.add_argument("--dt", type=float, help="required unless a definition states a time step")
    view.add_argument("--host", choices=("127.0.0.1", "::1", "localhost"), default="127.0.0.1")
    view.add_argument("--port", type=int, default=8765)
    view.add_argument("--frame-steps", type=int, default=1)
    view.add_argument("--fps", type=float, default=30.0)
    view.add_argument("--checkpoint-output", type=Path)
    view.add_argument(
        "--overwrite",
        action="store_true",
        help="allow --checkpoint-output to replace an existing file",
    )
    view.add_argument("--viewer-dist", type=Path)
    view.add_argument("--open", action="store_true", help="open the live URL in a browser")

    analysis = commands.add_parser(
        "export-analysis", help="export ordered checkpoints to Parquet and Zarr"
    )
    analysis.add_argument("checkpoints", nargs="+", type=Path)
    analysis.add_argument("--output", type=Path, required=True)
    analysis.add_argument("--backend", choices=tuple(_BACKENDS), default="cpu")
    analysis.add_argument("--device-index", type=int, default=0)
    analysis.add_argument("--contacts", action="store_true", help="derive cell contacts")
    analysis.add_argument(
        "--external-contacts", action="store_true", help="derive constraint contacts"
    )
    analysis.add_argument(
        "--path-provenance",
        action="store_true",
        help="record absolute checkpoint paths in the manifest",
    )
    analysis.add_argument("--overwrite", action="store_true")

    replay = commands.add_parser(
        "export-replay", help="export explicitly ordered checkpoints for offline replay"
    )
    replay.add_argument("checkpoints", nargs="+", type=Path)
    replay.add_argument("--output", type=Path, required=True, help="new replay bundle directory")

    export = commands.add_parser(
        "export-definition", help="write the Model or Run document of a model"
    )
    _add_source_arguments(export)
    export.add_argument(
        "--kind",
        choices=("model", "run"),
        default="model",
        help="a Model document, or a Run document holding the model inline",
    )
    export.add_argument("--output", type=Path, required=True)
    export.add_argument("--overwrite", action="store_true")

    validate = commands.add_parser(
        "validate", help="check a Model, Run, or List document and say where it goes wrong"
    )
    validate.add_argument("document", type=Path)

    manifest = commands.add_parser(
        "run-manifest", help="execute one named job from a data-only run manifest"
    )
    manifest.add_argument("manifest", type=Path)
    manifest.add_argument("--job", required=True, help="stable job ID to execute")
    manifest.add_argument("--progress-every", type=int, default=100)
    manifest.add_argument("--overwrite", action="store_true")
    manifest.add_argument("--quiet", action="store_true")
    return parser


def _add_source_arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument(
        "--model",
        type=Path,
        help="Python file defining build(context), which returns a Model",
    )
    parser.add_argument(
        "--resume", type=Path, help="checkpoint of a model to continue; it needs no --model"
    )
    parser.add_argument(
        "--definition",
        type=Path,
        help="Model, Run, or List document to build the model from; no code is executed",
    )
    parser.add_argument(
        "--backend",
        choices=tuple(_BACKENDS),
        help="default: the backend a run document states, otherwise cpu",
    )
    parser.add_argument("--device-index", type=int)
    parser.add_argument(
        "--seed", type=int, help="default: the seed a run document states, otherwise 0"
    )
    parser.add_argument(
        "--parameter",
        action="append",
        default=[],
        metavar="NAME=JSON",
        help="model parameter; repeat for multiple values",
    )


def _json_value(value: object, path: str) -> JSONValue:
    if value is None or isinstance(value, str | bool):
        return value
    if isinstance(value, int):
        return value
    if isinstance(value, float):
        if not math.isfinite(value):
            raise BatchError(f"{path} must be finite JSON")
        return value
    if isinstance(value, list):
        return [_json_value(item, f"{path}[]") for item in cast(list[object], value)]
    if isinstance(value, dict):
        mapping = cast(dict[object, object], value)
        if not all(isinstance(key, str) for key in mapping):
            raise BatchError(f"{path} must use string object keys")
        return {cast(str, key): _json_value(item, f"{path}.{key}") for key, item in mapping.items()}
    raise BatchError(f"{path} is not JSON data")


def _parameters(values: Sequence[str]) -> dict[str, JSONValue]:
    result: dict[str, JSONValue] = {}
    for value in values:
        name, separator, encoded = value.partition("=")
        if not separator or not name:
            raise BatchError(f"invalid parameter {value!r}; expected NAME=JSON")
        if name in result:
            raise BatchError(f"duplicate parameter {name!r}")

        def reject_constant(constant: str, parameter_name: str = name) -> NoReturn:
            raise BatchError(f"parameter {parameter_name!r} contains {constant}")

        try:
            decoded = json.loads(encoded, parse_constant=reject_constant)
        except json.JSONDecodeError as error:
            raise BatchError(f"parameter {name!r} is not valid JSON: {error.msg}") from error
        result[name] = _json_value(cast(object, decoded), f"parameter {name!r}")
    return result


def _device_records() -> list[dict[str, JSONValue]]:
    records: list[dict[str, JSONValue]] = []
    for name, backend in _BACKENDS.items():
        count = backend_device_count(backend)
        if count == 0:
            records.append({"backend": name, "available": False, "devices": []})
            continue
        devices: list[JSONValue] = []
        for device_index in range(count):
            info = Simulation(backend, device_index=device_index).backend_info
            devices.append({"index": info.device_index, "name": info.device})
        records.append({"backend": name, "available": True, "devices": devices})
    return records


def _devices(json_output: bool) -> int:
    records = _device_records()
    if json_output:
        print(json.dumps(records, indent=2, sort_keys=True))
        return 0
    for record in records:
        backend = cast(str, record["backend"])
        devices = cast(list[JSONValue], record["devices"])
        if not devices:
            print(f"{backend}: unavailable")
            continue
        for device in devices:
            device_record = cast(dict[str, JSONValue], device)
            print(f"{backend}:{device_record['index']} {device_record['name']}")
    return 0


def _resume_provenance(path: Path) -> dict[str, JSONValue]:
    source = path.resolve()
    try:
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
    except OSError as error:
        raise BatchError(f"could not read checkpoint {source}") from error
    return {"resume": {"path": str(source), "sha256": digest}}


def _report_interval(interval: int, quiet: bool) -> int:
    if quiet:
        return 0
    if interval <= 0:
        raise BatchError("progress interval must be positive unless --quiet is used")
    return interval


@dataclass(frozen=True)
class _Source:
    """Where a command's model comes from."""

    build: Callable[[], tuple[Model, dict[str, JSONValue]]]
    # The spec of the run document the model comes from, with the directory
    # its relative paths start at. None for a model file or a checkpoint.
    run: dict[str, Any] | None = None
    directory: Path | None = None


def _backend(arguments: argparse.Namespace, stated: dict[str, Any] | None) -> Backend:
    """The backend the command line names, else the one a run document states."""
    name = cast(str | None, arguments.backend)
    if name is None:
        name = _DOCUMENT_BACKENDS[stated["type"]] if stated is not None else "cpu"
    device_index = cast(int | None, arguments.device_index)
    if device_index is None:
        device_index = cast(int, stated["deviceIndex"]) if stated is not None else 0
    backend = _BACKENDS[name]
    if device_index < 0 or not backend_available(backend, device_index):
        count = backend_device_count(backend)
        raise BatchError(
            f"backend {name} device {device_index} is unavailable ({count} device(s) found)"
        )
    return Backend(backend, device_index)


def _definition_source(arguments: argparse.Namespace, path: Path) -> _Source:
    source = path.resolve()
    try:
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
    except OSError as error:
        raise BatchError(f"could not read definition {source}") from error
    document = resolve_document(read_document(source))
    spec = cast(dict[str, Any], document["spec"])
    seed = _count(cast(int | None, arguments.seed), "--seed")
    if seed is not None:
        spec["seed"] = str(seed)
    backend = _backend(arguments, cast(dict[str, Any], spec["backend"]))
    provenance: dict[str, JSONValue] = {
        "definition": {"path": str(source), "sha256": digest, "seed": int(spec["seed"])}
    }

    def build() -> tuple[Model, dict[str, JSONValue]]:
        return Model.from_definition(document, backend), provenance

    return _Source(build, spec, source.parent)


def _model_source(arguments: argparse.Namespace) -> _Source:
    parameters = _parameters(cast(list[str], arguments.parameter))
    model_path = cast(Path | None, arguments.model)
    resume_path = cast(Path | None, arguments.resume)
    definition_path = cast(Path | None, arguments.definition)
    if model_path is not None and resume_path is not None:
        raise BatchError("a checkpoint holds its whole model; pass --resume without --model")
    if definition_path is not None:
        if model_path is not None or resume_path is not None:
            raise BatchError(
                "a definition is a whole model; pass --definition without --model or --resume"
            )
        if parameters:
            raise BatchError("--parameter is only valid with --model")
        return _definition_source(arguments, definition_path)

    backend = _backend(arguments, None)
    if model_path is not None:
        seed = cast(int | None, arguments.seed) or 0

        def build() -> tuple[Model, dict[str, JSONValue]]:
            context = ModelContext(backend.kind, backend.device_index, seed, parameters)
            return build_model(model_path, context)

        return _Source(build)
    if resume_path is None:
        raise BatchError("a model, a definition, or a checkpoint is required")
    if parameters:
        raise BatchError("--parameter is only valid with --model")

    def resume() -> tuple[Model, dict[str, JSONValue]]:
        return Model.load(resume_path, backend), _resume_provenance(resume_path)

    return _Source(resume)


def _print_report(report: RunReport) -> None:
    print(
        f"wrote {report.output} steps={report.completed_steps} "
        f"time={report.time:.9g} cells={report.cell_count} "
        f"stop={report.stop_reason.name.lower()}"
    )


def _count(value: int | None, name: str, *, least: int = 0) -> int | None:
    if value is not None and not least <= value <= _UINT64_MAX:
        raise BatchError(f"{name} must be an integer in [{least}, {_UINT64_MAX}]")
    return value


def _time_step(spec: dict[str, Any]) -> float | None:
    """The time step a resolved run document states: its own, else its model's."""
    step = spec.get("timeStep")
    if step is None:
        step = spec["model"]["spec"]["numerics"].get("timeStep")
    return cast(float | None, step)


def _run(arguments: argparse.Namespace) -> int:
    source = _model_source(arguments)
    stated = source.run if source.run is not None else {}
    stop = cast(dict[str, Any], stated.get("stop", {}))
    steps = _count(cast(int | None, arguments.steps), "--steps")
    if steps is None:
        steps = cast(int | None, stop.get("steps"))
    if steps is None:
        raise BatchError("--steps is required unless a run document states stop.steps")
    checkpoint_every = _count(cast(int | None, arguments.checkpoint_every), "--checkpoint-every")
    if checkpoint_every is None:
        checkpoint_every = cast(int, stated.get("checkpoint", {}).get("every", 0))
    until_cells = _count(cast(int | None, arguments.stop_cell_count), "--stop-cell-count", least=1)
    if until_cells is None:
        until_cells = cast(int | None, stop.get("cellCount"))
    output = cast(Path | None, arguments.output)
    if output is None and "output" in stated and source.directory is not None:
        output = source.directory / cast(str, stated["output"]["path"])
    if output is None:
        raise BatchError("--output is required unless a run document states an output path")

    model, provenance = source.build()
    dt = cast(float | None, arguments.dt)
    if dt is None:
        # The model holds its run's time step when the run states one.
        numerics = cast(dict[str, Any], model.definition["spec"])["numerics"]
        dt = cast(float | None, numerics.get("timeStep"))
    if dt is None:
        raise BatchError("--dt is required unless the model or run states a time step")
    report = model.run(
        steps=steps,
        dt=dt,
        output=output,
        checkpoint_every=checkpoint_every,
        until_cells=until_cells,
        overwrite=cast(bool, arguments.overwrite),
        report_every=_report_interval(
            cast(int, arguments.progress_every), cast(bool, arguments.quiet)
        ),
        provenance=provenance,
    )
    _print_report(report)
    return 0


def _export_definition(arguments: argparse.Namespace) -> int:
    output = cast(Path, arguments.output)
    if output.exists() and not cast(bool, arguments.overwrite):
        raise BatchError(f"output already exists: {output}")
    model, _ = _model_source(arguments).build()
    kind = cast(str, arguments.kind)
    document = model.definition if kind == "model" else model.run_definition
    if output.parent != Path():
        output.parent.mkdir(parents=True, exist_ok=True)
    write_document(output, document)
    name = cast(dict[str, Any], document["metadata"])["name"]
    print(f"wrote {output} kind={document['kind']} name={name}")
    return 0


def _validate(arguments: argparse.Namespace) -> int:
    path = cast(Path, arguments.document)
    try:
        document = read_document(path)
    except RuntimeError as error:
        raise BatchError(f"could not read document {path}") from error
    issues = validate_document(document)
    for issue in issues:
        print(f"{issue.path}: {issue.message}")
    if issues:
        return 2
    print(f"valid {path}")
    return 0


def _viewer_distribution(value: Path | None) -> Path:
    if value is not None:
        return value.resolve()
    source_distribution = Path(__file__).resolve().parents[3] / "viewer" / "dist"
    if source_distribution.is_dir():
        return source_distribution
    raise BatchError("viewer build not found; run `pnpm --dir viewer build` or pass --viewer-dist")


def _view(arguments: argparse.Namespace) -> int:
    try:
        from .viewer_server import LiveSession, serve_live
    except ModuleNotFoundError as error:
        if error.name == "aiohttp":
            raise BatchError("live viewer requires `microsimulator[viewer]`") from error
        raise

    checkpoint_output = cast(Path | None, arguments.checkpoint_output)
    resume = cast(Path | None, arguments.resume)
    if (
        checkpoint_output is not None
        and resume is not None
        and checkpoint_output.resolve() == resume.resolve()
    ):
        raise BatchError("--checkpoint-output must not be the --resume checkpoint")
    viewer_dist = _viewer_distribution(cast(Path | None, arguments.viewer_dist))
    source = _model_source(arguments)
    dt = cast(float | None, arguments.dt)
    if dt is None and source.run is not None:
        dt = _time_step(source.run)
    if dt is None:
        raise BatchError("--dt is required unless a definition states a time step")
    session = LiveSession(
        source.build,
        dt=dt,
        checkpoint_output=checkpoint_output,
        overwrite=cast(bool, arguments.overwrite),
    )
    serve_live(
        session,
        viewer_dist,
        host=cast(str, arguments.host),
        port=cast(int, arguments.port),
        frame_steps=cast(int, arguments.frame_steps),
        fps=cast(float, arguments.fps),
        open_browser=cast(bool, arguments.open),
    )
    return 0


def _export_analysis(arguments: argparse.Namespace) -> int:
    try:
        from .analysis import export_dataset
    except ModuleNotFoundError as error:
        if error.name in {"pyarrow", "zarr"}:
            raise BatchError("analysis export requires `microsimulator[analysis]`") from error
        raise

    backend_name = cast(str, arguments.backend)
    backend = _BACKENDS[backend_name]
    device_index = cast(int, arguments.device_index)
    if device_index < 0 or not backend_available(backend, device_index):
        count = backend_device_count(backend)
        raise BatchError(
            f"backend {backend_name} device {device_index} is unavailable ({count} device(s) found)"
        )
    summary = export_dataset(
        cast(list[Path], arguments.checkpoints),
        cast(Path, arguments.output),
        backend=backend,
        device_index=device_index,
        include_contacts=cast(bool, arguments.contacts),
        include_external_contacts=cast(bool, arguments.external_contacts),
        path_provenance=cast(bool, arguments.path_provenance),
        replace=cast(bool, arguments.overwrite),
    )
    print(
        f"wrote {summary.output} frames={summary.frame_count} "
        f"cells={summary.cell_rows} signal_epochs={summary.signal_epochs}"
    )
    return 0


def _run_manifest(arguments: argparse.Namespace) -> int:
    from .run_manifest import execute_run_job, load_run_manifest

    manifest = load_run_manifest(cast(Path, arguments.manifest))
    report = execute_run_job(
        manifest,
        cast(str, arguments.job),
        overwrite=cast(bool, arguments.overwrite),
        report_every=_report_interval(
            cast(int, arguments.progress_every), cast(bool, arguments.quiet)
        ),
    )
    _print_report(report)
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    """Run the ``microsimulator`` command and return its process status."""

    arguments = _parser().parse_args(argv)
    try:
        if arguments.command == "devices":
            return _devices(cast(bool, arguments.json))
        if arguments.command == "view":
            return _view(arguments)
        if arguments.command == "export-analysis":
            return _export_analysis(arguments)
        if arguments.command == "export-replay":
            from .replay import export_replay

            summary = export_replay(
                cast(list[Path], arguments.checkpoints), cast(Path, arguments.output)
            )
            print(f"wrote {summary.output} frames={summary.frame_count}")
            return 0
        if arguments.command == "run-manifest":
            return _run_manifest(arguments)
        if arguments.command == "export-definition":
            return _export_definition(arguments)
        if arguments.command == "validate":
            return _validate(arguments)
        return _run(arguments)
    except (
        BatchError,
        CheckpointError,
        IndexError,
        ValueError,
        RuntimeError,
    ) as error:
        print(f"microsimulator: {error}", file=sys.stderr)
        return 2
