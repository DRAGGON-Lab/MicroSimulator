from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
from typing import Any, cast

import microsimulator as ms
import numpy as np
import pytest
from microsimulator.cli import main

# One cell whose place comes from the seed and whose length and strain name
# come from the model parameters.
_MODEL = """import random

import microsimulator as ms


def build(context):
    x = random.Random(context.seed).random()
    cell = ms.Strain(str(context.parameters.get("strain", "cell"))).grows(0.25)
    length = float(context.parameters.get("length", 2.0))
    return (
        ms.Model.builder("runner")
        .on(context.on)
        .seed(context.seed)
        .inoculate(cell, [ms.Founder(position=(x, 0.0, 0.0), length=length)])
        .build()
    )
"""


# A time step of 0.1 as a checkpoint records it: the single-precision value.
_SINGLE_PRECISION_TENTH = float(np.float32(0.1))


def _write_model(path: Path, source: str = _MODEL) -> Path:
    path.write_text(source, encoding="utf-8")
    return path


def _context(seed: int = 0, **parameters: ms.checkpoint.JSONValue) -> ms.ModelContext:
    return ms.ModelContext(ms.BackendKind.CPU, 0, seed=seed, parameters=parameters)


def _document(path: Path) -> dict[str, Any]:
    return cast(dict[str, Any], json.loads(path.read_text(encoding="utf-8")))


def test_built_models_are_deterministic_and_runs_preflight_outputs(
    tmp_path: Path, capfd: pytest.CaptureFixture[str]
) -> None:
    source = _write_model(tmp_path / "model.py")
    model, provenance = ms.build_model(source, _context(1234, length=4.0, strain="rod"))
    assert model.strain_names == ["rod"]
    assert model.lengths().tolist() == [4.0]
    assert provenance == {
        "model": {
            "path": str(source.resolve()),
            "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
            "seed": 1234,
            "parameters": {"length": 4.0, "strain": "rod"},
        }
    }

    output = tmp_path / "nested" / "run.json"
    capfd.readouterr()
    report = model.run(
        steps=3, dt=0.1, output=output, checkpoint_every=2, report_every=2, provenance=provenance
    )
    assert capfd.readouterr().err.splitlines() == [
        "step 2/3 time=0.200000003 cells=1",
        "step 3/3 time=0.300000004 cells=1",
    ]
    assert report.output == output
    assert report.stop_reason == ms.StopReason.STEP_LIMIT
    assert report.periodic_checkpoints == [output.with_name("run.step-00000002.json")]
    assert report.periodic_checkpoints[0].exists()

    document = _document(output)
    assert document["provenance"]["model"] == provenance["model"]
    assert document["provenance"]["run"] == {
        "completed_steps": 3,
        "dt": _SINGLE_PRECISION_TENTH,
        "requested_steps": 3,
        "status": "complete",
        "stop_reason": "step_limit",
        "stopping": {"cell_count": None, "maximum_steps": 3},
    }
    periodic = _document(report.periodic_checkpoints[0])["provenance"]["run"]
    assert (periodic["status"], periodic["completed_steps"], periodic["stop_reason"]) == (
        "running",
        2,
        None,
    )
    restored = ms.Model.load(output)
    assert restored.time == model.time
    assert restored.positions().tolist() == model.positions().tolist()
    assert restored.lengths().tolist() == model.lengths().tolist()

    original_bytes = output.read_bytes()
    with pytest.raises(RuntimeError, match="output already exists"):
        model.run(steps=0, dt=0.1, output=output)
    with pytest.raises(RuntimeError, match=r"output already exists: .*run\.step-00000002\.json"):
        model.run(steps=2, dt=0.1, output=tmp_path / "nested" / "run", checkpoint_every=2)
    assert output.read_bytes() == original_bytes
    with pytest.raises(ValueError, match="periodic checkpoints need an output path"):
        model.run(steps=2, dt=0.1, checkpoint_every=1)

    second, second_provenance = ms.build_model(source, _context(1234, length=4.0, strain="rod"))
    second_output = tmp_path / "second.json"
    second.run(steps=3, dt=0.1, output=second_output, provenance=second_provenance)
    assert _document(second_output)["simulation"] == document["simulation"]
    assert _document(second_output)["controller"] == document["controller"]

    other, _ = ms.build_model(source, _context(1235, length=4.0, strain="rod"))
    assert other.positions().tolist() != model.positions().tolist()


def test_build_model_names_what_is_wrong_with_a_model_file(tmp_path: Path) -> None:
    context = _context()
    with pytest.raises(ms.BatchError, match="could not read model"):
        ms.build_model(tmp_path / "absent.py", context)
    with pytest.raises(ms.BatchError, match=r"must define build\(context\)"):
        ms.build_model(_write_model(tmp_path / "empty.py", "value = 1\n"), context)
    with pytest.raises(ms.BatchError, match="did not return a Model"):
        ms.build_model(
            _write_model(tmp_path / "none.py", "def build(context):\n    return None\n"), context
        )
    with pytest.raises(ms.BatchError, match="failed: strain 'cell' is inoculated twice"):
        ms.build_model(
            _write_model(
                tmp_path / "twice.py",
                "import microsimulator as ms\n"
                "def build(context):\n"
                "    cell = ms.Strain('cell')\n"
                "    return ms.Model.builder('twice').inoculate(cell).inoculate(cell).build()\n",
            ),
            context,
        )

    source = _write_model(tmp_path / "model.py")
    with pytest.raises(ms.BatchError, match="model digest does not match manifest"):
        ms.build_model(source, context, expected_sha256="0" * 64)
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    model, _ = ms.build_model(source, context, expected_sha256=digest)
    assert model.cell_count == 1

    # A model file may import the modules that sit beside it.
    (tmp_path / "shared_strain.py").write_text("NAME = 'shared'\n", encoding="utf-8")
    beside = _write_model(
        tmp_path / "importing.py",
        "import microsimulator as ms\n"
        "from shared_strain import NAME\n"
        "def build(context):\n"
        "    return ms.Model.builder('m').on(context.on).inoculate(ms.Strain(NAME)).build()\n",
    )
    assert ms.build_model(beside, context)[0].strain_names == ["shared"]


@pytest.mark.parametrize(
    ("device_index", "seed", "message"),
    [
        (-1, 0, "device index must be non-negative"),
        (0, -1, "unsigned 64-bit"),
        (0, 1 << 64, "unsigned 64-bit"),
        (7, 0, "backend cpu device 7 is unavailable"),
    ],
)
def test_model_context_rejects_invalid_selections(
    device_index: int, seed: int, message: str
) -> None:
    with pytest.raises(ms.BatchError, match=message):
        ms.ModelContext(ms.BackendKind.CPU, device_index, seed)


def test_model_context_parameters_are_read_only() -> None:
    parameters: dict[str, ms.checkpoint.JSONValue] = {"length": 2.0}
    context = ms.ModelContext(ms.BackendKind.CPU, 0, 3, parameters)
    parameters["length"] = 9.0
    assert dict(context.parameters) == {"length": 2.0}
    with pytest.raises(TypeError):
        cast(dict[str, object], context.parameters)["length"] = 9.0
    assert context.on == ms.cpu()


def test_cell_count_threshold_can_finish_before_the_first_step(
    tmp_path: Path, capfd: pytest.CaptureFixture[str]
) -> None:
    source = _write_model(tmp_path / "model.py")
    model, provenance = ms.build_model(source, _context(5))
    output = tmp_path / "already-large-enough.json"

    capfd.readouterr()
    report = model.run(
        steps=100,
        dt=0.1,
        output=output,
        checkpoint_every=10,
        until_cells=1,
        report_every=1,
        provenance=provenance,
    )
    assert capfd.readouterr().err == ""
    assert report.completed_steps == 0
    assert report.stop_reason == ms.StopReason.CELL_COUNT
    assert report.periodic_checkpoints == []
    assert ms.Model.load(output).time == 0.0
    assert _document(output)["provenance"]["run"] == {
        "completed_steps": 0,
        "dt": _SINGLE_PRECISION_TENTH,
        "requested_steps": 100,
        "status": "complete",
        "stop_reason": "cell_count",
        "stopping": {"cell_count": 1, "maximum_steps": 100},
    }
    with pytest.raises(ValueError, match="cell-count threshold must be positive"):
        model.run(steps=1, dt=0.1, until_cells=0)

    cli_output = tmp_path / "cli-threshold.json"
    arguments = ["run", "--model", str(source), "--steps", "100", "--dt", "0.1", "--quiet"]
    assert main([*arguments, "--stop-cell-count", "1", "--output", str(cli_output)]) == 0
    assert capfd.readouterr().out == f"wrote {cli_output} steps=0 time=0 cells=1 stop=cell_count\n"

    rejected = tmp_path / "rejected.json"
    assert main([*arguments, "--stop-cell-count", "0", "--output", str(rejected)]) == 2
    assert "--stop-cell-count must be an integer in [1," in capfd.readouterr().err
    for flag, value in (
        ("--steps", "-1"),
        ("--checkpoint-every", "-1"),
        ("--stop-cell-count", str(1 << 64)),
        ("--device-index", "-1"),
    ):
        assert main([*arguments, flag, value, "--output", str(rejected)]) == 2
        assert capfd.readouterr().err.startswith("microsimulator: ")
    assert not rejected.exists()


def test_cli_runs_models_resumes_and_lists_devices(
    tmp_path: Path, capfd: pytest.CaptureFixture[str]
) -> None:
    source = _write_model(tmp_path / "model.py")
    first = tmp_path / "first.json"
    run = ["run", "--model", str(source), "--backend", "cpu", "--device-index", "0"]
    run += ["--seed", "99", "--parameter", "length=3.5", "--parameter", 'strain="rod"']
    assert main([*run, "--steps", "2", "--dt", "0.25", "--output", str(first), "--quiet"]) == 0
    assert first.exists()
    captured = capfd.readouterr()
    assert captured.err == ""
    assert captured.out == f"wrote {first} steps=2 time=0.5 cells=1 stop=step_limit\n"
    document = _document(first)
    assert document["provenance"]["model"]["seed"] == 99
    assert document["provenance"]["model"]["parameters"] == {"length": 3.5, "strain": "rod"}

    # A second run to the same output is refused unless it is told to replace it.
    assert main([*run, "--steps", "2", "--dt", "0.25", "--output", str(first), "--quiet"]) == 2
    assert "output already exists" in capfd.readouterr().err
    assert _document(first) == document

    # A checkpoint resumes alone, and reports its progress on standard error.
    resumed = tmp_path / "resumed.json"
    resume = ["run", "--resume", str(first), "--steps", "2", "--dt", "0.25"]
    assert main([*resume, "--output", str(resumed), "--progress-every", "1"]) == 0
    assert capfd.readouterr().err.splitlines() == [
        "step 1/2 time=0.75 cells=1",
        "step 2/2 time=1 cells=1",
    ]
    restored = ms.Model.load(resumed)
    assert math.isclose(restored.time, 1.0)
    assert restored.completed_steps == 4
    assert restored.strain_names == ["rod"]
    resume_document = _document(resumed)
    assert resume_document["provenance"]["resume"] == {
        "path": str(first.resolve()),
        "sha256": hashlib.sha256(first.read_bytes()).hexdigest(),
    }
    assert resume_document["controller"]["completed_steps"] == 4

    uninterrupted = tmp_path / "uninterrupted.json"
    assert (
        main([*run, "--steps", "4", "--dt", "0.25", "--output", str(uninterrupted), "--quiet"]) == 0
    )
    assert _document(uninterrupted)["simulation"] == resume_document["simulation"]
    assert _document(uninterrupted)["controller"] == resume_document["controller"]
    capfd.readouterr()

    assert main(["devices", "--json"]) == 0
    devices = cast(list[dict[str, Any]], json.loads(capfd.readouterr().out))
    cpu = next(record for record in devices if record["backend"] == "cpu")
    assert cpu == {
        "available": True,
        "backend": "cpu",
        "devices": [{"index": 0, "name": "host"}],
    }
    assert main(["devices"]) == 0
    assert "cpu:0 host" in capfd.readouterr().out.splitlines()


def test_cli_resume_never_executes_a_model_file(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    source = _write_model(tmp_path / "model.py")
    checkpoint = tmp_path / "checkpoint.json"
    base = ["--steps", "1", "--dt", "0.1", "--quiet"]
    assert main(["run", "--model", str(source), *base, "--output", str(checkpoint)]) == 0
    capsys.readouterr()

    marker = tmp_path / "executed.txt"
    source.write_text(
        f"from pathlib import Path\nPath({str(marker)!r}).write_text('executed')\n",
        encoding="utf-8",
    )
    output = tmp_path / "must-not-exist.json"
    resume = ["run", "--resume", str(checkpoint), *base, "--output", str(output)]
    assert main([*resume, "--model", str(source)]) == 2
    assert "pass --resume without --model" in capsys.readouterr().err
    assert main([*resume, "--parameter", "length=3"]) == 2
    assert "--parameter is only valid with --model" in capsys.readouterr().err
    assert main(["run", *base, "--output", str(output)]) == 2
    assert "a model, a definition, or a checkpoint is required" in capsys.readouterr().err
    assert (
        main(["run", "--resume", str(tmp_path / "absent.json"), *base, "--output", str(output)])
        == 2
    )
    assert "could not read checkpoint" in capsys.readouterr().err
    assert not marker.exists()
    assert not output.exists()

    # The checkpoint still resumes after the file that built it has changed.
    assert main(resume) == 0
    assert ms.Model.load(output).completed_steps == 2
    assert not marker.exists()


@pytest.mark.parametrize(
    ("arguments", "message"),
    [
        (["--parameter", "length=NaN"], "contains NaN"),
        (["--parameter", "length"], "expected NAME=JSON"),
        (["--parameter", "length=1", "--parameter", "length=2"], "duplicate parameter 'length'"),
        (["--parameter", "length=["], "is not valid JSON"),
        (["--parameter", 'length="long"'], "failed: could not convert string to float"),
        (["--device-index", "5"], "backend cpu device 5 is unavailable (1 device(s) found)"),
        (["--seed", "-1"], "seed must be an unsigned 64-bit integer"),
        (["--dt", "-0.1"], "time step must be finite and non-negative"),
        (["--progress-every", "0"], "progress interval must be positive unless --quiet"),
    ],
)
def test_cli_rejects_bad_arguments_without_creating_output(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], arguments: list[str], message: str
) -> None:
    source = _write_model(tmp_path / "model.py")
    output = tmp_path / "run.json"
    command = ["run", "--model", str(source), "--steps", "1", "--output", str(output)]
    if "--dt" not in arguments:
        command += ["--dt", "0.1"]
    if "--progress-every" not in arguments:
        command += ["--quiet"]
    assert main([*command, *arguments]) == 2
    assert message in capsys.readouterr().err
    assert not output.exists()


def test_cli_exports_validates_and_runs_definitions(
    tmp_path: Path, capfd: pytest.CaptureFixture[str]
) -> None:
    source = _write_model(tmp_path / "model.py")
    model = ["--model", str(source), "--seed", "99", "--parameter", "length=3.5"]

    # A model file exports as a Model document, or as a Run holding it inline.
    model_document = tmp_path / "runner.model.json"
    run_document = tmp_path / "runner.run.json"
    assert main(["export-definition", *model, "--output", str(model_document)]) == 0
    assert capfd.readouterr().out == f"wrote {model_document} kind=Model name=runner\n"
    export_run = ["export-definition", *model, "--kind", "run", "--output", str(run_document)]
    assert main(export_run) == 0
    assert main(export_run) == 2
    assert "output already exists" in capfd.readouterr().err
    run = _document(run_document)
    assert (run["kind"], run["spec"]["seed"]) == ("Run", "99")
    assert run["spec"]["model"]["spec"] == _document(model_document)["spec"]
    assert main(["validate", str(run_document)]) == 0
    assert capfd.readouterr().out == f"valid {run_document}\n"

    # A run from the document is the run from the model file.
    arguments = ["--steps", "8", "--dt", "0.25", "--quiet"]
    from_file = tmp_path / "from-file.json"
    from_document = tmp_path / "from-document.json"
    assert main(["run", *model, *arguments, "--output", str(from_file)]) == 0
    assert (
        main(["run", "--definition", str(run_document), *arguments, "--output", str(from_document)])
        == 0
    )
    capfd.readouterr()
    resumed = [ms.Model.load(path) for path in (from_file, from_document)]
    assert resumed[0].positions().tolist() == resumed[1].positions().tolist()
    assert resumed[0].lengths().tolist() == resumed[1].lengths().tolist()
    provenance = _document(from_document)["provenance"]["definition"]
    assert provenance == {
        "path": str(run_document.resolve()),
        "sha256": hashlib.sha256(run_document.read_bytes()).hexdigest(),
        "seed": 99,
    }

    # A run document can state everything the command line otherwise does, and
    # its output path is relative to the document.
    run["spec"].update(
        {"timeStep": 0.25, "stop": {"steps": 8}, "output": {"path": "stated/result.json"}}
    )
    stated = tmp_path / "stated.run.json"
    stated.write_text(json.dumps(run), encoding="utf-8")
    assert main(["run", "--definition", str(stated), "--quiet"]) == 0
    result = tmp_path / "stated" / "result.json"
    assert capfd.readouterr().out == f"wrote {result} steps=8 time=2 cells=1 stop=step_limit\n"
    assert ms.Model.load(result).lengths().tolist() == resumed[0].lengths().tolist()
    # The command line overrides what the document states.
    seeded = tmp_path / "seeded.json"
    command = ["run", "--definition", str(stated), "--seed", "5", "--steps", "1", "--quiet"]
    assert main([*command, "--output", str(seeded)]) == 0
    capfd.readouterr()
    held = _document(seeded)["controller"]
    assert (held["completed_steps"], held["definition"]["spec"]["seed"]) == (1, "5")

    # A Model document runs with seed zero, and needs what it does not state.
    assert main(["run", "--definition", str(model_document), "--steps", "1", "--quiet"]) == 2
    assert "--output is required unless a run document states an output path" in (
        capfd.readouterr().err
    )
    alone = tmp_path / "alone.json"
    command = ["run", "--definition", str(model_document), "--output", str(alone), "--quiet"]
    assert main([*command, "--steps", "1"]) == 2
    assert "--dt is required unless the model or run states a time step" in capfd.readouterr().err
    assert main([*command, "--dt", "0.25"]) == 2
    assert "--steps is required unless a run document states stop.steps" in capfd.readouterr().err
    assert main([*command, "--dt", "0.25", "--steps", "1"]) == 0
    capfd.readouterr()
    assert _document(alone)["controller"]["definition"]["spec"]["seed"] == "0"

    # A definition is a whole model, and a document that cannot build says where.
    for extra in (["--model", str(source)], ["--resume", str(alone)], ["--parameter", "x=1"]):
        assert main([*command, "--dt", "0.25", "--steps", "1", "--overwrite", *extra]) == 2
        capfd.readouterr()
    run["spec"]["model"]["spec"]["strains"][0]["growth"] = {"signal": "nutrient"}
    broken = tmp_path / "broken.run.json"
    broken.write_text(json.dumps(run), encoding="utf-8")
    assert main(["validate", str(broken)]) == 2
    assert capfd.readouterr().out.startswith("$.spec.model.spec.strains[0].growth: strain 'cell'")
    assert main(["validate", str(tmp_path / "absent.json")]) == 2
    assert "could not read" in capfd.readouterr().err


def test_cli_run_document_states_cadence_and_stopping(
    tmp_path: Path, capfd: pytest.CaptureFixture[str]
) -> None:
    source = _write_model(tmp_path / "model.py")
    document = tmp_path / "limited.run.json"
    model = ["--model", str(source), "--seed", "42", "--parameter", "length=3.5"]
    assert main(["export-definition", *model, "--kind", "run", "--output", str(document)]) == 0
    run = _document(document)
    run["spec"].update(
        {
            "timeStep": 0.25,
            "stop": {"steps": 4},
            "checkpoint": {"every": 2},
            "output": {"path": "limited.json"},
        }
    )
    document.write_text(json.dumps(run), encoding="utf-8")
    capfd.readouterr()

    # The run reports progress, and writes the periodic checkpoints and the last.
    command = ["run", "--definition", str(document)]
    assert main([*command, "--progress-every", "3"]) == 0
    output = tmp_path / "limited.json"
    captured = capfd.readouterr()
    assert captured.err.splitlines() == ["step 3/4 time=0.75 cells=1", "step 4/4 time=1 cells=1"]
    assert captured.out == f"wrote {output} steps=4 time=1 cells=1 stop=step_limit\n"
    assert sorted(path.name for path in tmp_path.glob("limited.step-*.json")) == [
        "limited.step-00000002.json",
        "limited.step-00000004.json",
    ]
    held = _document(output)["controller"]
    assert (held["completed_steps"], held["definition"]["spec"]["seed"]) == (4, "42")
    assert ms.Model.load(output).lengths().tolist()[0] > 3.5

    # An existing output is kept unless the command line allows replacing it.
    before = output.read_bytes()
    assert main([*command, "--quiet"]) == 2
    assert "output already exists" in capfd.readouterr().err
    assert output.read_bytes() == before
    assert main([*command, "--quiet", "--overwrite"]) == 0
    capfd.readouterr()

    # A cell count the model already holds ends the run before its first step.
    run["spec"].update({"stop": {"steps": 4, "cellCount": 1}, "output": {"path": "counted.json"}})
    counted = tmp_path / "counted.run.json"
    counted.write_text(json.dumps(run), encoding="utf-8")
    assert main(["run", "--definition", str(counted), "--quiet"]) == 0
    assert capfd.readouterr().out == (
        f"wrote {tmp_path / 'counted.json'} steps=0 time=0 cells=1 stop=cell_count\n"
    )
