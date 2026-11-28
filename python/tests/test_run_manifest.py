from __future__ import annotations

import hashlib
import json
from collections.abc import Callable
from pathlib import Path
from typing import Any, cast

import pytest
from microsimulator import (
    MODEL_CONTROLLER_KIND,
    RUN_MANIFEST_FORMAT,
    RUN_MANIFEST_VERSION,
    RunManifestError,
    StopReason,
    execute_run_job,
    load_checkpoint_bundle,
    load_run_manifest,
)
from microsimulator.cli import main


def _write_model(path: Path, *, side_effect: Path | None = None) -> str:
    effect = f"Path({str(side_effect)!r}).write_text('executed')\n" if side_effect else ""
    path.write_text(
        "from pathlib import Path\n"
        "import microsimulator as ms\n"
        f"{effect}"
        "def build(context):\n"
        "    length = float(context.parameters.get('length', 1.0))\n"
        "    return (\n"
        "        ms.Model.builder('manifest')\n"
        "        .on(context.on)\n"
        "        .seed(context.seed)\n"
        "        .inoculate(ms.Strain('cell').grows(0.5), [ms.Founder(length=length)])\n"
        "        .build()\n"
        "    )\n",
        encoding="utf-8",
    )
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _job(
    *,
    job_id: str,
    model_sha256: str,
    output: str,
    checkpoint_every: int = 0,
) -> dict[str, Any]:
    return {
        "id": job_id,
        "model": {"path": "model.py", "sha256": model_sha256},
        "backend": "cpu",
        "device_index": 0,
        "seed": 42,
        "parameters": {"length": 3.5},
        "stopping": {"maximum_steps": 100, "dt": 0.25, "cell_count": 1},
        "checkpoint_every": checkpoint_every,
        "output": output,
    }


def _write_manifest(path: Path, jobs: list[dict[str, Any]]) -> None:
    path.write_text(
        json.dumps(
            {
                "format": RUN_MANIFEST_FORMAT,
                "version": RUN_MANIFEST_VERSION,
                "jobs": jobs,
            },
            indent=2,
            sort_keys=True,
        )
        + "\n",
        encoding="utf-8",
    )


def _invalid_backend(job: dict[str, Any]) -> None:
    job["backend"] = "opencl"


def _negative_dt(job: dict[str, Any]) -> None:
    cast(dict[str, Any], job["stopping"])["dt"] = -0.1


def _zero_cell_count(job: dict[str, Any]) -> None:
    cast(dict[str, Any], job["stopping"])["cell_count"] = 0


def _invalid_id(job: dict[str, Any]) -> None:
    job["id"] = "spaces are not allowed"


def test_manifest_parsing_is_data_only_and_cli_executes_one_named_job(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    model = tmp_path / "model.py"
    marker = tmp_path / "executed.txt"
    model_digest = _write_model(model, side_effect=marker)
    manifest_path = tmp_path / "experiment.runs.json"
    _write_manifest(
        manifest_path,
        [
            _job(job_id="replicate-001", model_sha256=model_digest, output="runs/001.json"),
            _job(job_id="replicate-002", model_sha256=model_digest, output="runs/002.json"),
        ],
    )

    manifest = load_run_manifest(manifest_path)

    assert not marker.exists()
    assert manifest.source == manifest_path.resolve()
    assert manifest.sha256 == hashlib.sha256(manifest_path.read_bytes()).hexdigest()
    assert [job.id for job in manifest.jobs] == ["replicate-001", "replicate-002"]
    first = manifest.job("replicate-001")
    assert first.model == model.resolve()
    assert first.output == (tmp_path / "runs/001.json").resolve()
    assert first.maximum_steps == 100
    assert first.stop_cell_count == 1

    status = main(
        [
            "run-manifest",
            str(manifest_path),
            "--job",
            "replicate-001",
            "--quiet",
        ]
    )

    assert status == 0
    assert marker.read_text() == "executed"
    assert not (tmp_path / "runs/002.json").exists()
    output = tmp_path / "runs/001.json"
    bundle = load_checkpoint_bundle(output)
    experiment = cast(dict[str, Any], bundle.provenance["experiment"])
    assert experiment == {
        "job_id": "replicate-001",
        "manifest": {
            "path": str(manifest_path.resolve()),
            "sha256": hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
        },
    }
    run = cast(dict[str, Any], bundle.provenance["run"])
    assert run["completed_steps"] == 0
    assert run["stop_reason"] == "cell_count"
    assert "steps=0" in capsys.readouterr().out


def test_model_digest_is_checked_before_execution(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    model = tmp_path / "model.py"
    marker = tmp_path / "must-not-exist.txt"
    _write_model(model, side_effect=marker)
    manifest_path = tmp_path / "bad-digest.json"
    _write_manifest(
        manifest_path,
        [_job(job_id="bad-digest", model_sha256="0" * 64, output="output.json")],
    )

    assert (
        main(
            [
                "run-manifest",
                str(manifest_path),
                "--job",
                "bad-digest",
                "--quiet",
            ]
        )
        == 2
    )
    assert "digest does not match manifest" in capsys.readouterr().err
    assert not marker.exists()
    assert not (tmp_path / "output.json").exists()


def test_manifest_job_runs_to_its_step_limit_and_reports_progress(
    tmp_path: Path, capfd: pytest.CaptureFixture[str]
) -> None:
    digest = _write_model(tmp_path / "model.py")
    job = _job(job_id="limited", model_sha256=digest, output="limited.json", checkpoint_every=2)
    cast(dict[str, Any], job["stopping"])["maximum_steps"] = 4
    cast(dict[str, Any], job["stopping"])["cell_count"] = None
    manifest_path = tmp_path / "limited-runs.json"
    _write_manifest(manifest_path, [job])
    manifest = load_run_manifest(manifest_path)

    capfd.readouterr()
    report = execute_run_job(manifest, "limited", report_every=3)
    assert capfd.readouterr().err.splitlines() == [
        "step 3/4 time=0.75 cells=1",
        "step 4/4 time=1 cells=1",
    ]
    output = tmp_path / "limited.json"
    assert report.output == output.resolve()
    assert report.completed_steps == 4
    assert report.stop_reason == StopReason.STEP_LIMIT
    assert [path.name for path in report.periodic_checkpoints] == [
        "limited.step-00000002.json",
        "limited.step-00000004.json",
    ]
    bundle = load_checkpoint_bundle(output)
    controller = cast(dict[str, Any], bundle.controller)
    assert controller["kind"] == MODEL_CONTROLLER_KIND
    assert controller["completed_steps"] == 4
    assert controller["definition"]["spec"]["seed"] == "42"
    assert bundle.provenance["model"] == {
        "path": str((tmp_path / "model.py").resolve()),
        "sha256": digest,
        "seed": 42,
        "parameters": {"length": 3.5},
    }
    assert bundle.simulation.cell(1).length > 3.5

    with pytest.raises(RuntimeError, match="output already exists"):
        execute_run_job(manifest, "limited")
    assert execute_run_job(manifest, "limited", overwrite=True).completed_steps == 4
    with pytest.raises(RunManifestError, match="no job 'absent'"):
        execute_run_job(manifest, "absent")
    assert main(["run-manifest", str(manifest_path), "--job", "limited", "--quiet"]) == 2
    assert "output already exists" in capfd.readouterr().err


def test_manifest_rejects_duplicate_ids_and_output_collisions(tmp_path: Path) -> None:
    digest = _write_model(tmp_path / "model.py")
    manifest_path = tmp_path / "invalid.json"
    duplicate = _job(job_id="same", model_sha256=digest, output="first.json")
    _write_manifest(manifest_path, [duplicate, {**duplicate, "output": "second.json"}])
    with pytest.raises(RunManifestError, match="IDs must be unique"):
        load_run_manifest(manifest_path)

    first = _job(
        job_id="first",
        model_sha256=digest,
        output="runs/colony.json",
        checkpoint_every=2,
    )
    second = _job(
        job_id="second",
        model_sha256=digest,
        output="runs/colony",
        checkpoint_every=3,
    )
    _write_manifest(manifest_path, [first, second])
    with pytest.raises(RunManifestError, match="colliding periodic outputs"):
        load_run_manifest(manifest_path)

    second["checkpoint_every"] = 0
    second["output"] = "runs/colony.step-00000002.json"
    _write_manifest(manifest_path, [first, second])
    with pytest.raises(RunManifestError, match="colliding final/periodic outputs"):
        load_run_manifest(manifest_path)

    first["output"] = "runs/colony.json"
    second["output"] = "runs/colony.step-00000002.json"
    _write_manifest(manifest_path, [first, second])
    with pytest.raises(RunManifestError, match="colliding final/periodic outputs"):
        load_run_manifest(manifest_path)


@pytest.mark.parametrize(
    ("mutation", "message"),
    [
        (_invalid_backend, "unknown backend"),
        (_negative_dt, "non-negative"),
        (_zero_cell_count, "outside"),
        (_invalid_id, "ASCII letters"),
    ],
)
def test_manifest_rejects_invalid_job_fields(
    tmp_path: Path,
    mutation: Callable[[dict[str, Any]], None],
    message: str,
) -> None:
    digest = _write_model(tmp_path / "model.py")
    job = _job(job_id="valid", model_sha256=digest, output="output.json")
    mutation(job)
    path = tmp_path / "invalid.json"
    _write_manifest(path, [job])

    with pytest.raises(RunManifestError, match=message):
        load_run_manifest(path)


def test_manifest_rejects_duplicate_keys_and_nonfinite_parameters(tmp_path: Path) -> None:
    path = tmp_path / "invalid.json"
    path.write_text('{"format":"first","format":"second"}')
    with pytest.raises(RunManifestError, match="duplicate key"):
        load_run_manifest(path)

    digest = _write_model(tmp_path / "model.py")
    job = _job(job_id="nonfinite", model_sha256=digest, output="output.json")
    job["parameters"] = {"rate": float("inf")}
    _write_manifest(path, [job])
    with pytest.raises(RunManifestError, match="non-finite"):
        load_run_manifest(path)
