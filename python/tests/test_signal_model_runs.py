"""Multi-step runs of every model that integrates signals implicitly.

An implicit signal step can fail long after a model starts: the solver's
convergence threshold is compared against a residual whose floor rises with
the magnitude of the field, so a model that converges from a near-empty grid
can stop converging once its signals have grown. One step proves nothing about
that. These runs advance each implicit model far enough for its field to
develop, and require every step to converge and commit.
"""

from __future__ import annotations

from pathlib import Path

import pytest
from microsimulator import BackendKind, ModelContext, build_model
from microsimulator.checkpoint import JSONValue

_ROOT = Path(__file__).resolve().parents[2]

# One case per model that solves its signals implicitly, with the time step
# its documentation recommends.
_IMPLICIT_MODELS: tuple[tuple[str, dict[str, JSONValue], float], ...] = (
    ("examples/tutorials/signaling.py", {"scenario": "communication"}, 0.02),
    ("examples/tutorials/simbol_circuits.py", {"circuit": "bba_0003"}, 0.02),
    ("examples/microfluidic_trap.py", {}, 0.02),
    ("examples/tutorials/danino_clock.py", {}, 0.005),
    ("examples/tutorials/pillar_channel.py", {}, 0.01),
    ("examples/tutorials/biopixel_trap.py", {}, 0.02),
)

_STEPS = 200


@pytest.mark.parametrize(("filename", "parameters", "dt"), _IMPLICIT_MODELS)
def test_implicit_models_converge_over_a_long_run(
    filename: str, parameters: dict[str, JSONValue], dt: float
) -> None:
    model, _ = build_model(
        _ROOT / filename,
        ModelContext(BackendKind.CPU, 0, seed=17, parameters=parameters),
    )
    assert model.signal_names

    for step in range(_STEPS):
        model.step(dt)
        report = model.last_step.signals
        assert report is not None, f"step {step} reported no signal solve"
        assert report.converged, f"step {step} committed an unconverged field"

    # The engine rejects a non-finite or negative field, so reaching here means
    # every step committed a valid one.
    assert model.cell_count > 0
