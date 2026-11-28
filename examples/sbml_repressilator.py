"""A growing colony whose cells run a repressilator defined in an SBML file.

The reaction network, its parameters, and the initial levels come from
``sbml_repressilator.xml`` beside this file. Each cell carries its own LacI,
TetR, and cI levels, and each protein represses the next one's production, so
the levels cycle. Growth dilutes them, and each daughter inherits its
parent's levels scaled by a small random factor, which lets lineages drift
out of phase. Set the spread of that factor with the ``partition_noise``
model parameter.

Requires the optional SBML dependency: ``microsimulator[sbml]``.
"""

from __future__ import annotations

import math
from collections.abc import Mapping
from pathlib import Path

from microsimulator import (
    CellInit,
    CellUpdate,
    ControllerStep,
    DivisionCallback,
    DivisionEvent,
    MechanicsConfig,
    ModelContext,
    NativeController,
    StepPlan,
    UniformLengthDivision,
    load_sbml,
)
from microsimulator.checkpoint import CheckpointBundle, JSONValue

MODEL_ID = "examples.sbml-repressilator"
MODEL_VERSION = 1
SBML_PATH = Path(__file__).with_suffix(".xml")
GROWTH_RATE = 0.6
DIVISION = UniformLengthDivision(3.0, 3.5, jitter_z=False)


def _partition_noise(parameters: Mapping[str, JSONValue]) -> float:
    value = parameters.get("partition_noise", 0.1)
    if not isinstance(value, int | float) or isinstance(value, bool) or not math.isfinite(value):
        raise ValueError("parameter 'partition_noise' must be finite")
    if not 0.0 <= value < 1.0:
        raise ValueError("parameter 'partition_noise' must be at least 0 and below 1")
    return float(value)


def _regulate(step: ControllerStep) -> StepPlan:
    return StepPlan(
        updates=tuple(CellUpdate(cell.id, growth_rate=GROWTH_RATE) for cell in step.cells),
        divisions=DIVISION.requests(step),
    )


def _on_division(noise: float) -> DivisionCallback:
    def on_division(step: ControllerStep, event: DivisionEvent) -> None:
        DIVISION.on_division(step, event)
        for daughter in (event.first, event.second):
            share = step.rng.uniform(1.0 - noise, 1.0 + noise)
            step.simulation.set_species(daughter.id, [share * level for level in daughter.species])

    return on_division


def build(context: ModelContext) -> NativeController:
    noise = _partition_noise(context.parameters)
    rates = load_sbml(SBML_PATH)
    simulation = context.simulation(reserved_capacity=100_000, species_count=rates.species_count)
    simulation.set_species_rate_plan(rates.rate_plan)

    founder = CellInit()
    founder.length = 3.0
    founder.radius = 0.5
    founder.growth_rate = GROWTH_RATE
    founder.species = list(rates.initial_levels)

    state: dict[str, JSONValue] = {"partition_noise": noise}
    DIVISION.initialize_founders(simulation, state, context.rng, (founder,))
    return NativeController(
        simulation,
        model_id=MODEL_ID,
        model_version=MODEL_VERSION,
        rng=context.rng,
        regulate=_regulate,
        on_division=_on_division(noise),
        mechanics=MechanicsConfig(),
        state=state,
        channel_metadata=rates.channel_metadata,
    )


def resume(context: ModelContext, checkpoint: CheckpointBundle) -> NativeController:
    # The checkpoint holds the compiled rates and the labels, so a resumed
    # run does not read the SBML file.
    noise = _partition_noise(context.parameters)
    controller = NativeController.from_checkpoint(
        checkpoint,
        model_id=MODEL_ID,
        model_version=MODEL_VERSION,
        regulate=_regulate,
        on_division=_on_division(noise),
    )
    if controller.state.get("partition_noise") != noise:
        raise ValueError("checkpoint partition_noise does not match model parameters")
    return controller
