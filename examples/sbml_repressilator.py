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

import microsimulator as ms
from microsimulator.checkpoint import JSONValue

SBML_PATH = Path(__file__).with_suffix(".xml")
GROWTH_RATE = 0.6


def _partition_noise(parameters: Mapping[str, JSONValue]) -> float:
    value = parameters.get("partition_noise", 0.1)
    if not isinstance(value, int | float) or isinstance(value, bool) or not math.isfinite(value):
        raise ValueError("parameter 'partition_noise' must be finite")
    if not 0.0 <= value < 1.0:
        raise ValueError("parameter 'partition_noise' must be at least 0 and below 1")
    return float(value)


def build(context: ms.ModelContext) -> ms.Model:
    noise = _partition_noise(context.parameters)
    # The model's checkpoints hold the compiled rates and the species names,
    # so a resumed run does not read the SBML file.
    rates = ms.load_sbml(SBML_PATH)
    cell = (
        rates.apply(ms.Strain("repressilator"))
        .grows(GROWTH_RATE)
        .divides_at(ms.uniform(3.0, 3.5), ms.Jitter.XY)
        .inheriting(list(rates.species), ms.noisy(1.0 - noise, 1.0 + noise))
    )
    return (
        ms.Model.builder("sbml repressilator")
        .on(context.on)
        .seed(context.seed)
        .inoculate(cell, [ms.Founder(length=3.0)])
        .reserving(100_000)
        .build()
    )
