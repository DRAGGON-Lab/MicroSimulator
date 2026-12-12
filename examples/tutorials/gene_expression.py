"""Intracellular-dynamics teaching models.

Select ``constitutive``, ``unit_rate_constitutive``, ``dilution``,
``derepression``, or ``oscillator`` with the JSON-valued ``scenario`` model
parameter.
"""

from __future__ import annotations

from collections.abc import Mapping

import microsimulator as ms
from microsimulator.checkpoint import JSONValue

_SCENARIOS = frozenset(
    {"constitutive", "unit_rate_constitutive", "dilution", "derepression", "oscillator"}
)


def _scenario(parameters: Mapping[str, JSONValue]) -> str:
    value = parameters.get("scenario", "constitutive")
    if not isinstance(value, str) or value not in _SCENARIOS:
        raise ValueError(f"scenario must be one of {sorted(_SCENARIOS)}")
    return value


def _growth_rate(scenario: str) -> float:
    return 0.6 if scenario == "oscillator" else 1.0 if scenario == "constitutive" else 2.0


def _division(scenario: str) -> ms.Distribution:
    if scenario in {"constitutive", "oscillator"}:
        return ms.uniform(2.25, 4.25)
    return ms.uniform(1.75, 3.75)


def _circuit(strain: ms.Strain, scenario: str) -> ms.Strain:
    """Adds the scenario's species to a strain. Growth dilutes each of them."""

    if scenario == "constitutive":
        return strain.expresses(ms.Species("protein"), 2.0)
    if scenario == "unit_rate_constitutive":
        return strain.expresses(ms.Species("protein"), 1.0)
    if scenario == "dilution":
        # Nothing makes the protein, so growth alone thins what the founder holds.
        return strain.starting_with(ms.Species("protein"), 10.0)
    if scenario == "derepression":
        # The repressor is not made either, and the reporter switches on as
        # growth dilutes it away.
        repressor = ms.Species("repressor")
        reporter = ms.Species("reporter")
        return strain.starting_with(repressor, 10.0).expresses(
            reporter, 4.0 / (4.0 + repressor * repressor)
        )

    activator = ms.Species("activator")
    inhibitor = ms.Species("inhibitor")
    activator_squared = activator * activator
    activator_rate = (
        2.0 * (1.0 + activator_squared) / (1.0 + activator_squared + inhibitor * inhibitor)
        - activator
    )
    inhibitor_rate = 2.0 * (1.0 + activator_squared) / (1.0 + activator_squared) - inhibitor
    return strain.expresses(activator, activator_rate).expresses(inhibitor, inhibitor_rate)


def build(context: ms.ModelContext) -> ms.Model:
    scenario = _scenario(context.parameters)
    strain = (
        ms.Strain("cell")
        .with_radius(0.5)
        .grows(_growth_rate(scenario))
        .divides_at(_division(scenario), ms.Jitter.XY)
    )
    return (
        ms.Model.builder(f"gene expression {scenario}")
        .on(context.on)
        .seed(context.seed)
        .inoculate(_circuit(strain, scenario), [ms.Founder(length=3.5)])
        .reserving(100_000)
        .build()
    )
