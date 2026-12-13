"""SimBOL's six BioBrick circuit examples.

Choose ``bba_0001`` through ``bba_0005`` or ``bba_i5200`` with the
``circuit`` model parameter.  Circuit 3 also accepts ``precursor_concentration``;
circuits 2, 4, and 5 accept ``inducer_concentration``.
"""

from __future__ import annotations

import math
from collections.abc import Mapping

import microsimulator as ms
from microsimulator.checkpoint import JSONValue

_CIRCUITS = frozenset({"bba_0001", "bba_0002", "bba_0003", "bba_0004", "bba_0005", "bba_i5200"})


def _circuit(parameters: Mapping[str, JSONValue]) -> str:
    value = parameters.get("circuit", "bba_0001")
    if not isinstance(value, str) or value not in _CIRCUITS:
        raise ValueError(f"circuit must be one of {sorted(_CIRCUITS)}")
    return value


def _number(parameters: Mapping[str, JSONValue], name: str, default: float) -> float:
    value = parameters.get(name, default)
    if (
        not isinstance(value, int | float)
        or isinstance(value, bool)
        or not math.isfinite(value)
        or value < 0.0
    ):
        raise ValueError(f"{name} must be a finite non-negative number")
    return float(value)


def _repression(repressor: ms.Expr | ms.Species) -> ms.Expr:
    """The fraction of a promoter's full rate that a repressor leaves it."""

    return 16.0 / (16.0 + repressor**4.0)


def _activity_fraction(inducer: float) -> float:
    """The fraction of a repressor that an inducer leaves active."""

    return 16.0 / (16.0 + inducer**4.0)


def _levels(strain: ms.Strain, levels: Mapping[ms.Species, float]) -> ms.Strain:
    for species, level in levels.items():
        strain.starting_with(species, level)
    return strain


def _express(strain: ms.Strain, circuit: str, parameters: Mapping[str, JSONValue]) -> ms.Strain:
    """Adds one of the circuits that needs no signal to a strain."""

    gfp = ms.Species("GFP")
    rfp = ms.Species("RFP")
    tetr = ms.Species("TetR")
    laci = ms.Species("LacI")
    ci = ms.Species("cI")

    if circuit == "bba_0001":
        return _levels(strain, {gfp: 1.0}).expresses(gfp, 1.0 - 0.05 * gfp)

    if circuit == "bba_0002":
        active_tetr = tetr * _activity_fraction(_number(parameters, "inducer_concentration", 0.0))
        return (
            _levels(strain, {rfp: 2.0, tetr: 1.0})
            .expresses(rfp, _repression(active_tetr) - 0.05 * rfp)
            .expresses(tetr, 1.0 - 0.05 * tetr)
        )

    if circuit == "bba_0004":
        active_laci = laci * _activity_fraction(_number(parameters, "inducer_concentration", 1.0))
        return (
            _levels(strain, {laci: 0.0, gfp: 0.0})
            .expresses(laci, 2.0 - 0.1 * laci)
            .expresses(gfp, 2.0 * _repression(active_laci) - 0.1 * gfp)
        )

    if circuit == "bba_0005":
        active_tetr = tetr * _activity_fraction(_number(parameters, "inducer_concentration", 1.0))
        # One promoter, repressed by both cI and LacI, drives GFP and LacI.
        k909012 = _repression(ci) * _repression(laci)
        return (
            _levels(strain, {tetr: 1.0, gfp: 0.0, ci: 0.0, laci: 0.0})
            .expresses(tetr, 2.0 - 0.1 * tetr)
            .expresses(gfp, 2.0 * k909012 - 0.1 * gfp)
            .expresses(ci, 2.0 * _repression(active_tetr) - 0.1 * ci)
            .expresses(laci, 2.0 * k909012 - 0.1 * laci)
        )

    return (
        _levels(strain, {ci: 1.0, gfp: 0.0, laci: 0.0, tetr: 0.0})
        .expresses(ci, 2.0 * _repression(tetr) - 0.1 * ci)
        .expresses(gfp, 2.0 * _repression(laci) - 0.1 * gfp)
        .expresses(laci, 2.0 * _repression(ci) - 0.1 * laci)
        .expresses(tetr, 2.0 * _repression(laci) - 0.1 * tetr)
    )


def _signal(strain: ms.Strain, parameters: Mapping[str, JSONValue]) -> ms.Environment:
    """Adds circuit 3 to a strain, and returns the medium its signal crosses."""

    precursor = _number(parameters, "precursor_concentration", 5.0)
    luxr = ms.Species("LuxR")
    gfp = ms.Species("GFP")
    luxi = ms.Species("LuxI")
    complex_pool = ms.Species("complex")
    ahl = ms.Signal("AHL")

    signal_fourth = ahl**4.0
    activation = signal_fourth / (16.0 + signal_fourth)
    # The amount leaving a cell per unit time, across its whole surface.
    release = 0.1 * (complex_pool - ahl) * ms.cell.surface_area
    synthesis = 0.1 * (luxr + luxi) * precursor
    (
        _levels(strain, {luxr: 0.0, gfp: 0.0, luxi: 0.0, complex_pool: 0.0})
        .expresses(luxr, 2.0 - 0.1 * luxr)
        .expresses(gfp, 2.0 * activation - 0.1 * gfp)
        .expresses(luxi, 2.0 - 0.1 * luxi)
        .expresses(complex_pool, synthesis - 0.1 * complex_pool - release / ms.cell.volume)
        .secretes(ahl, release)
    )

    solver = ms.SignalSolveParameters()
    solver.absolute_tolerance = 1.0e-12
    lattice = ms.Lattice(origin=(-40.0, -40.0, -1.0), shape=(80, 80, 3), spacing=(1.0, 1.0, 1.0))
    return (
        ms.Chamber(lattice=lattice)
        .carrying(ahl, ms.Medium(diffusion=0.01))
        .integrating(ms.SignalIntegrationKind.CRANK_NICOLSON)
        .solving(solver)
    )


def build(context: ms.ModelContext) -> ms.Model:
    circuit = _circuit(context.parameters)
    # Every cell divides at very nearly the same length, so the colony's
    # divisions stay in step.
    strain = (
        ms.Strain("cell")
        .with_radius(0.5)
        .grows(1.0)
        .divides_at(ms.uniform(3.5, 3.505), ms.Jitter.XY)
    )
    builder = (
        ms.Model.builder(f"simbol {circuit}").on(context.on).seed(context.seed).reserving(10_000)
    )
    if circuit == "bba_0003":
        builder.inside(_signal(strain, context.parameters))
    else:
        _express(strain, circuit, context.parameters)
    return builder.inoculate(strain, [ms.Founder(length=3.0)]).build()
