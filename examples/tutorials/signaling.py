"""Grid-signaling teaching models.

The ``scenario`` parameter selects ``single_gene``, ``communication``, or
``mutualism``.
"""

from __future__ import annotations

from collections.abc import Mapping

import microsimulator as ms
from microsimulator.checkpoint import JSONValue

_SCENARIOS = frozenset({"single_gene", "communication", "mutualism"})
# A cell exchanges a chemical with the lattice site it sits in. The amount
# that crosses its membrane changes the cell's concentration as it would
# change the concentration of one site, whose volume this is.
SITE_VOLUME = 64.0
SPACING = (4.0, 4.0, 4.0)
DIFFUSION = 10.0


def _scenario(parameters: Mapping[str, JSONValue]) -> str:
    value = parameters.get("scenario", "single_gene")
    if not isinstance(value, str) or value not in _SCENARIOS:
        raise ValueError(f"scenario must be one of {sorted(_SCENARIOS)}")
    return value


def _strain(name: str, division: tuple[float, float]) -> ms.Strain:
    return ms.Strain(name).with_radius(0.5).divides_at(ms.uniform(*division), ms.Jitter.XY)


def _transport(environment: ms.Environment) -> ms.Environment:
    solver = ms.SignalSolveParameters()
    solver.absolute_tolerance = 1.0e-12
    return environment.integrating(ms.SignalIntegrationKind.CRANK_NICOLSON).solving(solver)


def _channel(lattice: ms.Lattice) -> ms.Chamber:
    """Two walls along x, thirty-two apart, that keep a colony in a strip."""

    planes: list[ms.PlaneConstraintInit] = []
    for y, normal_y in ((-16.0, 1.0), (16.0, -1.0)):
        plane = ms.PlaneConstraintInit()
        plane.point = ms.Vec3(0.0, y, 0.0)
        plane.inward_normal = ms.Vec3(0.0, normal_y, 0.0)
        plane.coefficient = 1.0
        planes.append(plane)
    return ms.Chamber(planes=planes, lattice=lattice)


def _strip(builder: ms.ModelBuilder, scenario: str) -> None:
    """One signal that crosses the membrane of every cell in a walled strip."""

    signal = ms.Signal("signal")
    inside = ms.Species("signal inside")
    # The amount entering a cell per unit time, across its whole surface. It
    # is negative for a cell that holds more of the signal than the medium.
    uptake = 0.1 * (signal - inside) * ms.cell.surface_area
    # Site centers reach one site past each wall at y = -16 and y = 16, so
    # that a cell pressed against a wall still lies between two rows of sites.
    lattice = ms.Lattice(origin=(-128.0, -18.0, -8.0), shape=(64, 10, 12), spacing=SPACING)
    builder.inside(_transport(_channel(lattice).carrying(signal, ms.Medium(diffusion=DIFFUSION))))

    if scenario == "single_gene":
        # Every cell makes the signal and loses it to the medium.
        cell = (
            _strain("cell", (2.5, 3.0))
            .grows(2.0)
            .expresses(inside, 1.0 + uptake / SITE_VOLUME)
            .consumes(signal, uptake)
        )
        builder.inoculate(cell, [ms.Founder(length=3.5)])
        return

    # Senders make the signal; receivers take it up from the medium and answer
    # it with a reporter, half on where the signal inside them is 0.007.
    marker = ms.Species("sender marker")
    reporter = ms.Species("reporter")
    sender = (
        _strain("sender", (2.5, 3.0))
        .grows(2.0)
        .expresses(inside, 1.0 + uptake / SITE_VOLUME)
        .expresses(marker, 1.0)
        .consumes(signal, uptake)
    )
    receiver = (
        _strain("receiver", (2.5, 3.0))
        .grows(2.0)
        .expresses(inside, uptake / SITE_VOLUME)
        .expresses(reporter, inside * inside / (5.0e-5 + inside * inside))
        .consumes(signal, uptake)
    )
    builder.inoculate(sender, [ms.Founder(position=(-10.0, 0.0, 0.0), length=3.5)])
    builder.inoculate(receiver, [ms.Founder(position=(10.0, 0.0, 0.0), length=3.5)])


def _mutualism(builder: ms.ModelBuilder) -> None:
    """Two strains, each of which grows on what the other makes."""

    alpha = ms.Signal("alpha")
    beta = ms.Signal("beta")
    alpha_inside = ms.Species("alpha inside")
    beta_inside = ms.Species("beta inside")
    alpha_uptake = (alpha - alpha_inside) * ms.cell.surface_area
    beta_uptake = (beta - beta_inside) * ms.cell.surface_area
    lattice = ms.Lattice(origin=(-160.0, -160.0, -16.0), shape=(80, 80, 8), spacing=SPACING)
    builder.inside(
        _transport(
            ms.Chamber(lattice=lattice)
            .carrying(alpha, ms.Medium(diffusion=DIFFUSION))
            .carrying(beta, ms.Medium(diffusion=DIFFUSION))
        )
    )

    def growth(partner: ms.Species) -> ms.Expr:
        # A tenth of the full rate without the partner's product, and half of
        # the rest where its concentration in the cell is 0.1.
        return 0.1 + 0.9 * partner / (0.1 + partner)

    alpha_maker = (
        _strain("alpha maker", (3.5, 4.0))
        .grows(growth(beta_inside))
        .expresses(alpha_inside, 1.0 + alpha_uptake / SITE_VOLUME)
        .expresses(beta_inside, beta_uptake / SITE_VOLUME)
        .consumes(alpha, alpha_uptake)
        .consumes(beta, beta_uptake)
    )
    beta_maker = (
        _strain("beta maker", (3.5, 4.0))
        .grows(growth(alpha_inside))
        .expresses(alpha_inside, alpha_uptake / SITE_VOLUME)
        .expresses(beta_inside, 1.0 + beta_uptake / SITE_VOLUME)
        .consumes(alpha, alpha_uptake)
        .consumes(beta, beta_uptake)
    )
    builder.inoculate(alpha_maker, [ms.Founder(position=(-3.0, 0.0, 0.0), length=3.5)])
    builder.inoculate(beta_maker, [ms.Founder(position=(3.0, 0.0, 0.0), length=3.5)])


def build(context: ms.ModelContext) -> ms.Model:
    scenario = _scenario(context.parameters)
    builder = (
        ms.Model.builder(f"signaling {scenario}")
        .on(context.on)
        .seed(context.seed)
        .reserving(10_000)
    )
    if scenario == "mutualism":
        _mutualism(builder)
    else:
        _strip(builder, scenario)
    return builder.build()
