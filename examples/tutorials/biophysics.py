"""Biophysics and simple-growth teaching models.

Select a lesson with ``--parameter scenario='"basics"'``.  The supported
scenarios are ``basics``, ``two_types``, ``short_cells``, ``competition``,
and ``box``.
"""

from __future__ import annotations

from collections.abc import Mapping

import microsimulator as ms
from microsimulator.checkpoint import JSONValue

_SCENARIOS = frozenset({"basics", "two_types", "short_cells", "competition", "box"})
CELL_RADIUS = 0.5
GAP = 1.25
# The competing types of the ``competition`` scenario: the range each divides
# in and its elongation rate. Short cells grow fast and long cells slowly.
_COMPETITORS = (((1.0, 1.5), 2.0), ((2.0, 2.5), 1.1), ((3.5, 4.0), 0.8))


def _scenario(parameters: Mapping[str, JSONValue]) -> str:
    value = parameters.get("scenario", "basics")
    if not isinstance(value, str) or value not in _SCENARIOS:
        raise ValueError(f"scenario must be one of {sorted(_SCENARIOS)}")
    return value


def _strain(
    name: str, growth_rate: float, division: tuple[float, float], jitter: ms.Jitter
) -> ms.Strain:
    return (
        ms.Strain(name)
        .with_radius(CELL_RADIUS)
        .grows(growth_rate)
        .divides_at(ms.uniform(*division), jitter)
    )


def _monolayer(builder: ms.ModelBuilder) -> None:
    # The gap leaves room to tilt, but no room for a second layer.
    planes = [
        ms.PlaneConstraintInit(point=(0, 0, 0), inward_normal=(0, 0, 1)),
        ms.PlaneConstraintInit(point=(0, 0, GAP), inward_normal=(0, 0, -1)),
    ]
    # Illustrative viscosity (Pa s) and axial stall load (pN).
    builder.inside(ms.Chamber(planes=planes).with_fluid(ms.Fluid(viscosity=0.1)))
    builder.mechanics(ms.Mechanics(load=ms.linear_load(2.0)))


def _open_box() -> ms.Chamber:
    """A floor at z = 0 and four walls twenty apart, open above."""

    planes: list[ms.PlaneConstraintInit] = []
    for point, normal in (
        ((0.0, 0.0, 0.0), (0.0, 0.0, 1.0)),
        ((10.0, 0.0, 0.0), (-1.0, 0.0, 0.0)),
        ((-10.0, 0.0, 0.0), (1.0, 0.0, 0.0)),
        ((0.0, 10.0, 0.0), (0.0, -1.0, 0.0)),
        ((0.0, -10.0, 0.0), (0.0, 1.0, 0.0)),
    ):
        plane = ms.PlaneConstraintInit()
        plane.point = ms.Vec3(*point)
        plane.inward_normal = ms.Vec3(*normal)
        plane.coefficient = 1.0
        planes.append(plane)
    return ms.Chamber(planes=planes)


def build(context: ms.ModelContext) -> ms.Model:
    scenario = _scenario(context.parameters)
    builder = (
        ms.Model.builder(f"biophysics {scenario}")
        .on(context.on)
        .seed(context.seed)
        .reserving(10_000)
    )

    if scenario == "two_types":
        _monolayer(builder)
        # Two types that differ only in name, started twenty apart.
        for index, x in enumerate((-10.0, 10.0)):
            strain = _strain(f"type {index}", 2.0, (2.5, 3.0), ms.Jitter.XY)
            founder = ms.Founder(position=(x, 0.0, GAP / 2), length=3.5)
            builder.inoculate(strain, [founder])
    elif scenario == "competition":
        for index, x in enumerate((0.0, 6.0, -6.0)):
            division, growth_rate = _COMPETITORS[index]
            strain = _strain(f"type {index}", growth_rate, division, ms.Jitter.XY)
            builder.inoculate(strain, [ms.Founder(position=(x, 0.0, 0.0), length=2.0)])
    elif scenario == "short_cells":
        # Cells that divide this short are nearly spheres, so their axes turn
        # in all three directions.
        strain = _strain("cell", 2.0, (1.0, 1.5), ms.Jitter.XYZ)
        builder.inoculate(strain, [ms.Founder(length=3.5)])
    elif scenario == "box":
        # The founder rests on the floor, and the colony piles up inside the
        # walls once it has covered it.
        strain = _strain("cell", 1.0, (3.0, 3.5), ms.Jitter.XYZ)
        builder.inside(_open_box())
        builder.inoculate(strain, [ms.Founder(position=(0.0, 0.0, 0.5), length=3.5)])
    else:
        strain = _strain("cell", 1.0, (3.5, 4.0), ms.Jitter.XY)
        _monolayer(builder)
        builder.inoculate(strain, [ms.Founder(position=(0.0, 0.0, GAP / 2), length=3.5)])
    return builder.build()
