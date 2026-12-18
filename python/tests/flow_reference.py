"""Exact and tabulated reference solutions for validating flow solves.

These are the analytic answers the flow solvers are measured against, kept in
one place so a benchmark run and a test suite check the same physics. They
also give a model author a way to validate a device grid: build the reference
geometry with `duct_grid`, solve it, and compare.

References:
- Plane Poiseuille and rectangular duct series: F. M. White, "Viscous Fluid
  Flow" (3rd ed., ch. 3); the duct peak-to-mean ratio is tabulated in R. K.
  Shah and A. L. London, "Laminar Flow Forced Convection in Ducts" (1978).
- Two-layer Brinkman channel: the exact solution of the Brinkman equation
  (H. C. Brinkman, Appl. Sci. Res. A1, 1949) matched in value and slope across
  the fluid-porous interface.
- Hele-Shaw closure: depth-averaged Stokes flow in a thin gap obeys Darcy's
  law with mobility proportional to the squared gap height (H. S. Hele-Shaw,
  1898).
- Flow started from rest between plates, and flow under a pressure drop that
  swings (J. R. Womersley, J. Physiol. 127, 1955): the series and the complex
  solution of the unsteady Stokes equation between plates.
- Lid-driven cavity: O. Botella and R. Peyret, Computers & Fluids 27, 421
  (1998).
- Round pipe: the Hagen-Poiseuille law, as in White, ch. 3.
"""

from __future__ import annotations

import math

import numpy as np
from microsimulator import (
    FlowPort,
    FlowPortKind,
    GridBoundaryKind,
    GridFace,
    GridFacePatch,
    GridShape,
    ResolvedPortFlowParameters,
    ResolvedPortFlowResult,
    SignalGridSpec,
    Simulation,
    Vec3,
)
from numpy.typing import NDArray

_Profile = NDArray[np.float64]

SQUARE_DUCT_PEAK_TO_MEAN = 2.0962
"""Peak-to-mean axial velocity of fully developed flow in a square duct."""


def duct_grid(nx: int, ny: int, nz: int, spacing: tuple[float, float, float]) -> SignalGridSpec:
    """A duct grid flowing along y between fixed inlet and outlet boundaries."""

    shape = GridShape()
    shape.x, shape.y, shape.z = nx, ny, nz
    spec = SignalGridSpec()
    spec.signal_count = 1
    spec.shape = shape
    spec.spacing = Vec3(*spacing)
    spec.diffusion = [1.0]
    spec.advection = [Vec3()]
    for name in ("y_lower", "y_upper"):
        boundary = getattr(spec, name)
        boundary.kind = GridBoundaryKind.FIXED
        boundary.values = [0.0]
        setattr(spec, name, boundary)
    return spec


def site_index(spec: SignalGridSpec, x: int, y: int, z: int) -> int:
    """The flat site index of a lattice position in the grid's site order."""

    return (x * spec.shape.y + y) * spec.shape.z + z


def plane_poiseuille(positions: _Profile) -> _Profile:
    """The unit-mean parabolic profile across a channel of unit width."""

    return 6.0 * positions * (1.0 - positions)


def two_layer_brinkman(drag: float, positions: _Profile) -> _Profile:
    """The exact profile of a channel half open and half porous.

    A unit pressure gradient drives flow across a unit-width channel with
    no-slip walls at both edges. The lower half is open Stokes flow and the
    upper half carries Brinkman drag ``drag``, an inverse permeability. The
    two branches match in value and in slope at the interface, and the
    solution is unscaled: its amplitude is part of the reference.
    """

    if drag <= 0.0:
        raise ValueError("drag must be positive")
    root = math.sqrt(drag)
    matrix = np.array(
        [
            [0.0, math.cosh(root), math.sinh(root)],
            [0.5, -math.cosh(root * 0.5), -math.sinh(root * 0.5)],
            [1.0, -root * math.sinh(root * 0.5), -root * math.cosh(root * 0.5)],
        ]
    )
    rhs = np.array([-1.0 / drag, 1.0 / drag + 0.125, 0.5])
    linear, cosh_c, sinh_c = (float(value) for value in np.linalg.solve(matrix, rhs))
    profile: _Profile = np.where(
        positions < 0.5,
        -positions * positions / 2.0 + linear * positions,
        1.0 / drag + cosh_c * np.cosh(root * positions) + sinh_c * np.sinh(root * positions),
    )
    return profile


def centerline_value(profile: _Profile) -> float:
    """Interpolate a cell-centered symmetric profile to its center.

    Cell centers straddle the axis of a duct with an even cell count, so the
    largest sampled value understates the peak. The symmetric four-point
    combination ``(9 * inner - outer) / 8`` per axis recovers the center value
    exactly for a parabola and to fourth order for a smooth even profile.
    """

    result = profile
    for _ in range(profile.ndim):
        count = result.shape[0]
        if count < 4 or count % 2 != 0:
            raise ValueError("centerline interpolation needs at least four cells per axis")
        middle = count // 2
        inner = 0.5 * (result[middle - 1] + result[middle])
        outer = 0.5 * (result[middle - 2] + result[middle + 1])
        result = (9.0 * inner - outer) / 8.0
    return float(result)


def spheroid_drag(
    half_length: float, radius: float, viscosity: float
) -> tuple[float, float, float, float]:
    """The drag of a prolate spheroid in a fluid at rest.

    Returns the force per unit speed along the axis and across it, then the
    torque per unit angular speed about the axis and across it, from the
    resistance functions of Kim and Karrila, Microhydrodynamics (1991),
    section 3.3. A sphere has 6 pi viscosity radius and 8 pi viscosity
    radius cubed.
    """

    translate = 6.0 * math.pi * viscosity * half_length
    rotate = 8.0 * math.pi * viscosity * half_length**3
    square = 1.0 - (radius / half_length) ** 2
    if square < 1.0e-8:
        return translate, translate, rotate, rotate
    e = math.sqrt(square)
    span = math.log((1.0 + e) / (1.0 - e))
    lengthwise = (1.0 + square) * span - 2.0 * e
    along = (8.0 / 3.0) * e**3 / lengthwise
    across = (16.0 / 3.0) * e**3 / (2.0 * e + (3.0 * square - 1.0) * span)
    spin = (4.0 / 3.0) * e**3 * (1.0 - square) / (2.0 * e - (1.0 - square) * span)
    tumble = (4.0 / 3.0) * e**3 * (2.0 - square) / lengthwise
    return translate * along, translate * across, rotate * spin, rotate * tumble


# A sheet of nx by ny square sites of side h whose four sides a port may open.
def port_sheet(nx: int, ny: int, h: float) -> SignalGridSpec:
    spec = SignalGridSpec()
    shape = GridShape()
    shape.x, shape.y, shape.z = nx, ny, 1
    spec.shape, spec.signal_count = shape, 1
    spec.spacing = Vec3(h, h, h)
    spec.diffusion, spec.advection = [0.0], [Vec3()]
    for name in ("x_lower", "x_upper", "y_lower", "y_upper"):
        boundary = getattr(spec, name)
        boundary.kind = GridBoundaryKind.FIXED
        boundary.values = [0.0]
        setattr(spec, name, boundary)
    return spec


# The two ends of a channel along y, the lower held at `pressure` or carrying
# `speed`, and the upper held at zero.
def channel_ends(
    nx: int, *, pressure: float = 0.0, speed: float | None = None
) -> list[FlowPort]:
    across = GridFacePatch((0, 0), (nx, 1))
    inlet = (
        FlowPort(GridFace.Y_LOWER, across, FlowPortKind.PRESSURE, pressure)
        if speed is None
        else FlowPort(GridFace.Y_LOWER, across, FlowPortKind.SPEED, speed)
    )
    return [inlet, FlowPort(GridFace.Y_UPPER, across, FlowPortKind.PRESSURE, 0.0)]


# A grid whose solid sites are those `distance` is not positive at, and which
# states that distance from its walls or leaves them on the faces between
# sites.
def stated_walls(
    spec: SignalGridSpec, distance: _Profile, *, stated: bool = True
) -> SignalGridSpec:
    spec.obstacles = [int(value <= 0.0) for value in distance.ravel()]
    spec.wall_distance = [float(value) for value in distance.ravel()] if stated else []
    return spec


# A plane channel along y whose two walls fall between sites, with the
# distance from them and the volume it carries per unit pressure gradient at
# unit viscosity, H^3 / 12 for each unit of depth.
def offset_channel(n: int) -> tuple[SignalGridSpec, _Profile, float]:
    low, high = 0.137, 0.871
    spec = duct_grid(n, 6, 1, (1.0 / n, 0.25, 1.0))
    x = (np.arange(n) + 0.5) / n
    distance = np.minimum(x - low, high - x)[:, None, None] * np.ones((n, 6, 1))
    return spec, distance, (high - low) ** 3 / 12.0


# A round pipe along y off the grid's center, with the distance from its wall
# and the volume Hagen and Poiseuille give it per unit pressure gradient at
# unit viscosity, pi R^4 / 8.
def round_pipe(n: int) -> tuple[SignalGridSpec, _Profile, float]:
    radius, center_x, center_z = 0.41, 0.507, 0.492
    spec = duct_grid(n, 6, n, (1.0 / n, 0.25, 1.0 / n))
    x = (np.arange(n) + 0.5) / n
    reach = np.hypot(x[:, None] - center_x, x[None, :] - center_z)
    distance = (radius - reach)[:, None, :] * np.ones((n, 6, n))
    return spec, distance, math.pi * radius**4 / 8.0


# A round pillar off the center of a plane channel along y, twice as long as
# it is wide, with the distance from the pillar.
def round_pillar(n: int) -> tuple[SignalGridSpec, _Profile]:
    spec = duct_grid(n, 2 * n, 1, (1.0 / n, 1.0 / n, 1.0))
    x = (np.arange(n) + 0.5) / n
    y = (np.arange(2 * n) + 0.5) / n
    return spec, (np.hypot(x[:, None] - 0.5137, y[None, :] - 1.0211) - 0.2)[:, :, None]


# Resolved flow at unit mean speed through the whole lower y face, out of the
# whole upper face held at zero pressure.
def solve_along_y(simulation: Simulation, spec: SignalGridSpec) -> ResolvedPortFlowResult:
    across = GridFacePatch((0, 0), (spec.shape.x, spec.shape.z))
    ports = [
        FlowPort(GridFace.Y_LOWER, across, FlowPortKind.SPEED, 1.0),
        FlowPort(GridFace.Y_UPPER, across, FlowPortKind.PRESSURE, 0.0),
    ]
    parameters = ResolvedPortFlowParameters()
    parameters.viscosity = 1.0
    return simulation.solve_resolved_port_flow(spec, ports, [], parameters)


# The error, as a fraction, in the volume a duct along y carries per unit
# pressure gradient.
def conductance_error(
    simulation: Simulation, case: tuple[SignalGridSpec, _Profile, float], *, stated: bool = True
) -> float:
    spec, distance, exact = case
    result = solve_along_y(simulation, stated_walls(spec, distance, stated=stated))
    nx, ny, nz = spec.shape.x, spec.shape.y, spec.shape.z
    carried = np.asarray(result.field.y_faces).reshape(nx, ny + 1, nz)[:, ny // 2, :]
    volume = float(carried.sum()) * spec.spacing.x * (spec.spacing.z if nz > 1 else 1.0)
    pressure = np.asarray(result.pressure).reshape(nx, ny, nz)
    fluid = distance > 0.0
    first = float(pressure[:, 1, :][fluid[:, 1, :]].mean())
    last = float(pressure[:, ny - 2, :][fluid[:, ny - 2, :]].mean())
    return abs(volume * (ny - 3) * spec.spacing.y / (first - last) / exact - 1.0)


# The pressure a flow of unit mean speed loses past the round pillar, between
# a quarter and seven quarters of the way along the channel.
def pillar_pressure_drop(simulation: Simulation, n: int) -> float:
    spec, distance = round_pillar(n)
    result = solve_along_y(simulation, stated_walls(spec, distance))
    pressure = np.asarray(result.pressure).reshape(n, 2 * n)
    before = 0.5 * (pressure[:, n // 4 - 1].mean() + pressure[:, n // 4].mean())
    after = 0.5 * (pressure[:, 2 * n - n // 4 - 1].mean() + pressure[:, 2 * n - n // 4].mean())
    return float(before - after)
