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

import cmath
import math

import numpy as np
from microsimulator import (
    FlowAxis,
    FlowDrag,
    FlowPort,
    FlowPortKind,
    FlowState,
    GridBoundaryKind,
    GridFace,
    GridFacePatch,
    GridShape,
    InertialFlowParameters,
    InertialFlowResult,
    ResolvedFlowParameters,
    ResolvedFlowResult,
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


# The least velocity along the lid on the vertical centreline of a lid-driven
# cavity at a Reynolds number of 100, and the greatest and least across it on
# the horizontal one, in units of the lid's speed. O. Botella and R. Peyret,
# Computers & Fluids 27, 421 (1998), by a spectral method, as tabulated beside
# a 1024 by 1024 finite-volume solution that agrees to six digits by C. H.
# Marchi, R. Suero and L. K. Araki, J. Braz. Soc. Mech. Sci. Eng. 31, 186
# (2009).
CAVITY_EXTREMA_RE_100 = (-0.2140424, 0.1795728, -0.2538030)


# A sheet of nx by ny square sites of side h whose four sides a port may open.
def inertial_sheet(nx: int, ny: int, h: float) -> SignalGridSpec:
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


def inertial_parameters(
    density: float, duration: float, time_step: float = 0.0
) -> InertialFlowParameters:
    parameters = InertialFlowParameters()
    parameters.density = density
    parameters.viscosity = 1.0
    parameters.duration = duration
    parameters.time_step = time_step
    return parameters


def velocity_along(result: InertialFlowResult, nx: int, ny: int) -> _Profile:
    return np.asarray(result.field.y_faces, dtype=np.float64).reshape(nx, ny + 1)


# The largest error, as a fraction of the peak, in the flow a pressure drop
# starts from rest between plates one unit apart with unit kinematic
# viscosity, against the series solution at `duration`.
def startup_error(
    simulation: Simulation, nx: int, time_step: float, duration: float = 0.1
) -> float:
    ny, h = 6, 1 / nx
    spec = inertial_sheet(nx, ny, h)
    parameters = inertial_parameters(1.0, duration, time_step)
    result = simulation.advance_inertial_flow(
        spec, channel_ends(nx, pressure=1.0), FlowState(), parameters
    )
    assert result.report.steps == round(duration / time_step)
    # A port holds its pressure one spacing beyond the site beside it.
    gradient = 1 / ((ny + 1) * h)
    x = (np.arange(nx) + 0.5) * h
    exact = gradient / 2 * x * (1 - x)
    for n in range(1, 400, 2):
        decay = math.exp(-((n * math.pi) ** 2) * duration)
        exact -= 4 * gradient / (math.pi * n) ** 3 * np.sin(n * math.pi * x) * decay
    return float(np.abs(velocity_along(result, nx, ny)[:, ny // 2] - exact).max() / exact.max())


# A square cavity of unit side whose lid slides at unit speed, at a Reynolds
# number of 100, run until steady. The lid stands half a spacing above the
# top row, where a force on that row's faces holds the fluid to its speed. One
# open face holds the pressure and can carry no flow. Returns the least
# velocity along the lid on the vertical centreline, and the greatest and
# least across it on the horizontal one.
def cavity_extrema(
    simulation: Simulation, n: int, duration: float
) -> tuple[float, float, float, int]:
    h = 1 / n
    spec = inertial_sheet(n, n, h)
    ports = [FlowPort(GridFace.Y_LOWER, GridFacePatch((0, 0), (1, 1)), FlowPortKind.PRESSURE, 0.0)]
    parameters = inertial_parameters(100.0, duration, 0.5 * h)
    parameters.steady_tolerance = 1e-4
    force = np.zeros((n, n, 3))
    force[:, n - 1, 0] = 2 / h**2
    lid = FlowDrag()
    lid.source = [(float(x), float(y), float(z)) for x, y, z in force.reshape(-1, 3)]
    parameters.cells = lid
    result = simulation.advance_inertial_flow(spec, ports, FlowState(), parameters)
    assert abs(result.ports[0].flux) < 1e-6
    along = np.asarray(result.field.x_faces, dtype=np.float64).reshape(n + 1, n)[n // 2]
    across = np.asarray(result.field.y_faces, dtype=np.float64).reshape(n, n + 1)[:, n // 2]
    return float(along.min()), float(across.max()), float(across.min()), result.report.steps



# The response, at the driving frequency, of the velocity midway between
# plates one unit apart to a pressure drop that swings at a Womersley number
# of three, with unit kinematic viscosity: what a run over five periods
# measures in its last, and the exact value.
def womersley_response(simulation: Simulation, nx: int) -> tuple[complex, complex]:
    ny = 6
    h = 1 / nx
    spec = inertial_sheet(nx, ny, h)
    frequency = 36.0
    steps = 80
    time_step = 2 * math.pi / frequency / steps
    state = FlowState()
    history: list[float] = []
    for step in range(5 * steps):
        pressure = math.cos(frequency * (step + 1) * time_step)
        result = simulation.advance_inertial_flow(
            spec,
            channel_ends(nx, pressure=pressure),
            state,
            inertial_parameters(1.0, time_step, time_step),
        )
        state = result.state
        history.append(float(velocity_along(result, nx, ny)[nx // 2, ny // 2]))
    # A port holds its pressure one spacing beyond the site beside it.
    gradient = 1 / ((ny + 1) * h)
    root = cmath.sqrt(1j * frequency)
    centre = (nx // 2 + 0.5) * h
    exact = (
        gradient / (1j * frequency) * (1 - cmath.cosh(root * (centre - 0.5)) / cmath.cosh(root / 2))
    )
    times = (np.arange(4 * steps, 5 * steps) + 1) * time_step
    last = np.asarray(history[4 * steps :])
    measured = complex(2 * np.mean(last * np.exp(-1j * frequency * times)))
    return measured, exact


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


def solve_along_y(simulation: Simulation, spec: SignalGridSpec) -> ResolvedFlowResult:
    parameters = ResolvedFlowParameters()
    parameters.mean_inlet_speed = 1.0
    parameters.axis = FlowAxis.Y
    parameters.viscosity = 1.0
    return simulation.solve_resolved_flow(spec, [], parameters)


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
