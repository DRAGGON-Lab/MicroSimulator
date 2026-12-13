"""Cells growing in a dead-end channel at the loads and stiffnesses of E. coli.

Yang and colleagues (Front. Microbiol. 9:871, 2018) grew E. coli in dead-end
channels 15 to 200 µm long and about as wide as a cell. The doubling time of
the cell at the closed end increased by 44% from 15 to 50 µm. They observed
periods of growth arrest and recovery in channels of 100 µm and more. They
attribute it to friction with the channel's walls that adds up along the
channel, and estimate the force that stalls growth at 0.1 to 0.4 µN.
"""

from __future__ import annotations

import math

import pytest
from microsimulator import (
    Adhesion,
    BackendKind,
    CellInit,
    ContactDynamicsParameters,
    GrowthLoadLaw,
    PlaneConstraintInit,
    Simulation,
    Vec3,
    backend_available,
)

STALL_LOAD = 2.5e5
# The floor and roof are this much closer together than a cell is wide.
SQUEEZE = 0.01
# Fitted only to the 15 to 50 µm ratio, with ten sites per pole on each wall.
LINK_STRENGTH = 215.0


def _plane(simulation: Simulation, point: tuple[float, float, float], normal: Vec3) -> None:
    plane = PlaneConstraintInit()
    plane.point = Vec3(*point)
    plane.inward_normal = normal
    simulation.add_plane_constraint(plane)


def _growth_of_the_mother_cell(length: float, strength: float, friction: float) -> float:
    """The factor by which load slows the cell at the closed end of a channel.

    Time is in minutes. Cells double every hour without load, divide at a
    length of 5 µm, and leave at the channel's open end.
    """
    simulation = Simulation(BackendKind.CPU, reserved_capacity=512)
    _plane(simulation, (0.0, 0.0, 0.0), Vec3(1.0, 0.0, 0.0))
    for sign in (-1.0, 1.0):
        _plane(simulation, (0.0, sign * 0.5, 0.0), Vec3(0.0, -sign, 0.0))
        _plane(simulation, (0.0, 0.0, sign * (0.5 - 0.5 * SQUEEZE)), Vec3(0.0, 0.0, -sign))
    position = 1.5
    while position + 1.5 < length:
        cell = CellInit()
        cell.length, cell.radius, cell.growth_rate = 2.0, 0.5, math.log(2.0) / 60.0
        cell.position = Vec3(position, 0.0, 0.0)
        simulation.add_cell(cell)
        position += 3.0

    parameters = ContactDynamicsParameters()
    # A cap pressed flat carries its load over the cell's whole section, so
    # contacts under these loads are far stiffer than a cell indented a little.
    parameters.contact_stiffness = 1.0e6
    parameters.wall_stiffness = 1.0e6
    parameters.surface_friction = friction
    growth = parameters.growth
    growth.law = GrowthLoadLaw.LINEAR
    growth.stall_load = STALL_LOAD
    parameters.growth = growth
    if strength > 0.0:
        parameters.adhesion = Adhesion(
            strength=strength, stiffness=1000.0, binding_rate=1.0, sites=10, seed=1
        )

    mother = min(simulation.cells(), key=lambda held: held.position.x).id
    factors: list[float] = []
    dt = 0.5
    for _ in range(600):
        for held in simulation.cells():
            if held.length >= 4.0:
                first, _ = simulation.divide_equal(held.id)
                if held.id == mother:
                    mother = first
        for held in simulation.cells():
            if held.position.x > length:
                simulation.remove_cell(held.id)
        before = simulation.cell(mother)
        nominal = dt * before.growth_rate * (before.length + before.compression)
        result = simulation.step(dt, parameters)
        # Attachment events divide the step. Growth integrates the load over
        # every accepted interval, while axial_loads samples the final interval.
        factors.append(result.rest_length_increments[before.slot] / nominal)
    settled = factors[len(factors) // 2 :]
    return math.fsum(settled) / len(settled)


def _require_cpu() -> None:
    if not backend_available(BackendKind.CPU):
        pytest.skip("native backend is not built")


def test_walls_that_only_rub_load_the_mother_cell_as_the_square_of_the_channel() -> None:
    _require_cpu()
    # Each cell is pushed past the walls at a speed in proportion to its
    # distance from the closed end, and friction in proportion to speed adds
    # up along the channel to a load that goes as the square of its length.
    loads = [
        (1.0 - _growth_of_the_mother_cell(length, 0.0, 0.2)) * STALL_LOAD
        for length in (25.0, 50.0, 100.0)
    ]
    assert math.isclose(loads[1] / loads[0], 4.0, rel_tol=0.15)
    assert math.isclose(loads[2] / loads[1], 4.0, rel_tol=0.15)


@pytest.fixture(scope="module")
def channel_growth() -> dict[int, float]:
    _require_cpu()
    return {
        length: _growth_of_the_mother_cell(length, LINK_STRENGTH, 0.2)
        for length in (15, 30, 50, 75, 100, 150)
    }


def test_short_channel_doubling_time_ratio(channel_growth: dict[int, float]) -> None:
    # Inverse mean fractional growth is a proxy for the doubling time.
    assert math.isclose(channel_growth[15] / channel_growth[50], 1.44, rel_tol=0.05)


def test_load_slows_growth_in_longer_channels(channel_growth: dict[int, float]) -> None:
    # Approximate linearity of fractional growth is a property of this
    # model. The experimental short-channel trend was in doubling time.
    slope = (channel_growth[15] - channel_growth[100]) / (100 - 15)
    for length in (30, 50, 75):
        expected = channel_growth[15] - slope * (length - 15)
        assert math.isclose(channel_growth[length], expected, abs_tol=0.05)
    assert channel_growth[100] < 0.3
    assert channel_growth[150] < 0.03
