"""Cells growing in a dead-end channel at the loads and stiffnesses of E. coli.

Yang and colleagues (Front. Microbiol. 9:871, 2018) grew E. coli in dead-end
channels 15 to 200 µm long and about as wide as a cell. The doubling time of
the cell at the closed end rose in proportion to the channel's length, by 44%
from 15 to 50 µm, and growth stopped in channels of 100 µm and more. They
attribute it to friction with the channel's walls that adds up along the
channel, and estimate the force that stalls growth at 0.1 to 0.4 µN.
"""

from __future__ import annotations

import math

import pytest
from engine import Simulation
from microsimulator import (
    Adhesion,
    BackendKind,
    CellInit,
    ContactDynamicsParameters,
    GrowthLoadLaw,
    PlaneConstraintInit,
    Vec3,
    backend_available,
)

STALL_LOAD = 2.5e5
# The floor and roof are this much closer together than a cell is wide.
SQUEEZE = 0.01
# The strength of a link, fitted to the rise in doubling time from 15 to 50 µm.
LINK_STRENGTH = 520.0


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
    loads: list[float] = []
    for _ in range(600):
        for held in simulation.cells():
            if held.length >= 4.0:
                first, _ = simulation.divide_equal(held.id)
                if held.id == mother:
                    mother = first
        for held in simulation.cells():
            if held.position.x > length:
                simulation.remove_cell(held.id)
        result = simulation.step(0.5, parameters)
        loads.append(result.axial_loads[simulation.cell(mother).slot])
    settled = loads[len(loads) // 2 :]
    return 1.0 - sum(settled) / len(settled) / STALL_LOAD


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


def test_links_slow_the_mother_cell_in_proportion_to_the_channel_as_yang_measured() -> None:
    _require_cpu()
    lengths = (15.0, 30.0, 50.0, 75.0, 100.0, 150.0)
    growth = [_growth_of_the_mother_cell(length, LINK_STRENGTH, 0.2) for length in lengths]
    # Links hold each cell with a force that does not depend on its speed, so
    # the load on the mother cell, and with it the fall in its growth, is in
    # proportion to the channel's length.
    slope = (growth[0] - growth[4]) / (lengths[4] - lengths[0])
    for length, factor in zip(lengths[:5], growth[:5], strict=True):
        assert math.isclose(factor, growth[0] - slope * (length - lengths[0]), abs_tol=0.05)
    # The doubling time is 44% longer at 50 µm than at 15 µm.
    assert math.isclose(growth[0] / growth[2], 1.44, rel_tol=0.05)
    # Growth all but stops in a channel long enough.
    assert growth[4] < 0.3
    assert growth[5] < 0.03
