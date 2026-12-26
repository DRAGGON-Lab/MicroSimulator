"""A biofilm that lives in the matrix it sheds.

Time is in minutes and length in micrometers. The model is a slice through a
film, one cell thick. Cells grow from a floor on oxygen that diffuses down from
the medium above, and shed round particles of a matrix that sticks to itself
and to them. Oxygen passes through cells and matrix more slowly than through
the medium, so the deeper the film, the less of it reaches the floor.

The ``matrix`` parameter, 0.5 unless stated, is the biomass of matrix that a
cell sheds for each unit that it grows by. At zero the film is cells alone.
"""

from __future__ import annotations

import math

import microsimulator as ms

WIDTH = 60.0
HEIGHT = 60.0
SITE = 2.0
FOUNDERS = 12

DOUBLING_TIME = 30.0
OXYGEN_DIFFUSION = 40.0
# Oxygen is in units of its concentration in the medium above the film.
HALF_SATURATION = 1.0
BIOMASS_PER_OXYGEN = 0.2

# How fast oxygen diffuses inside a cell and inside the matrix, as a share of
# its diffusivity in the medium. The values are illustrative.
INSIDE_A_CELL = 0.3
INSIDE_MATRIX = 0.5

# The pull in piconewtons that parts matrix from what it holds.
STICKINESS = 20.0
# Ten thousand times the viscosity of water.
VISCOSITY = 10.0


def _slice() -> ms.Environment:
    """The space over a floor, closed at its sides and open to the medium above."""

    walls = ms.BoxConstraintInit()
    walls.center = ms.Vec3(0.0, 0.5 * HEIGHT + SITE, 0.0)
    walls.half_extents = ms.Vec3(0.5 * WIDTH, 0.5 * HEIGHT + SITE, 0.5)
    walls.allowed_region = ms.ConstraintRegion.INSIDE
    # The lattice reaches one site past the floor and the sides, where the
    # walls are solid to oxygen, and ends at the medium.
    lattice = ms.Lattice(
        origin=(-0.5 * (WIDTH + SITE), -0.5 * SITE, 0.0),
        shape=(int(WIDTH / SITE) + 2, int(HEIGHT / SITE) + 1, 1),
        spacing=(SITE, SITE, 1.0),
    )
    return ms.Environment(
        ms.Chamber(
            boxes=[walls],
            lattice=lattice,
            walls_block_signals=True,
            ports=[ms.Port(ms.GridFace.Y_UPPER)],
        )
    )


def build(context: ms.ModelContext) -> ms.Model:
    share = context.parameters.get("matrix", 0.5)
    if isinstance(share, bool) or not isinstance(share, int | float) or share < 0:
        raise ValueError("matrix must not be negative")

    oxygen = ms.Signal("oxygen")
    growth = math.log(2.0) / DOUBLING_TIME * ms.monod(oxygen, half=HALF_SATURATION)
    matrix = ms.Strain("matrix").with_radius(0.5).slows_diffusion(INSIDE_MATRIX)
    matrix = matrix.sticks_to(matrix, STICKINESS)
    cell = (
        ms.Strain("cell")
        .grows(growth)
        .consumes(oxygen, ms.growth_yield(BIOMASS_PER_OXYGEN))
        .divides_at(ms.uniform(3.2, 3.8))
        .slows_diffusion(INSIDE_A_CELL)
        .sticks_to(matrix, STICKINESS)
        .sheds(matrix, share * growth)
    )

    founders = [
        ms.Founder(position=(WIDTH * ((index + 0.5) / FOUNDERS - 0.5), 0.5, 0.0), length=2.0)
        for index in range(FOUNDERS)
    ]
    return (
        ms.Model.builder("biofilm")
        .on(context.on)
        .seed(context.seed)
        .time_unit("min")
        .stepping_by(0.5)
        .inside(
            _slice()
            .carrying(
                oxygen,
                ms.Medium(diffusion=OXYGEN_DIFFUSION, inlet=1.0, outlet=1.0, initial=1.0),
            )
            .with_fluid(ms.Fluid(VISCOSITY))
            .removing_cells_where(ms.cell.y > HEIGHT - 5.0)
        )
        .inoculate(cell, founders)
        .inoculate(matrix, [])
        .refreshing_degradation_every(1, averaging_radius=SITE)
        .build()
    )
