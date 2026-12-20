"""The shear stress a flowing channel puts on its walls, read from a model.

A channel 80 micrometers wide and 8 high narrows to a throat 20 wide and
widens again. Medium enters at a mean speed of 500 micrometers per second, and
the throat carries the same volume through a quarter of the width, so the
fluid there moves four times as fast and pulls four times as hard on the floor.

Wall shear is what a surface-attached cell feels of the flow, and what a
biofilm study reports of a device. ``Model.wall_shear_stress`` gives it in
pascals at every site of the device's lattice, from the flow the model last
solved, and zero at a site that touches no wall. It needs the resolved flow
solver, which a ``Layout`` takes with ``resolved_flow=True``: the shallow
solver carries one mean speed for each column of fluid and no profile across
the gap.

Between two plates a distance H apart, fluid of viscosity mu at mean speed u
bears 6 mu u / H on each. The channel's side walls slow the fluid near them,
so the floor at the middle of each section bears somewhat more than that. Run
this file to print both:

    python examples/wall_shear.py

Lengths are micrometers and time is seconds. The model holds no cells.
"""

from __future__ import annotations

import microsimulator as ms
import numpy as np

WIDTH = 80.0
THROAT_WIDTH = 20.0
HEIGHT = 8.0
SECTION_LENGTH = 80.0
INLET_SPEED = 500.0
# Water at 20 degrees Celsius, in Pa s.
VISCOSITY = 1.0e-3
# Eight sites through the depth, so that the nearest velocity to the floor is
# a sixteenth of the height from it.
SPACING = (2.0, 2.0, 1.0)
DYE = ms.Signal("dye")


def _device() -> ms.Layout:
    """Three boxes end to end along y: a wide section, the throat, and a wide section."""

    side = (WIDTH - THROAT_WIDTH) * 0.5
    return ms.Layout(
        boxes=[
            ((0.0, 0.0, 0.0), (WIDTH, SECTION_LENGTH, HEIGHT)),
            ((side, SECTION_LENGTH, 0.0), (side + THROAT_WIDTH, 2.0 * SECTION_LENGTH, HEIGHT)),
            ((0.0, 2.0 * SECTION_LENGTH, 0.0), (WIDTH, 3.0 * SECTION_LENGTH, HEIGHT)),
        ],
        size=(WIDTH, 3.0 * SECTION_LENGTH),
        ports=[ms.Port(ms.GridFace.Y_LOWER, speed=INLET_SPEED), ms.Port(ms.GridFace.Y_UPPER)],
        resolved_flow=True,
    )


def build(context: ms.ModelContext) -> ms.Model:
    # A device lays out its lattice for the signals it carries, and its flow is
    # solved on that lattice, so the medium carries one.
    channel = (
        _device()
        .carrying(DYE, ms.Medium(diffusion=500.0, inlet=1.0))
        .resolved_at(SPACING)
        .with_fluid(ms.Fluid(viscosity=VISCOSITY))
    )
    return (
        ms.Model.builder("wall shear")
        .on(context.on)
        .seed(context.seed)
        .time_unit("s")
        .inside(channel)
        .build()
    )


def floor_shear(model: ms.Model) -> np.ndarray:
    """The shear stress on the floor, in Pa, by site across the channel and along it.

    The lowest fluid sites of the lattice are the ones beside the floor. A
    site beside a side wall as well reports the larger of its two stresses.
    """

    shear = model.wall_shear_stress()
    beside_floor = np.argmax(shear.any(axis=(0, 1)))
    return shear[:, :, beside_floor]


def main() -> None:
    model = build(ms.ModelContext(ms.BackendKind.CPU, 0, seed=0, parameters={}))
    # The flow is solved when the model is built, and a step changes nothing
    # of it while no cells stand in the fluid.
    floor = floor_shear(model)
    across, along = floor.shape
    sections = {
        "wide section": (along // 6, INLET_SPEED),
        "throat": (along // 2, INLET_SPEED * WIDTH / THROAT_WIDTH),
    }
    for name, (row, mean_speed) in sections.items():
        plates = 6.0 * VISCOSITY * mean_speed / HEIGHT
        print(
            f"{name}: {floor[across // 2, row]:.3f} Pa on the floor at mid-channel, "
            f"{plates:.3f} Pa between plates at the mean speed"
        )
    print(f"largest anywhere on the floor: {floor.max():.3f} Pa")


if __name__ == "__main__":
    main()
