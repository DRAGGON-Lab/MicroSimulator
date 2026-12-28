"""Refine a small cell trap and compare each run with the next finer one.

The spacing, the time step, and, unless they are held, the tolerances halve from one level to the
next. A level is compared with the next in what the convergence theorem bounds: the numbers of every
cell, what the cells hear, and the nutrient by amount. The script also measures the errors that the
theorem asks to vanish, as far as a run shows them.
"""

from __future__ import annotations

import argparse
import itertools
import sys
import time
from dataclasses import dataclass

import microsimulator as ms
import numpy as np
from microsimulator import BackendKind, Vec3, backend_available
from microsimulator._core import simulation_of  # pyright: ignore[reportMissingModuleSource]
from numpy.typing import NDArray

Values = NDArray[np.float64]

# The trap of examples/microfluidic_trap.py with smaller extents, in micrometers.
CHANNEL = (8.0, 32.0, 1.5)
TRAP = (12.0, 8.0)
SPACING = (1.0, 1.0, 0.75)
TIME_STEP = 0.04
FLOW_SPEED = 20.0
INLET = 10.0
OUTLET = 0.0


@dataclass
class Run:
    """The state a run ends in, and the errors it made on the way."""

    ids: NDArray[np.uint64]
    # The center, direction, and length of each cell, in the order of the identifiers.
    numbers: Values
    heard: Values
    # The nutrient in the window, averaged over the voxels of the coarsest grid.
    levels: Values
    divisions: int
    port_error: float
    # What the signal solves leave: the most in one step per unit of time, and the sum over the run.
    residual: float
    left: float
    leak: float
    seconds: float


def build(level: int, held: bool, backend: BackendKind) -> tuple[ms.Model, ms.Signal]:
    """The trap at one level of refinement, with one founder."""

    finer = 2.0**-level
    precision = 1.0 if held else finer
    width, length, depth = CHANNEL
    middle = length / 2
    nutrient = ms.Signal("nutrient")
    chip = (
        ms.Layout(
            boxes=[
                ((0.0, 0.0, 0.0), CHANNEL),
                (
                    (width, middle - TRAP[1] / 2, 0.0),
                    (width + TRAP[0], middle + TRAP[1] / 2, depth),
                ),
            ],
            size=(width + TRAP[0], length),
            ports=[ms.Port(ms.GridFace.Y_LOWER, speed=FLOW_SPEED), ms.Port(ms.GridFace.Y_UPPER)],
        )
        .carrying(nutrient, ms.Medium(diffusion=40.0, inlet=INLET, outlet=OUTLET, initial=INLET))
        .resolved_at((SPACING[0] * finer, SPACING[1] * finer, SPACING[2] * finer))
        .solving(
            ms.SignalSolveParameters(
                absolute_tolerance=1e-7 * precision, relative_tolerance=1e-5 * precision
            )
        )
    )
    strain = (
        ms.Strain("E. coli")
        .grows(ms.monod(nutrient, half=5.0))
        .consumes(nutrient, ms.growth_yield(0.5))
        .divides_at(ms.uniform(3.2, 3.8))
    )
    model = (
        ms.Model.builder("small trap")
        .on(ms.Backend(backend))
        .seed(1)
        .inside(chip)
        .inoculate(strain, [ms.Founder(position=(width + TRAP[0] - 5.0, middle, depth / 2))])
        .mechanics(ms.Mechanics(load=ms.linear_load(200.0), overlap_tolerance=1e-3 * precision))
        .resolving_flow_every(1, ms.FlowFeedback(max_volume_fraction=0.5))
        .solving_flow_to(1e-6 * precision, 50000)
        .build()
    )
    return model, nutrient


def leak(model: ms.Model) -> float:
    """The mean over the fluid of how much of its volume a site gains or loses in a unit of time."""

    grid = simulation_of(model)._checkpoint().signal_grid
    if grid is None or grid.spec.velocity_field is None:
        raise ValueError("the trap solved no flow")
    spec, field, shape = grid.spec, grid.spec.velocity_field, grid.spec.shape
    x = np.asarray(field.x_faces).reshape(shape.x + 1, shape.y, shape.z)
    y = np.asarray(field.y_faces).reshape(shape.x, shape.y + 1, shape.z)
    z = np.asarray(field.z_faces).reshape(shape.x, shape.y, shape.z + 1)
    gained = (
        np.diff(x, axis=0) / spec.spacing.x
        + np.diff(y, axis=1) / spec.spacing.y
        + np.diff(z, axis=2) / spec.spacing.z
    )
    fluid = np.asarray(spec.obstacles).reshape(gained.shape) == 0
    return float(np.abs(gained[fluid]).mean())


def run(level: int, held: bool, backend: BackendKind, duration: float) -> Run:
    """Run one level to the end and measure its errors in every step."""

    finer = 2**level
    dt = TIME_STEP / finer
    model, nutrient = build(level, held, backend)
    started = time.perf_counter()
    divisions, port_error, residual, left = 0, 0.0, 0.0, 0.0
    for _ in range(round(duration / dt)):
        model.step(dt)
        report = model.last_step
        if report.signals is None:
            raise ValueError("the trap solved no signals")
        divisions += report.divisions
        residual = max(residual, report.signals.residual_rms / dt)
        left += report.signals.residual_rms
        # The grid of a layout has one layer of sites around the window. In the ports these are
        # fluid, and what they hold is the level that the window's own sites meet there.
        levels = model.field(nutrient)
        for outside, stated in ((levels[:, 0], INLET), (levels[:, -1], OUTLET)):
            opening = outside[1 : 1 + round(CHANNEL[0] / SPACING[0]) * finer, 1:-1]
            port_error = max(port_error, float(np.abs(opening - stated).max()))
    seconds = time.perf_counter() - started

    order = np.argsort(model.ids())
    positions = model.positions()[order]
    window = np.asarray(model.field(nutrient), dtype=np.float64)[1:-1, 1:-1, 1:-1]
    coarse = [count // finer for count in window.shape]
    blocks = window.reshape(coarse[0], finer, coarse[1], finer, coarse[2], finer)
    return Run(
        ids=model.ids()[order],
        numbers=np.column_stack(
            [positions, model.directions()[order], model.lengths()[order]]
        ).astype(np.float64),
        heard=np.array([model.sample_signals(Vec3(*map(float, at)))[0] for at in positions]),
        levels=blocks.mean(axis=(1, 3, 5)),
        divisions=divisions,
        port_error=port_error,
        residual=residual,
        left=left,
        leak=leak(model),
        seconds=seconds,
    )


def compare(run: Run, finer: Run) -> str:
    """How far a run is from the next finer one, in its cells, their readings, and the nutrient."""

    if not np.array_equal(run.ids, finer.ids):
        return "other cells"
    cells = float(np.abs(run.numbers - finer.numbers).max())
    heard = float(np.abs(run.heard - finer.heard).max())
    amount = float(np.abs(run.levels - finer.levels).sum() / finer.levels.sum())
    return f"{cells:9.2e}  {heard:9.2e}  {amount:9.2e}"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n", maxsplit=1)[0])
    parser.add_argument("--backend", choices=("cpu", "metal", "cuda"), default="cpu")
    parser.add_argument("--levels", type=int, default=3)
    parser.add_argument("--duration", type=float, default=1.6)
    parser.add_argument(
        "--hold-tolerances", action="store_true", help="keep the default tolerances at every level"
    )
    arguments = parser.parse_args()
    backend = BackendKind[arguments.backend.upper()]
    if not backend_available(backend):
        print(f"backend {arguments.backend} is unavailable", file=sys.stderr)
        return 2

    print("level  cells  divisions  port level  residual   left       leak       seconds")
    runs = []
    for level in range(arguments.levels):
        runs.append(run(level, arguments.hold_tolerances, backend, arguments.duration))
        last = runs[-1]
        print(
            f"{level:5d}  {len(last.ids):5d}  {last.divisions:9d}  {last.port_error:10.2e}  "
            f"{last.residual:9.2e}  {last.left:9.2e}  {last.leak:9.2e}  {last.seconds:7.1f}",
            flush=True,
        )
    print("\nlevels  cells      heard      amount")
    for level, (coarse, fine) in enumerate(itertools.pairwise(runs)):
        print(f"{level} to {level + 1}  {compare(coarse, fine)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
