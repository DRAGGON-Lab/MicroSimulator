#!/usr/bin/env python3
"""Measure the engine's convergence on small problems, and draw the figures of the docs.

Four studies stand behind `docs/engine/convergence.md`:

- a cell that grows freely, at time steps from 0.1 to 1e-6, against `2 exp(t)`,
- the resolved flow in a straight channel, against the parabola,
- the resolved flow past a square block, against itself at half the spacing,
- a pulse carried without diffusion under both advection schemes, against its
  own shape a unit length downstream.

The script prints every number that the page quotes, and writes the figures to
`docs/assets/convergence/`. The figures take the light or the dark theme of the
page that shows them. It takes a few seconds on the CPU.

Usage: uv run python scripts/draw_convergence_figures.py
"""

from __future__ import annotations

import math
import sys
from collections.abc import Callable, Sequence
from itertools import pairwise
from pathlib import Path

import numpy as np
from microsimulator import SignalAdvectionKind, Vec3
from microsimulator._core import (  # pyright: ignore[reportMissingModuleSource]
    CellInit,
    FlowParameters,
    FlowSolverKind,
    GridBoundaryKind,
    GridShape,
    SignalGridSpec,
    SignalGridVelocityField,
    Simulation,
)
from numpy.typing import NDArray

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python" / "tests"))

from flow_reference import duct_grid, plane_poiseuille, site_index
from native_flow import axis_ports

Field = NDArray[np.float64]

_ROOT = Path(__file__).resolve().parents[1]
OUTPUT = _ROOT / "docs" / "assets" / "convergence"

GROWTH_TIME = 0.5
TABLE_STEPS = (0.1, 0.05, 0.025, 0.0125)
FIGURE_STEPS = (0.1, 0.1 / 3.2, 0.01, 0.01 / 3.2, 1e-3, 1e-3 / 3.2, 1e-4, 1e-4 / 3.2)
FIGURE_STEPS += (1e-5, 5e-6, 2.5e-6, 1e-6)
FLOW_SITES = (16, 32, 64, 128)
PULSE_SITES = (32, 64, 128, 256)
PULSE_WIDTH = 0.1
SHOWN_SITES = 64
SCHEMES = {"upwind": SignalAdvectionKind.UPWIND, "van_leer": SignalAdvectionKind.VAN_LEER}


# ---------------------------------------------------------------- measurement


def grown_length(step: float) -> float:
    """The full length at `GROWTH_TIME` of a cell that starts at 2 and grows at rate 1."""

    cell = CellInit()
    cell.length, cell.radius, cell.growth_rate = 1.0, 0.5, 1.0
    simulation = Simulation()
    simulation.add_cell(cell)
    for _ in range(round(GROWTH_TIME / step)):
        simulation.step(step)
    grown = simulation.cells()[0]
    return grown.length + 2 * grown.radius


def solve_flow(spec: SignalGridSpec) -> SignalGridVelocityField:
    parameters = FlowParameters()
    parameters.solver = FlowSolverKind.RESOLVED
    parameters.relative_tolerance = 1e-6
    return Simulation().solve_flow(spec, axis_ports(spec, "y", 1.0), parameters).field


def straight_channel_error(n: int) -> float:
    """The largest error of the profile across `n` sites, over the peak."""

    field = solve_flow(duct_grid(n, 6, 1, (1 / n, 0.25, 1.0)))
    profile = np.asarray(field.y_faces).reshape(n, 7)[:, 3]
    exact = plane_poiseuille((np.arange(n) + 0.5) / n)
    return float(np.max(np.abs(profile - exact)) / np.max(exact))


def flow_past_block(n: int) -> tuple[Field, Field]:
    """The face velocities in a channel two widths long, half closed by a square block."""

    spec = duct_grid(n, 2 * n, 1, (1 / n, 1 / n, 1.0))
    obstacles = [0] * (2 * n * n)
    for x in range(n // 2):
        for y in range(3 * n // 4, 5 * n // 4):
            obstacles[site_index(spec, x, y, 0)] = 1
    spec.obstacles = obstacles
    field = solve_flow(spec)
    across = np.asarray(field.x_faces, dtype=np.float64).reshape(n + 1, 2 * n)
    along = np.asarray(field.y_faces, dtype=np.float64).reshape(n, 2 * n + 1)
    return across, along


def change_on_halving(coarse: tuple[Field, Field], fine: tuple[Field, Field]) -> float:
    """The root mean square, over the channel, of what halving the spacing changes.

    A face of the coarse grid is two faces of the fine one, whose mean velocity it is
    compared with.
    """

    across = (fine[0][::2, ::2] + fine[0][::2, 1::2]) / 2
    along = (fine[1][::2, ::2] + fine[1][1::2, ::2]) / 2
    squares = ((coarse[0] - across) ** 2).sum() + ((coarse[1] - along) ** 2).sum()
    return math.sqrt(float(squares) / coarse[0].shape[1] / coarse[1].shape[0])


def largest_gradient(n: int, field: tuple[Field, Field]) -> float:
    return n * max(
        float(np.abs(np.diff(part, axis=axis)).max()) for part in field for axis in (0, 1)
    )


def pulse(position: Field, center: float) -> Field:
    return np.exp(-((position - center) ** 2) / (2 * PULSE_WIDTH**2))


def carried_pulse(scheme: SignalAdvectionKind, n: int) -> tuple[Field, Field]:
    """The sites, and a pulse on them that has gone from 1 to 2 along a channel of length 3."""

    sites = 3 * n
    spec = SignalGridSpec()
    shape = GridShape()
    shape.x, shape.y, shape.z = sites, 1, 1
    spec.shape, spec.signal_count = shape, 1
    spec.spacing = Vec3(1 / n, 1 / n, 1 / n)
    spec.diffusion = [0.0]
    spec.advection_scheme = scheme
    field = SignalGridVelocityField()
    field.x_faces = [1.0] * (sites + 1)
    field.y_faces = field.z_faces = [0.0] * (2 * sites)
    spec.velocity_field = field
    for name in ("x_lower", "x_upper"):
        boundary = getattr(spec, name)
        boundary.kind = GridBoundaryKind.FIXED
        boundary.values = [0.0]
        setattr(spec, name, boundary)

    position = (np.arange(sites) + 0.5) / n
    simulation = Simulation()
    simulation.configure_signal_grid(spec, pulse(position, 1).tolist())
    # The error of a step in time is of first order, so the step falls as the
    # square of the spacing and leaves the error of the scheme to be seen.
    steps = n * n // 8
    for _ in range(steps):
        simulation.step(1 / steps)
    return position, np.asarray(simulation.signal_levels, dtype=np.float64)


def pulse_error(scheme: SignalAdvectionKind, n: int) -> float:
    """The amount in the wrong place, over the amount in the pulse."""

    position, level = carried_pulse(scheme, n)
    exact = pulse(position, 2)
    return float(np.abs(level - exact).sum() / exact.sum())


# -------------------------------------------------------------------- drawing

STYLE = """<style>
  text { font: 13px Inter, ui-sans-serif, system-ui, sans-serif; fill: #55627f }
  .title { font-size: 15px; font-weight: 600; fill: #071735 }
  .label { fill: #071735 }
  .grid { stroke: #dfe5f0 }
  .line { fill: none; stroke-width: 2; stroke-linejoin: round; stroke-linecap: round }
  .blue { stroke: #2a78d6 }
  .orange { stroke: #eb6834 }
  .exact { stroke: #55627f; stroke-width: 1.5; stroke-dasharray: 6 4 }
  .dot { stroke: #f4f6fb; stroke-width: 2 }
  .dot.blue { fill: #2a78d6 }
  .dot.orange { fill: #eb6834 }
  @media (prefers-color-scheme: dark) {
    text { fill: #93a0bc }
    .title, .label { fill: #eaf0fb }
    .grid { stroke: #1b2846 }
    .blue { stroke: #3987e5 }
    .orange { stroke: #d95926 }
    .exact { stroke: #93a0bc }
    .dot { stroke: #060b18 }
    .dot.blue { fill: #3987e5 }
    .dot.orange { fill: #d95926 }
  }
</style>"""

WIDTH, HEIGHT = 640, 320
BOTTOM = 270
COLORS = {"upwind": "orange", "van_leer": "blue"}


def power_of_ten(exponent: int) -> str:
    if exponent > -4:
        return f"{10.0**exponent:g}"
    return "10" + str(exponent).translate(str.maketrans("-0123456789", "⁻⁰¹²³⁴⁵⁶⁷⁸⁹"))


def text(x: float, y: float, words: str, kind: str = "", anchor: str = "start") -> str:
    return f'<text x="{x:.1f}" y="{y:.1f}" class="{kind}" text-anchor="{anchor}">{words}</text>'


class Panel:
    """A plot within a figure, on logarithmic axes unless told otherwise."""

    def __init__(
        self,
        sides: tuple[float, float],
        top: float,
        x_range: tuple[float, float],
        y_range: tuple[float, float],
        scale: Callable[[float], float] = math.log10,
    ) -> None:
        self.left, self.right = sides
        self.top = top
        self.scale = scale
        self.x_range = [scale(value) for value in x_range]
        self.y_range = [scale(value) for value in y_range]
        self.marks: list[str] = []

    def x(self, value: float) -> float:
        low, high = self.x_range
        return self.left + (self.scale(value) - low) / (high - low) * (self.right - self.left)

    def y(self, value: float) -> float:
        low, high = self.y_range
        return BOTTOM - (self.scale(value) - low) / (high - low) * (BOTTOM - self.top)

    def rows(self, ticks: dict[float, str]) -> None:
        for value, name in ticks.items():
            y = self.y(value)
            self.marks.append(
                f'<line x1="{self.left}" x2="{self.right}" y1="{y:.1f}" y2="{y:.1f}" class="grid"/>'
            )
            self.marks.append(text(self.left - 8, y + 4.5, name, anchor="end"))

    def columns(self, ticks: dict[float, str], name: str) -> None:
        for value, tick in ticks.items():
            self.marks.append(text(self.x(value), BOTTOM + 20, tick, anchor="middle"))
        middle = (self.left + self.right) / 2
        self.marks.append(text(middle, BOTTOM + 42, name, anchor="middle"))

    def line(self, xs: Sequence[float], ys: Sequence[float], kind: str, dots: bool = True) -> None:
        places = [(self.x(x), self.y(y)) for x, y in zip(xs, ys, strict=True)]
        points = " ".join(f"{x:.1f},{y:.1f}" for x, y in places)
        self.marks.append(f'<polyline class="line {kind}" points="{points}"/>')
        if dots:
            self.marks += [
                f'<circle class="dot {kind}" cx="{x:.1f}" cy="{y:.1f}" r="5"/>' for x, y in places
            ]

    def name(self, value: float, words: str, note: str) -> None:
        """Names a line beside its last point."""

        self.marks.append(text(self.right + 16, self.y(value) - 2, words, "label"))
        self.marks.append(text(self.right + 16, self.y(value) + 16, note))


def write_figure(name: str, description: str, marks: Sequence[str]) -> None:
    body = "\n".join(marks)
    OUTPUT.mkdir(parents=True, exist_ok=True)
    (OUTPUT / name).write_text(
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {WIDTH} {HEIGHT}" '
        f'width="{WIDTH}" height="{HEIGHT}" role="img">\n'
        f"<title>{description}</title>\n{STYLE}\n{body}\n</svg>\n",
        encoding="utf-8",
    )


def draw_flow(straight: Sequence[float], block: Sequence[float]) -> None:
    panel = Panel((56, 430), 56, (14, 146), (3e-5, 0.05))
    panel.rows({10.0**k: power_of_ten(k) for k in (-4, -3, -2)})
    panel.columns({n: str(n) for n in FLOW_SITES}, "Sites across the channel")
    panel.line(FLOW_SITES, block, "orange")
    panel.line(FLOW_SITES, straight, "blue")
    panel.name(block[-1], "Past a block", "change, halved each time")
    panel.name(straight[-1], "Straight channel", "error, divided by 4 each time")
    write_figure(
        "flow.svg",
        "Error in the velocity against the number of sites across the channel",
        [
            text(0, 16, "Corners slow the convergence of the flow", "title"),
            text(0, 38, "Error in the velocity, or its change when the spacing is halved"),
            *panel.marks,
        ],
    )


def draw_advection(shapes: dict[str, tuple[Field, Field]], errors: dict[str, list[float]]) -> None:
    low, high = 1.35, 2.65
    left = Panel((36, 300), 84, (low, high), (0, 1.05), scale=float)
    left.rows({0: "0", 0.5: "0.5", 1: "1"})
    left.columns({1.5: "1.5", 2: "2", 2.5: "2.5"}, "Position")
    for scheme, (position, level) in shapes.items():
        shown = (position >= low) & (position <= high)
        left.line(position[shown].tolist(), level[shown].tolist(), COLORS[scheme], dots=False)
    smooth = np.linspace(low, high, 201)
    left.line(smooth.tolist(), pulse(smooth, 2).tolist(), "exact", dots=False)

    right = Panel((390, 625), 84, (27, 304), (0.004, 1.1))
    right.rows({10.0**k: power_of_ten(k) for k in (-2, -1, 0)})
    right.columns({n: str(n) for n in PULSE_SITES}, "Sites per unit length")
    for scheme, measured in errors.items():
        right.line(PULSE_SITES, measured, COLORS[scheme])

    legend: list[str] = []
    for x, kind, words in (
        (0, "exact", "Exact"),
        (80, "orange", "upwind"),
        (166, "blue", "van_leer"),
    ):
        legend.append(f'<line class="line {kind}" x1="{x}" x2="{x + 22}" y1="40" y2="40"/>')
        legend.append(text(x + 28, 44.5, words, "label"))
    write_figure(
        "advection.svg",
        "A carried pulse under the two advection schemes, and the error of each against the "
        "number of sites",
        [
            text(0, 16, "The upwind scheme smears a pulse, and van Leer\u2019s keeps it", "title"),
            *legend,
            text(0, 70, f"Pulse, {SHOWN_SITES} sites per unit length"),
            text(350, 70, "Error in the pulse"),
            *left.marks,
            *right.marks,
        ],
    )


def draw_rounding(errors: Sequence[float]) -> None:
    panel = Panel((56, 430), 56, (0.17, 6e-7), (1e-5, 0.15))
    panel.rows({10.0**k: power_of_ten(k) for k in range(-5, 0)})
    panel.columns({10.0**k: power_of_ten(k) for k in range(-1, -7, -1)}, "Time step")
    panel.line(FIGURE_STEPS, errors, "blue")
    beside = (panel.x(0.01) + 4, panel.y(errors[2]) - 18)
    panel.marks.append(text(*beside, "Shorter steps help", "label"))
    panel.name(errors[-1], "Rounding dominates", "after 500,000 steps")
    write_figure(
        "rounding.svg",
        "Error in the length of a growing cell against the time step",
        [
            text(0, 16, "Rounding undoes the gain from very short steps", "title"),
            text(0, 38, "Error in the length at time 0.5"),
            *panel.marks,
        ],
    )


# ----------------------------------------------------------------- the studies


def report(name: str, sizes: Sequence[float], errors: Sequence[float]) -> None:
    """Prints errors, and the ratio of each to the one before."""

    ratios = ["", *(f"{before / after:.2f}" for before, after in pairwise(errors))]
    print(f"\n{name}")
    for size, error, ratio in zip(sizes, errors, ratios, strict=True):
        print(f"  {size:<10.6g} {error:<12.4g} {ratio}")


def main() -> None:
    exact = 2 * math.exp(GROWTH_TIME)
    lengths = [grown_length(step) for step in TABLE_STEPS]
    print("Length of a growing cell:", ", ".join(f"{length:.5f}" for length in lengths))
    report("Error in its length, by step", TABLE_STEPS, [exact - length for length in lengths])
    rounding = [abs(exact - grown_length(step)) for step in FIGURE_STEPS]
    report("The same, down to very short steps", FIGURE_STEPS, rounding)

    straight = [straight_channel_error(n) for n in FLOW_SITES]
    report("Straight channel, by sites across", FLOW_SITES, straight)
    flows = {n: flow_past_block(n) for n in (*FLOW_SITES, 2 * FLOW_SITES[-1])}
    block = [change_on_halving(flows[n], flows[2 * n]) for n in FLOW_SITES]
    report("Past a block, change on halving the spacing", FLOW_SITES, block)
    gradients = [largest_gradient(n, flows[n]) for n in FLOW_SITES]
    print("  largest gradient:", ", ".join(f"{gradient:.0f}" for gradient in gradients))

    shapes = {name: carried_pulse(scheme, SHOWN_SITES) for name, scheme in SCHEMES.items()}
    errors = {
        name: [pulse_error(scheme, n) for n in PULSE_SITES] for name, scheme in SCHEMES.items()
    }
    for name, measured in errors.items():
        report(f"Carried pulse, {name}, by sites per unit length", PULSE_SITES, measured)
        print(f"  peak at {SHOWN_SITES} sites: {shapes[name][1].max():.2f}")

    draw_flow(straight, block)
    draw_advection(shapes, errors)
    draw_rounding(rounding)
    print(f"\nWrote the figures to {OUTPUT.relative_to(_ROOT)}")


if __name__ == "__main__":
    main()
