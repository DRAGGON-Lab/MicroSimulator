#!/usr/bin/env python3
"""Validate the flow solvers against literature and exact solutions.

Runs the benchmark suite for both native flow solvers - the depth-averaged
Hele-Shaw closure (`Simulation.solve_depth_averaged_flow`) and the staggered
MAC Stokes-Brinkman solver (`Simulation.solve_resolved_flow`) - and for flow
with inertia (`Simulation.advance_inertial_flow`), and prints a table of
computed values against their references. Exits nonzero if any
benchmark exceeds its tolerance, so the script doubles as a CI gate.

The reference solutions and their citations live in
`python/tests/flow_reference.py`, so this script and the test suite measure
the same physics.

Usage: uv run python scripts/run_flow_benchmarks.py
       [--backend cpu|metal|cuda] [--device-index N] [--fine]
`--fine` doubles every benchmark's resolution to demonstrate mesh convergence.
"""

from __future__ import annotations

import argparse
import cmath
import math
import sys
import time
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from microsimulator import (
    BackendKind,
    DepthAveragedFlowParameters,
    ResolvedFlowParameters,
    SignalGridSpec,
    SignalGridVelocityField,
    Simulation,
    backend_available,
)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python" / "tests"))

from flow_reference import (
    CAVITY_EXTREMA_RE_100,
    SQUARE_DUCT_PEAK_TO_MEAN,
    cavity_extrema,
    centerline_value,
    conductance_error,
    duct_grid,
    offset_channel,
    pillar_pressure_drop,
    plane_poiseuille,
    round_pipe,
    site_index,
    startup_error,
    two_layer_brinkman,
    womersley_response,
)


@dataclass(frozen=True)
class Result:
    solver: str
    benchmark: str
    metric: str
    computed: float
    reference: float
    tolerance: float
    seconds: float

    @property
    def error(self) -> float:
        # A zero reference marks a benchmark whose computed value is itself an
        # error measure; the tolerance then bounds it absolutely.
        if self.reference == 0.0:
            return abs(self.computed)
        return abs(self.computed - self.reference) / abs(self.reference)

    @property
    def passed(self) -> bool:
        return self.error <= self.tolerance


def solve_stokes_field(
    simulation: Simulation,
    spec: SignalGridSpec,
    *,
    mean_inlet_speed: float,
    drag: Sequence[float] = (),
    tolerance: float,
) -> SignalGridVelocityField:
    """The resolved Stokes-Brinkman flow along y at a mean inlet speed."""

    parameters = ResolvedFlowParameters()
    parameters.mean_inlet_speed = mean_inlet_speed
    parameters.relative_tolerance = tolerance
    return simulation.solve_resolved_flow(spec, list(drag), parameters).field


def solve_flow_field(
    simulation: Simulation,
    spec: SignalGridSpec,
    *,
    mean_inlet_speed: float,
    mobility: Sequence[float] = (),
) -> SignalGridVelocityField:
    """The depth-averaged flow along y at a mean inlet speed."""

    parameters = DepthAveragedFlowParameters()
    parameters.mean_inlet_speed = mean_inlet_speed
    return simulation.solve_depth_averaged_flow(spec, list(mobility), parameters).field


def gap_mobility(spec: SignalGridSpec) -> list[float]:
    """The relative shallow-flow mobility of each site: (column gap / tallest gap)^2 in fluid."""

    dims = (spec.shape.x, spec.shape.y, spec.shape.z)
    fluid = np.ones(dims)
    if spec.obstacles:
        fluid = (np.asarray(spec.obstacles, dtype=np.uint8).reshape(dims) == 0).astype(np.float64)
    gaps = fluid.sum(axis=2, keepdims=True)
    return (fluid * (gaps / gaps.max()) ** 2).ravel().tolist()


def bench_plane_poiseuille_order(coarse: int, simulation: Simulation) -> list[Result]:
    results: list[Result] = []
    errors: list[float] = []
    for n in (coarse, coarse * 2):
        start = time.perf_counter()
        spec = duct_grid(n, 6, 1, (1.0 / n, 0.25, 1.0))
        field = solve_stokes_field(simulation, spec, mean_inlet_speed=1.0, tolerance=1.0e-6)
        profile = np.asarray(field.y_faces).reshape(n, 7, 1)[:, 3, 0]
        positions = (np.arange(n) + 0.5) / n
        exact = plane_poiseuille(positions)
        error = float(np.max(np.abs(profile - exact)) / np.max(exact))
        errors.append(error)
        results.append(
            Result(
                "stokes",
                f"plane Poiseuille n={n}",
                "max relative profile error",
                error,
                0.0,
                0.03 if n == coarse else 0.008,
                time.perf_counter() - start,
            )
        )
    order = math.log2(errors[0] / errors[1])
    results.append(
        Result(
            "stokes",
            "plane Poiseuille refinement",
            "observed convergence order",
            order,
            2.0,
            0.25,
            0.0,
        )
    )
    return results


def bench_square_duct(n: int, simulation: Simulation) -> Result:
    start = time.perf_counter()
    spec = duct_grid(n, 6, n, (1.0 / n, 0.25, 1.0 / n))
    field = solve_stokes_field(simulation, spec, mean_inlet_speed=1.0, tolerance=1.0e-6)
    cross = np.asarray(field.y_faces).reshape(n, 7, n)[:, 3, :]
    # Cell centers straddle the duct axis, so the peak is interpolated rather
    # than taken from the largest sample, which would understate it.
    ratio = centerline_value(cross) / float(cross.mean())
    return Result(
        "stokes",
        f"square duct (n={n})",
        f"u_max / u_mean (Shah & London: {SQUARE_DUCT_PEAK_TO_MEAN})",
        ratio,
        SQUARE_DUCT_PEAK_TO_MEAN,
        0.015 * (16.0 / n) ** 2,
        time.perf_counter() - start,
    )


def bench_two_layer_brinkman(coarse: int, simulation: Simulation) -> list[Result]:
    drag_value = 200.0
    results: list[Result] = []
    errors: list[float] = []
    for nz in (coarse, coarse * 2):
        start = time.perf_counter()
        spec = duct_grid(1, 6, nz, (1.0, 0.25, 1.0 / nz))
        drag = [0.0 if (z + 0.5) / nz < 0.5 else drag_value for _ in range(6) for z in range(nz)]
        field = solve_stokes_field(
            simulation,
            spec,
            mean_inlet_speed=1.0,
            drag=drag,
            tolerance=1.0e-6,
        )
        profile = np.asarray(field.y_faces).reshape(1, 7, nz)[0, 3, :]
        positions = (np.arange(nz) + 0.5) / nz
        # The solve rescales to the requested mean speed, so amplitude carries
        # no information: both profiles are compared at unit mean.
        exact = two_layer_brinkman(drag_value, positions)
        exact = exact / exact.mean()
        error = float(np.max(np.abs(profile / profile.mean() - exact)) / np.max(np.abs(exact)))
        errors.append(error)
        results.append(
            Result(
                "stokes",
                f"two-layer Brinkman (n={nz})",
                "max relative profile error vs exact ODE",
                error,
                0.0,
                0.01 if nz == coarse else 0.003,
                time.perf_counter() - start,
            )
        )
    results.append(
        Result(
            "stokes",
            "two-layer Brinkman refinement",
            "observed convergence order",
            math.log2(errors[0] / errors[1]),
            2.0,
            0.3,
            0.0,
        )
    )
    return results


def bench_hele_shaw_duct(scale: int, simulation: Simulation) -> Result:
    start = time.perf_counter()
    spec = duct_grid(4 * scale, 8 * scale, 3 * scale, (1.0, 1.0, 1.0))
    field = solve_flow_field(simulation, spec, mean_inlet_speed=5.0)
    error = float(max(abs(v - 5.0) for v in field.y_faces))
    return Result(
        "hele-shaw",
        "uniform duct",
        "max |u - mean| (exact plug flow)",
        error,
        0.0,
        5.0e-5,
        time.perf_counter() - start,
    )


def bench_hele_shaw_mobility_split(scale: int, simulation: Simulation) -> Result:
    start = time.perf_counter()
    columns, rows = 2 * scale, 6 * scale
    spec = duct_grid(columns, rows, 1, (1.0, 1.0, 1.0))
    mobility = [1.0 if x < columns // 2 else 3.0 for x in range(columns) for _ in range(rows)]
    field = solve_flow_field(simulation, spec, mean_inlet_speed=4.0, mobility=mobility)
    middle = rows // 2
    slow = field.y_faces[0 * (rows + 1) + middle]
    fast = field.y_faces[(columns - 1) * (rows + 1) + middle]
    return Result(
        "hele-shaw",
        "parallel channels",
        "flux ratio at mobility ratio 3 (exact 3)",
        fast / slow,
        3.0,
        1.0e-5,
        time.perf_counter() - start,
    )


def bench_cross_solver_consistency(scale: int, simulation: Simulation) -> Result:
    start = time.perf_counter()
    nx, ny, nz = 6 * scale, 10 * scale, 6 * scale
    spec = duct_grid(nx, ny, nz, (1.0 / scale, 1.0 / scale, 0.05 / scale))
    obstacles = [0] * (nx * ny * nz)
    for y in range(4 * scale, 6 * scale):
        for x in range(scale, 3 * scale):
            for z in range(nz):
                obstacles[site_index(spec, x, y, z)] = 1
    spec.obstacles = obstacles
    stokes_field = solve_stokes_field(simulation, spec, mean_inlet_speed=1.0, tolerance=1.0e-6)
    hele_shaw_field = solve_flow_field(
        simulation, spec, mean_inlet_speed=1.0, mobility=gap_mobility(spec)
    )

    def column_flux(values: list[float], x: int, fy: int) -> float:
        return sum(values[(x * (ny + 1) + fy) * nz + z] for z in range(nz))

    mid = ny // 2
    stokes_split = np.array([column_flux(stokes_field.y_faces, x, mid) for x in range(nx)])
    hele_shaw_split = np.array([column_flux(hele_shaw_field.y_faces, x, mid) for x in range(nx)])
    deviation = float(
        np.max(np.abs(stokes_split / stokes_split.sum() - hele_shaw_split / hele_shaw_split.sum()))
    )
    return Result(
        "cross-check",
        "thin-gap pillar",
        "max |flux-share difference| MAC vs Hele-Shaw",
        deviation,
        0.0,
        0.01,
        time.perf_counter() - start,
    )


def bench_stated_walls(scale: int, simulation: Simulation) -> list[Result]:
    """Walls that stand between sites, on grids that state their distance from them."""
    results: list[Result] = []

    def measured(
        benchmark: str, metric: str, value: float, reference: float, tolerance: float, start: float
    ) -> None:
        results.append(
            Result(
                "stokes",
                benchmark,
                metric,
                value,
                reference,
                tolerance,
                time.perf_counter() - start,
            )
        )

    start = time.perf_counter()
    coarse = conductance_error(simulation, offset_channel(16 * scale))
    fine = conductance_error(simulation, offset_channel(32 * scale))
    measured(
        f"channel between sites n={32 * scale}", "conductance error", fine, 0.0, 0.004, start
    )
    measured(
        "channel between sites refinement",
        "observed convergence order",
        math.log2(coarse / fine),
        2.0,
        0.3,
        start,
    )
    start = time.perf_counter()
    coarse = conductance_error(simulation, round_pipe(16 * scale))
    fine = conductance_error(simulation, round_pipe(32 * scale))
    measured(f"round pipe n={32 * scale}", "conductance error", fine, 0.0, 0.006, start)
    measured(
        "round pipe refinement",
        "observed convergence order",
        math.log2(coarse / fine),
        2.0,
        0.3,
        start,
    )
    start = time.perf_counter()
    reference = pillar_pressure_drop(simulation, 128 * scale)
    coarse = abs(pillar_pressure_drop(simulation, 16 * scale) / reference - 1.0)
    fine = abs(pillar_pressure_drop(simulation, 32 * scale) / reference - 1.0)
    measured(
        "round pillar refinement",
        "observed convergence order",
        math.log2(coarse / fine),
        2.0,
        0.3,
        start,
    )
    return results


def bench_inertial_flow(scale: int, simulation: Simulation) -> list[Result]:
    """Flow with inertia against its closed-form and spectral references."""
    results: list[Result] = []
    start = time.perf_counter()
    coarse = startup_error(simulation, 16 * scale, 0.0025)
    fine = startup_error(simulation, 32 * scale, 0.0025)
    elapsed = time.perf_counter() - start
    results.append(
        Result(
            "inertial",
            f"flow started between plates (n={32 * scale})",
            "max relative profile error vs series",
            fine,
            0.0,
            0.002,
            elapsed,
        )
    )
    results.append(
        Result(
            "inertial",
            "flow started between plates refinement",
            "observed convergence order",
            math.log2(coarse / fine),
            2.0,
            0.3,
            0.0,
        )
    )
    start = time.perf_counter()
    measured, exact = womersley_response(simulation, 16 * scale)
    elapsed = time.perf_counter() - start
    results.append(
        Result(
            "inertial",
            f"Womersley flow between plates (n={16 * scale})",
            "amplitude at the driving frequency",
            abs(measured),
            abs(exact),
            0.01,
            elapsed,
        )
    )
    results.append(
        Result(
            "inertial",
            f"Womersley flow between plates (n={16 * scale})",
            "phase error in degrees",
            math.degrees(abs(cmath.phase(measured / exact))),
            0.0,
            1.0,
            0.0,
        )
    )
    start = time.perf_counter()
    extrema = cavity_extrema(simulation, 32 * scale, 80.0)
    elapsed = time.perf_counter() - start
    names = ("least u on the vertical", "greatest v on the horizontal", "least v on the horizontal")
    for name, value, reference in zip(names, extrema[:3], CAVITY_EXTREMA_RE_100, strict=True):
        results.append(
            Result(
                "inertial",
                f"lid-driven cavity, Re 100 (n={32 * scale})",
                f"{name} centreline (Botella & Peyret)",
                value,
                reference,
                0.03 / scale**2,
                elapsed,
            )
        )
        elapsed = 0.0
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fine", action="store_true", help="double the benchmark resolutions")
    parser.add_argument(
        "--backend",
        choices=("cpu", "metal", "cuda"),
        default="cpu",
        help="native backend used for every flow solve",
    )
    parser.add_argument("--device-index", type=int, default=0)
    arguments = parser.parse_args()
    backends = {
        "cpu": BackendKind.CPU,
        "metal": BackendKind.METAL,
        "cuda": BackendKind.CUDA,
    }
    backend = backends[arguments.backend]
    if arguments.device_index < 0 or not backend_available(backend, arguments.device_index):
        parser.error(
            f"backend {arguments.backend!r} has no device at index {arguments.device_index}"
        )
    simulation = Simulation(backend, device_index=arguments.device_index)
    scale = 2 if arguments.fine else 1

    results: list[Result] = []
    results.extend(bench_plane_poiseuille_order(8 * scale, simulation))
    results.append(bench_square_duct(16 * scale, simulation))
    results.extend(bench_two_layer_brinkman(32 * scale, simulation))
    results.append(bench_hele_shaw_duct(scale, simulation))
    results.append(bench_hele_shaw_mobility_split(scale, simulation))
    results.append(bench_cross_solver_consistency(scale, simulation))
    results.extend(bench_stated_walls(scale, simulation))
    results.extend(bench_inertial_flow(scale, simulation))

    width = max(len(r.benchmark) for r in results)
    info = simulation.backend_info
    print(f"backend: {info.name} ({info.device}), device index {info.device_index}")
    print(
        f"{'solver':<11} {'benchmark':<{width}}  {'computed':>10} {'reference':>10} "
        f"{'error':>9} {'tol':>7} {'time':>7}  status"
    )
    failures = 0
    for r in results:
        status = "pass" if r.passed else "FAIL"
        if not r.passed:
            failures += 1
        print(
            f"{r.solver:<11} {r.benchmark:<{width}}  {r.computed:>10.5f} "
            f"{r.reference:>10.5f} {r.error:>9.5f} {r.tolerance:>7.3g} "
            f"{r.seconds:>6.2f}s  {status}   [{r.metric}]"
        )
    print(f"\n{len(results) - failures}/{len(results)} benchmarks passed")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
