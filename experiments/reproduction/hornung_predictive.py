"""Run the frozen PCA physiology against native channel and chamber measurements."""

import argparse
import json
import math
import time
from pathlib import Path

import microsimulator as ms
import numpy as np
from hornung_chamber import (
    LENGTH,
    OPENING,
    PORT_LENGTH,
    WIDTH,
    chamber_device,
    outline,
    seed_rods,
    simulate,
)
from hornung_channel import native_velocity, read_frozen, velocity
from hornung_founders import RADIUS
from inputs import save
from microsimulator.flow_reference import duct_grid

EVIDENCE = Path(__file__).parent / "evidence"


def channel_run(fit, backend, device_index):
    results = {}
    for feed in sorted({r["feed_uM"] for r in fit["series"].values()}):
        params = (fit["rate_per_h"], fit["scale_um"], fit["affinity_uM"])
        native, steps = native_velocity(feed, *params, backend=backend, device_index=device_index)
        reference = velocity(feed, *params)
        series = {
            name: float(np.mean(np.square(native - obs["velocity_um_h"])) ** 0.5)
            for name, obs in fit["series"].items()
            if obs["feed_uM"] == feed
        }
        results[feed] = dict(
            velocity_um_h=native.tolist(),
            stationary_steps=steps,
            max_reference_error_um_h=float(max(abs(native - reference))),
            recording_rmse_um_h=series,
        )
    return results


def chamber_grid(h, feed, diffusivity):
    nx, ny = round(WIDTH / h), round(LENGTH / h)
    if not np.allclose([nx * h, ny * h], [WIDTH, LENGTH]):
        raise ValueError("spacing must tile the chamber")
    # The finite-volume flux across the half-cell gap at an opening is
    # (2D/h²)(feed - c). A site-local affine reaction implements its exact
    # diagonal and source on the native implicit grid. All other faces are sealed.
    spec = duct_grid(nx, ny, 1, (h, h, 1.0))
    spec.origin = ms.Vec3(h / 2, PORT_LENGTH + h / 2, 0.5)
    spec.diffusion = [diffusivity]
    spec.integration = ms.SignalIntegrationKind.BACKWARD_EULER
    spec.solver.relative_tolerance = 1e-5
    spec.solver.max_iterations = int(np.ceil(14000 * (2 / h) ** 2))
    x = (np.arange(nx) + 0.5) * h
    sites = np.flatnonzero(abs(x - WIDTH / 2) < OPENING / 2)
    loss = np.zeros((nx, ny))
    loss[sites, 0] = loss[sites, -1] = 2 * diffusivity / h**2
    reaction = ms.SignalGridAffineReaction()
    reaction.loss_rates = loss.ravel().tolist()
    reaction.source_rates = (loss * feed).ravel().tolist()
    spec.reaction = reaction
    for name in ("y_lower", "y_upper"):
        bc = getattr(spec, name)
        bc.kind, bc.values = ms.GridBoundaryKind.NO_FLUX, []
        setattr(spec, name, bc)
    spec.validate()
    return spec


def inferred_yield(fit, diffusivity):
    """Biochemical volume / (µM µm³) from uniform full monolayer coverage."""
    length = 1.4
    projected = 2 * RADIUS * length + math.pi * RADIUS**2
    biochemical = math.pi * RADIUS**2 * (length + 2 * RADIUS)
    biomass_fraction = biochemical / (projected * 1.0)
    qmax = diffusivity * fit["affinity_uM"] / fit["scale_um"] ** 2
    return fit["rate_per_h"] * biomass_fraction / qmax


def initial_state(obs, founders, fit, backend, device_index, h, diffusivity, seed=42):
    sim = ms.Simulation(backend, device_index=device_index)
    feed = obs["feed_uM"]
    spec = chamber_grid(h, feed, diffusivity)
    sim.configure_signal_grid(spec, [feed] * spec.level_count)
    model_yield = inferred_yield(fit, diffusivity)
    sim.nutrient_growth = ms.NutrientGrowth(0, fit["affinity_uM"], model_yield)
    chamber_device().add_constraints(sim)
    rng = np.random.default_rng(seed)
    targets = seed_rods(sim, founders["xy_theta_length"], RADIUS, fit["rate_per_h"], rng)
    return sim, targets, rng, model_yield


def numerical_probe(obs, founders, fit, backend, device_index, h, diffusivity):
    available = {}
    for seconds in (1.0, 5.0, 60.0, 450.0):
        sim, _, _, _ = initial_state(obs, founders, fit, backend, device_index, h, diffusivity)
        before = np.array([c.length for c in sim.cells()])
        started = time.monotonic()
        sim.step(seconds / 3600, ms.ContactDynamicsParameters())
        duration = time.monotonic() - started
        growth = np.array([c.length for c in sim.cells()]) - before
        solve = sim.last_signal_solve_report
        available[seconds] = {
            "runtime_s": duration,
            "iterations": solve.iterations,
            "transport_solver": sim.last_nutrient_report.transport_solver,
            "specific_pole_growth_per_h": float(
                np.mean(np.log1p(growth / (before + 2 * RADIUS))) * 3600 / seconds
            ),
            "nutrient_range_uM": [min(sim.signal_levels), max(sim.signal_levels)],
        }
    return available


def chamber_run(
    obs,
    founders,
    fit,
    backend,
    device_index,
    h,
    steps_per_frame,
    limit,
    diffusivity,
    *,
    inspect=None,
    seed=42,
):
    sim, targets, rng, model_yield = initial_state(
        obs, founders, fit, backend, device_index, h, diffusivity, seed
    )
    dynamics = ms.ContactDynamicsParameters()
    count = min(limit, len(obs["observed_um2"])) if limit is not None else len(obs["observed_um2"])
    if count < 1 or steps_per_frame < 1:
        raise ValueError("positive frame and step counts required")
    areas = [outline(sim, obs)]
    if inspect is not None:
        inspect(sim)
    started = time.monotonic()
    peak_iterations = 0
    transport_solvers = set()
    for _frame in range(1, count):
        for _ in range(steps_per_frame):
            for rod in sim.cells():
                if rod.position.y < PORT_LENGTH or rod.position.y > PORT_LENGTH + LENGTH:
                    sim.remove_cell(rod.id)
                    del targets[rod.id]
                elif rod.length >= targets[rod.id] and rod.length >= 2 * RADIUS:
                    del targets[rod.id]
                    for child in sim.divide_equal(rod.id):
                        targets[child] = sim.cell(child).length + rng.uniform(1.4, 2.0)
            sim.step(obs["interval_h"] / steps_per_frame, dynamics)
            transport_solvers.add(sim.last_nutrient_report.transport_solver)
            peak_iterations = max(peak_iterations, sim.last_signal_solve_report.iterations)
        areas.append(outline(sim, obs))
        if inspect is not None:
            inspect(sim)
    errors = np.asarray(areas) - obs["observed_um2"][:count]
    frozen = np.asarray(obs["predicted_um2"][:count]) - obs["observed_um2"][:count]
    return {
        "feed_uM": obs["feed_uM"],
        "peak_grid_iterations": peak_iterations,
        "transport_solvers": sorted(transport_solvers),
        "backend": sim.backend_info.name,
        "device": sim.backend_info.device,
        "frames": count,
        "final_time_h": sim.time,
        "native_area_um2": areas,
        "native_rmse_um2": float(np.mean(errors**2) ** 0.5),
        "legacy_rmse_same_frames_um2": float(np.mean(frozen**2) ** 0.5),
        "final_observed_um2": obs["observed_um2"][count - 1],
        "final_cell_count": sim.cell_count,
        "initial_count": len(founders["xy_theta_length"]),
        "final_nutrient_range_uM": [min(sim.signal_levels), max(sim.signal_levels)],
        "D_um2_h": diffusivity,
        "Y_um3_per_uM_um3": model_yield,
        "grid_um": h,
        "steps_per_frame": steps_per_frame,
        "runtime_s": time.monotonic() - started,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", choices=("channel", "chamber", "founder-ablation", "probe"))
    p.add_argument("output", type=Path)
    p.add_argument("--backend", choices=("cpu", "metal", "cuda"), default="cpu")
    p.add_argument("--device-index", type=int, default=0)
    p.add_argument("--series", nargs="+", help="limit to named chamber movies")
    p.add_argument("--contrast", choices=("0.20", "0.25", "0.30"), default="0.25")
    p.add_argument("--spacing", type=float, default=2.0)
    p.add_argument("--steps-per-frame", type=int, default=4)
    p.add_argument("--max-frames", type=int, help="score a predeclared prefix of each movie")
    p.add_argument("--diffusivity", type=float, default=500.0, help="PCA diffusivity in µm²/s")
    p.add_argument("--evidence", type=Path, default=EVIDENCE)
    args = p.parse_args()
    fit = read_frozen(args.evidence / "hornung-channel.json", "channel")
    backend = ms.BackendKind[args.backend.upper()]
    if args.study == "channel":
        results = channel_run(fit, backend, args.device_index)
        save(
            args.output,
            {"backend": args.backend, "device_index": args.device_index, "feeds": results},
        )
    else:
        founders = json.loads((args.evidence / "predictive/hornung-founders.json").read_text())
        movies = read_frozen(args.evidence / "hornung-chamber.json", "chamber")
        results = {}
        for series in args.series or sorted(movies):
            if args.study == "probe":
                results[series] = numerical_probe(
                    movies[series],
                    founders[series][args.contrast],
                    fit,
                    backend,
                    args.device_index,
                    args.spacing,
                    args.diffusivity * 3600,
                )
                continue
            if args.study == "founder-ablation":
                obs = movies[series]
                limit = args.max_frames
                observed = np.array(obs["observed_um2"][:limit])
                pred = simulate(
                    {**obs, "observed_um2": observed},
                    obs["feed_uM"],
                    fit["rate_per_h"],
                    fit["scale_um"],
                    fit["affinity_uM"],
                    h=args.spacing,
                    steps_per_frame=args.steps_per_frame,
                    founders=founders[series][args.contrast]["xy_theta_length"],
                    backend=backend,
                    device_index=args.device_index,
                )
                results[series] = {
                    "predicted_um2": pred,
                    "rmse_um2": float(np.mean((observed - pred) ** 2) ** 0.5),
                    "legacy_rmse_same_frames_um2": float(
                        np.mean((observed - obs["predicted_um2"][:limit]) ** 2) ** 0.5
                    ),
                }
                print(series, results[series]["rmse_um2"], flush=True)
                continue
            results[series] = chamber_run(
                movies[series],
                founders[series][args.contrast],
                fit,
                backend,
                args.device_index,
                args.spacing,
                args.steps_per_frame,
                args.max_frames,
                args.diffusivity * 3600,
            )
            print(
                series,
                results[series]["final_time_h"],
                results[series]["native_rmse_um2"],
                flush=True,
            )
        save(args.output, results)
