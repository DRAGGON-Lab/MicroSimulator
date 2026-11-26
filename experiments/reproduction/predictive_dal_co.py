"""Score physically dimensioned glucose-growth predictions using the published observation model."""

import argparse
import csv
import hashlib
import json
import time
from pathlib import Path

import h5py
import microsimulator as ms
import numpy as np
from chamber import AFFINITY, DEPTH, HEIGHT, MAX_RATE, MOUTH, WIDTH, YIELD, tracked_chamber
from dal_co import FEEDS, INTERIOR, X
from inputs import save, verified
from microsimulator import _core
from scipy.stats import t

HERE = Path(__file__).resolve().parent
BASELINE = HERE / "evidence/dal-co.json"
PROTOCOL = HERE / "evidence/predictive/dal-co-protocol.md"


def table(path):
    with path.open(newline="") as f:
        rows = list(csv.reader(f))
    ids = np.array([r[1:] for r in rows[:2]], dtype=int)
    keys = list(zip(*ids, strict=True))
    if len(set(keys)) != len(keys) or [row[0] for row in rows[2:]] != [
        f"pixel {i}" for i in range(1, len(X) + 1)
    ]:
        raise ValueError(f"invalid chamber identities or pixel order in {path}")
    return ids, np.array([row[1:] for row in rows[2:]], dtype=float)


def weighted_profile(values, counts, sems):
    # The paper's gluAce_weightedMean.m drops a chamber-bin when any input is missing.
    valid = np.isfinite(values) & np.isfinite(counts) & np.isfinite(sems)
    if np.any(valid & ((counts <= 0) | (counts != np.floor(counts)) | (sems < 0))):
        raise ValueError("invalid sample count or standard error")
    n = np.where(valid, counts, 0.0)
    total = n.sum(axis=1, keepdims=True)
    w = np.divide(n, total, where=total > 0, out=np.zeros_like(n))
    mean = (w * np.where(valid, values, 0.0)).sum(axis=1)
    # This reproduces the paper's variance and Student critical-value convention exactly.
    sd = np.sqrt((w**2 * n * np.where(valid, sems, 0.0) ** 2).sum(axis=1))
    k = valid.sum(axis=1)
    # The deposited figure uses majorityOk, even though the released helper
    # computes that mask and then applies oneOk. Check all original MATLAB arrays.
    majority = k > values.shape[1] / 2
    mean[~majority] = np.nan
    width = np.full(len(mean), np.nan)
    ok = (k > 1) & majority
    width[ok] = t.ppf(0.975, k[ok] - 1) * sd[ok] / np.sqrt(k[ok])
    return mean, mean - width, mean + width, k


def observations(directory, name):
    labels, values = table(verified(directory, name + ".csv"))
    nc, counts = table(verified(directory, name + "-count.csv"))
    ns, sems = table(verified(directory, name + "-sem.csv"))
    if not np.array_equal(labels, nc) or not np.array_equal(labels, ns):
        raise ValueError("chamber identities disagree between the three tables")
    result = []
    for run in np.unique(labels[1]):
        cols = labels[1] == run
        block = values[:, cols].copy()
        block[720:] = np.nan  # optical halo, as cropped in the deposited Fig 2C script
        mean, lower, upper, k = weighted_profile(block, counts[:, cols], sems[:, cols])
        crossings = [X[ch > 0.05].max() for ch in block.T if (ch > 0.05).any()]
        # Resample whole chambers, preserving correlated depth windows within a track.
        # Hold the reported pixel support fixed across draws. A draw with no data
        # at any of those pixels cannot estimate the declared profile RMSE.
        rng = np.random.default_rng(417 + int(run))
        num = int(cols.sum())
        draws = rng.multinomial(num, np.full(num, 1 / num), size=1000)
        valid = np.isfinite(block) & np.isfinite(counts[:, cols]) & np.isfinite(sems[:, cols])
        w = np.where(valid, counts[:, cols], 0)
        total = draws @ w.T
        sums = draws @ (np.nan_to_num(block) * w).T
        bootstrap = np.divide(sums, total, out=np.full_like(sums, np.nan), where=total > 0)
        result.append(
            dict(
                run=int(run),
                mean=mean,
                bootstrap=bootstrap,
                lower=lower,
                upper=upper,
                k=k,
                crossings=np.array(crossings),
                chambers=int(cols.sum()),
            )
        )
    return result


def check_published(data, observations):
    with h5py.File(verified(data, "dataFig2C.mat"), "r") as file:
        published = {k: np.asarray(v).T.squeeze() for k, v in file["data"].items() if "mu" in k}
    max_error = {}
    for index, (feed, obs) in enumerate(zip(FEEDS, observations, strict=True)):
        name = f"Glu{feed}_muCell"
        pairs = (
            (obs["mean"], published[name + "_Y"]),
            (obs["lower"], published[name + "_ci_Y"][:, 0]),
            (obs["upper"], published[name + "_ci_Y"][:, 1]),
        )
        errors = []
        for actual, reference in pairs:
            np.testing.assert_allclose(actual, reference, atol=1e-8, rtol=0, equal_nan=True)
            errors.append(float(np.nanmax(abs(actual - reference))))
        np.testing.assert_allclose(obs["crossings"].mean(), published["gradD_mu005"][index])
        max_error[feed] = max(errors)
    return max_error


def score(profile, crossing, observation):
    use = INTERIOR & np.isfinite(observation["mean"])
    if not use.any() or not np.isfinite(profile[use]).all():
        raise ValueError("incomplete prediction on measured support")
    residual = profile[use] - observation["mean"][use]
    depth = observation["crossings"].mean()
    draws = observation["bootstrap"][:, use]
    draws = draws[np.isfinite(draws).all(axis=1)]
    boot_errors = np.sqrt(np.mean((draws - profile[use]) ** 2, axis=1))
    intervals = use & np.isfinite(observation["lower"]) & np.isfinite(observation["upper"])
    return {
        "acquisition": observation["run"],
        "chambers": observation["chambers"],
        "profile_bins": int(use.sum()),
        "profile_rmse_per_h": float(np.sqrt(np.mean(residual**2))),
        "profile_bias_per_h": float(np.mean(residual)),
        "chamber_bootstrap_rmse_interval_per_h": np.quantile(boot_errors, [0.025, 0.975]).tolist(),
        "chamber_bootstrap_draws_supported": len(draws),
        "profile_fraction_inside_published_interval": float(
            np.mean(
                (profile[intervals] >= observation["lower"][intervals])
                & (profile[intervals] <= observation["upper"][intervals])
            )
        )
        if intervals.any()
        else None,
        "observed_depth_um": float(depth),
        "depth_error_um": float(crossing - depth) if crossing is not None else None,
    }


def native_chamber(
    backend,
    feed,
    diffusion,
    stall,
    n=30,
    dt_minutes=2.0,
    seed=42,
    affinity=AFFINITY,
    volume_yield=YIELD,
    warm_minutes=120,
    device_index=0,
    width_bins=1,
):
    """Native nutrient transport in the full chamber, optionally resolved across its width."""
    with Path(_core.__file__).open("rb") as binary:
        binary_digest = hashlib.file_digest(binary, "sha256").hexdigest()
    sim = ms.Simulation(backend, device_index=device_index)
    spec = ms.SignalGridSpec()
    spec.signal_count = 1
    spec.shape.x, spec.shape.y = n, width_bins
    # Fixed exterior site at the mouth, reflecting wall half a bin beyond last site.
    h = DEPTH / (n + 0.5)
    dy = WIDTH / width_bins
    spec.origin = ms.Vec3(MOUTH + h, 10.0 + dy / 2, HEIGHT / 2)
    spec.spacing = ms.Vec3(h, dy, HEIGHT)
    spec.diffusion = [diffusion * 3600.0]
    spec.advection = [ms.Vec3(0, 0, 0)]
    spec.x_lower.kind = ms.GridBoundaryKind.FIXED
    spec.x_lower.values = [feed]
    spec.integration = ms.SignalIntegrationKind.BACKWARD_EULER
    spec.solver.relative_tolerance = 1e-6
    spec.solver.max_iterations = 40000
    sim.configure_signal_grid(spec, [float(feed)] * spec.site_count)
    sim.growth_law = ms.GrowthLaw.BIOMASS
    sim.nutrient_growth = ms.NutrientGrowth(
        signal=0, half_saturation=affinity, yield_volume=volume_yield
    )
    supplied = grown = drift = 0.0
    reserved = refunded = native_consumed = ledger_error = 0.0
    min_level = max_level = float(feed)
    dt = dt_minutes / 60
    begin = time.monotonic()

    def take_step(sim, params, cells):
        nonlocal supplied, grown, drift, min_level, max_level
        nonlocal reserved, refunded, native_consumed, ledger_error
        before = np.asarray(sim.signal_levels, dtype=float)
        sim.step(dt, params)
        after = sim.cells()
        levels = np.asarray(sim.signal_levels, dtype=float)
        if not np.isfinite(levels).all() or np.any(levels < 0):
            raise ValueError("native step returned invalid glucose concentration")
        min_level = min(min_level, float(levels.min()))
        max_level = max(max_level, float(levels.max()))
        # Books independently from the native lengths and finite-volume boundary stencil.
        gain = sum(
            np.pi * c.radius**2 * (c.length - b.length) for c, b in zip(after, cells, strict=True)
        )
        # Diffusion of the returned reservation has homogeneous reservoir values.
        # Its signed boundary correction and the first transport flux sum to
        # this flux evaluated on the final accepted field.
        flux = spec.diffusion[0] * dy * HEIGHT * dt / h * (feed - levels[:width_bins]).sum()
        drift += abs((levels - before).sum() * h * dy * HEIGHT + gain / volume_yield - flux)
        report = sim.last_nutrient_report
        reserved += report.reserved_amount
        refunded += report.refunded_amount
        native_consumed += report.consumed_amount
        ledger_error += abs(gain / volume_yield - report.consumed_amount)
        supplied += flux
        grown += gain
        return sim, after

    run = tracked_chamber(sim, take_step, stall, seed, dt_minutes, warm_minutes, MAX_RATE)
    run.update(
        binary_sha256=binary_digest,
        signal_solver=sim.last_nutrient_report.transport_solver,
        feed=feed,
        diffusion=diffusion,
        bins=n,
        width_bins=width_bins,
        half_saturation_uM=affinity,
        volume_yield=volume_yield,
        backend=backend.name,
        device=sim.backend_info.device,
        device_index=device_index,
        wall_seconds=time.monotonic() - begin,
        boundary_supply_uM_um3=supplied,
        reserved_uM_um3=reserved,
        refunded_uM_um3=refunded,
        consumed_uM_um3=native_consumed,
        realized_uptake_ledger_error_fraction=ledger_error / native_consumed,
        growth_um3=grown,
        minimum_glucose_uM=min_level,
        maximum_glucose_uM=max_level,
        nutrient_balance_fraction=drift / (grown / volume_yield),
        biomass_balance_fraction=abs(grown - run.pop("net_biomass")) / grown,
    )
    return run


def check_refinement(loaded, obs):
    mask = INTERIOR & np.isfinite(obs["lower"]) & np.isfinite(obs["upper"])
    profile_limit = float(np.sqrt(np.mean(((obs["upper"][mask] - obs["lower"][mask]) / 2) ** 2)))
    depth_limit = float(np.std(obs["crossings"], ddof=1))
    refinement = {"profile_rms_limit_per_h": profile_limit, "depth_limit_um": depth_limit}
    for name, key in (("time", (1, 30)), ("depth", (2, 60))):
        entry = {"status": "inconclusive"}
        if (2, 30) in loaded and key in loaded:
            coarse, bad_coarse = loaded[2, 30]
            fine, bad_fine = loaded[key]
            delta = (
                np.array(coarse["profile"], float)[mask] - np.array(fine["profile"], float)[mask]
            )
            profile_error = float(np.sqrt(np.mean(delta**2)))
            entry["profile_rms_per_h"] = profile_error
            if coarse["growth_depth_um"] is not None and fine["growth_depth_um"] is not None:
                depth_error = abs(coarse["growth_depth_um"] - fine["growth_depth_um"])
                entry["depth_delta_um"] = depth_error
                if not bad_coarse and not bad_fine:
                    entry["status"] = (
                        "pass"
                        if profile_error <= profile_limit and depth_error <= depth_limit
                        else "fail"
                    )
        refinement[name] = entry
    return refinement


def evaluate(data, output, result_paths):
    observations_sweep = observations(data, "gradient")
    published = check_published(data, observations_sweep)
    wt = observations(data, "independent800")
    sweep = dict(zip(FEEDS, observations_sweep, strict=True))
    baseline = json.loads(BASELINE.read_text())
    scores = []
    invalid = []
    loaded = {}
    primary = {}

    depth_samples = np.arange(15, 56)

    def samples(profile):
        estimates = np.interp(depth_samples, X[::-1], profile[::-1])
        return [round(v, 7) if np.isfinite(v) else None for v in estimates]

    def observed(obs):
        return {name: samples(obs[name]) for name in ("mean", "lower", "upper")}

    def record(label, run, profile, **parameters):
        feed = run["feed"]
        scores.append(
            {
                "model": label,
                "feed_uM": feed,
                "parameters": parameters,
                "prediction_depth_um": run["growth_depth_um"],
                "growth_per_h": samples(profile),
                "sweep": score(profile, run["growth_depth_um"], sweep[feed]),
                "WT_800": [score(profile, run["growth_depth_um"], obs) for obs in wt]
                if feed == 800
                else [],
            }
        )

    for label, entry in baseline["models"].items():
        for run in entry["runs"]:
            if (run["seed"], run["dt_minutes"], run["bins"], run["warm_minutes"]) != (
                42,
                2,
                30,
                120,
            ):
                continue
            # Legacy evidence retains 1 µm samples. Interpolate only over observed support.
            profile = np.interp(
                X, np.arange(4, 60), np.array(run["profile_per_h_at_4_to_59_um"], float)
            )
            record(
                "historical_" + label, run, profile, diffusion=run["diffusion"], stall=run["stall"]
            )
    for path in result_paths:
        run = json.loads(path.read_text())
        if "error" in run:
            invalid.append({"file": path.name, **run})
            continue
        rejection = []
        if (
            max(
                run["nutrient_balance_fraction"],
                run["biomass_balance_fraction"],
                run.get("realized_uptake_ledger_error_fraction", 0),
            )
            > 1e-4
        ):
            rejection.append("physical budget tolerance exceeded")
        if run["maximum_glucose_uM"] > run["feed"] * (1 + 1e-5):
            rejection.append("open chamber glucose exceeded the only reservoir")
        if (
            run["feed"] == 800
            and run["seed"] == 42
            and run["stall"] == 200
            and run["backend"].lower() == "cpu"
            and run["width_bins"] == 1
            and run["diffusion"] == 300
            and run["half_saturation_uM"] == AFFINITY
            and run["volume_yield"] == YIELD
        ):
            loaded[run["dt_minutes"], run["bins"]] = (run, bool(rejection))
        if rejection:
            invalid.append(
                {
                    "file": path.name,
                    "reasons": rejection,
                    **{
                        key: run[key]
                        for key in (
                            "backend",
                            "binary_sha256",
                            "signal_solver",
                            "wall_seconds",
                            "growth_depth_um",
                            "feed",
                            "bins",
                            "width_bins",
                            "dt_minutes",
                            "diffusion",
                            "stall",
                            "half_saturation_uM",
                            "volume_yield",
                            "maximum_glucose_uM",
                            "nutrient_balance_fraction",
                            "biomass_balance_fraction",
                        )
                    },
                }
            )
            continue
        profile = np.array(run["profile"], float)
        if (
            run["seed"] == 42
            and run["bins"] == 30
            and run["width_bins"] == 1
            and run["dt_minutes"] == 2
            and run["half_saturation_uM"] == AFFINITY
            and run["volume_yield"] == YIELD
        ):
            primary[run["feed"], run["diffusion"], run["stall"], run["backend"].lower()] = run
        record(
            "native",
            run,
            profile,
            **{
                k: run[k]
                for k in (
                    "device",
                    "reserved_uM_um3",
                    "refunded_uM_um3",
                    "consumed_uM_um3",
                    "realized_uptake_ledger_error_fraction",
                )
                if k in run
            },
            **{
                k: run[k]
                for k in (
                    "backend",
                    "device_index",
                    "binary_sha256",
                    "signal_solver",
                    "bins",
                    "width_bins",
                    "dt_minutes",
                    "seed",
                    "warm_minutes",
                    "diffusion",
                    "stall",
                    "half_saturation_uM",
                    "volume_yield",
                    "nutrient_balance_fraction",
                    "biomass_balance_fraction",
                    "minimum_glucose_uM",
                    "maximum_glucose_uM",
                    "growth_um3",
                    "boundary_supply_uM_um3",
                    "wall_seconds",
                )
            },
        )
    refinement = check_refinement(loaded, sweep[800])
    backend_pairs = []
    for (feed, diffusion, stall, backend), cpu in primary.items():
        if backend != "cpu":
            continue
        for device in ("metal", "cuda"):
            gpu = primary.get((feed, diffusion, stall, device))
            if gpu is None:
                continue
            delta = (
                np.asarray(cpu["profile"], float)[INTERIOR]
                - np.asarray(gpu["profile"], float)[INTERIOR]
            )
            cpu_depth, gpu_depth = cpu["growth_depth_um"], gpu["growth_depth_um"]
            backend_pairs.append(
                {
                    "feed_uM": feed,
                    "diffusion": diffusion,
                    "stall": stall,
                    "other_backend": device,
                    "interior_profile_rms_per_h": float(np.sqrt(np.mean(delta**2))),
                    "depth_delta_um": gpu_depth - cpu_depth
                    if gpu_depth is not None and cpu_depth is not None
                    else None,
                }
            )
    save(
        output,
        {
            "protocol_sha256": hashlib.sha256(PROTOCOL.read_bytes()).hexdigest(),
            "published_profile_max_abs_error": published,
            "sample_depths_um": depth_samples.tolist(),
            "observed_sweep_profiles_per_h": {f: observed(o) for f, o in sweep.items()},
            "observed_WT800_profiles_per_h": [observed(o) for o in wt],
            "scores": scores,
            "primary_backend_differences": backend_pairs,
            "loaded_cpu_800_refinement": refinement,
            "numerically_rejected_runs": invalid,
        },
    )


def run_suite(data, output_dir, backend, device_index):
    """Run the fixed study design and score each run that closes its budgets."""
    settings = json.loads((HERE / "evidence/predictive/dal-native-settings.json").read_text())
    base = settings["primary"]
    diagnostic = settings["diagnostics"]
    fixed = json.loads(BASELINE.read_text())["models"]
    cases = []
    for name, model in fixed.items():
        for feed in base["feeds_uM"]:
            cases.append((f"{name}-{feed}", feed, model["fit"], {}))
    if backend == ms.BackendKind.CPU:
        feed = diagnostic["feed_uM"]
        name = diagnostic["model"]
        for change in diagnostic["changes_one_at_a_time"]:
            change = dict(change)
            case_name = change.pop("name")
            params = dict(fixed[name]["fit"])
            params["diffusion"] *= change.pop("diffusion_scale", 1.0)
            change["volume_yield"] = YIELD * change.pop("volume_yield_scale", 1.0)
            if "half_saturation_uM" in change:
                change["affinity"] = change.pop("half_saturation_uM")
            if "bins" in change:
                change["n"] = change.pop("bins")
            cases.append((case_name, feed, params, change))
        repeats = diagnostic["seed_repeats"]
        for name, model in fixed.items():
            for feed in repeats["at_feeds_uM"]:
                for seed in repeats[name]:
                    cases.append((f"{name}-{feed}-seed-{seed}", feed, model["fit"], {"seed": seed}))
    output_dir.mkdir(parents=True, exist_ok=True)
    outputs = []
    for label, feed, fit, changes in cases:
        opts = dict(
            dt_minutes=base["dt_minutes"],
            warm_minutes=base["warm_minutes"],
            n=base["depth_bins"],
            width_bins=base["width_bins"],
            seed=base["seed"],
        )
        opts.update(changes)
        start = time.monotonic()
        try:
            result = native_chamber(
                backend, feed, fit["diffusion"], fit["stall"], device_index=device_index, **opts
            )
        except (ValueError, RuntimeError) as e:
            result = {
                "case": label,
                "backend": backend.name,
                "error": str(e),
                "wall_seconds": time.monotonic() - start,
            }
        output = output_dir / f"{backend.name.lower()}-{label}.json"
        save(output, result)
        outputs.append(output)
    evaluate(data, output_dir / f"scores-{backend.name.lower()}.json", outputs)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="mode", required=True)
    suite_p = sub.add_parser("suite")
    suite_p.add_argument("data", type=Path)
    suite_p.add_argument("output_dir", type=Path)
    suite_p.add_argument("--backend", choices=("cpu", "metal", "cuda"), default="cpu")
    suite_p.add_argument("--device-index", type=int, default=0)
    score_p = sub.add_parser("score")
    score_p.add_argument("data", type=Path)
    score_p.add_argument("output", type=Path)
    score_p.add_argument("runs", nargs="*", type=Path)
    run_p = sub.add_parser("simulate")
    run_p.add_argument("output", type=Path)
    run_p.add_argument("--feed", type=float, required=True)
    run_p.add_argument(
        "--class", dest="model", choices=("nutrient", "nutrient_and_load"), required=True
    )
    run_p.add_argument("--backend", choices=("cpu", "metal", "cuda"), default="cpu")
    run_p.add_argument("--device-index", type=int, default=0)
    run_p.add_argument("--bins", type=int, default=30)
    run_p.add_argument("--seed", type=int, default=42)
    run_p.add_argument("--diffusion", type=float, help="override D (µm²/s) for sensitivity")
    run_p.add_argument("--width-bins", type=int, default=1)
    run_p.add_argument("--half-saturation", type=float, default=AFFINITY)
    run_p.add_argument("--volume-yield", type=float, default=YIELD)
    run_p.add_argument("--dt-minutes", type=float, default=2.0)
    run_p.add_argument("--warm-minutes", type=int, default=120)
    args = p.parse_args()
    if args.mode == "suite":
        run_suite(
            args.data,
            args.output_dir,
            getattr(ms.BackendKind, args.backend.upper()),
            args.device_index,
        )
    elif args.mode == "score":
        evaluate(args.data, args.output, args.runs)
    else:
        params = json.loads(BASELINE.read_text())["models"][args.model]["fit"]
        run = native_chamber(
            getattr(ms.BackendKind, args.backend.upper()),
            args.feed,
            params["diffusion"] if args.diffusion is None else args.diffusion,
            params["stall"],
            n=args.bins,
            seed=args.seed,
            dt_minutes=args.dt_minutes,
            warm_minutes=args.warm_minutes,
            device_index=args.device_index,
            width_bins=args.width_bins,
            affinity=args.half_saturation,
            volume_yield=args.volume_yield,
        )
        save(args.output, run)
