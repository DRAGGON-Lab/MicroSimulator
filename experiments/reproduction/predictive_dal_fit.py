"""Fit native chamber models at 500/800 µM, save coefficients, then score other feeds and WT."""

import argparse
import hashlib
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import microsimulator as ms
import numpy as np
from inputs import save
from predictive_dal_co import (
    BASELINE,
    FEEDS,
    INTERIOR,
    check_refinement,
    native_chamber,
    observations,
    score,
)

TRAIN = (500, 800)
HOLDOUT = (200, 1100)


def run_case(case):
    f, d, stall, directory, dt, n = case
    path = directory / f"f{f}-D{d:g}-stall{stall}-dt{dt}-n{n}.json"
    run = native_chamber(ms.BackendKind.CPU, f, d, stall, n=n, dt_minutes=dt)
    save(path, run)
    return path


def qualified(run):
    return (
        run["nutrient_balance_fraction"] <= 1e-4
        and run["biomass_balance_fraction"] <= 1e-4
        and run["minimum_glucose_uM"] >= 0
        and run["maximum_glucose_uM"] <= run["feed"] * (1 + 1e-5)
    )


def fit(data, directory, frozen, workers):
    directory.mkdir(parents=True, exist_ok=True)
    # The previous study froze and executed this grid before this experiment.
    previous = json.loads(BASELINE.read_text())
    allowed = sorted(
        {(v["diffusion"], v["stall"]) for v in previous["training_grid"]},
        key=lambda v: (v[0], v[1] or 0),
    )
    measured = dict(zip(FEEDS, observations(data, "gradient"), strict=True))
    runs = {}
    cases = [(f, d, s, directory, 2, 30) for d, s in allowed for f in TRAIN]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for path in pool.map(run_case, cases):
            r = json.loads(path.read_text())
            runs[r["feed"], r["diffusion"], r["stall"]] = r
    candidates = []
    for d, s in allowed:
        losses = []
        for f in TRAIN:
            r = runs[f, d, s]
            if not qualified(r):
                break
            mask = INTERIOR & np.isfinite(measured[f]["mean"])
            residual = np.array(r["profile"], float)[mask] - measured[f]["mean"][mask]
            if not np.isfinite(residual).all():
                raise ValueError("incomplete prediction on calibration support")
            losses.append(float(np.sqrt(np.mean(residual**2))))
        candidates.append(
            {
                "diffusion": d,
                "stall": s,
                "profile_rmse_500_800_per_h": losses,
                "training_loss": float(np.mean(losses)) if len(losses) == 2 else None,
            }
        )
    selected = {}
    for cls, load in (("nutrient", False), ("nutrient_and_load", True)):
        eligible = [
            v
            for v in candidates
            if (v["stall"] is not None) == load and v["training_loss"] is not None
        ]
        if not eligible:
            raise ValueError(f"no physically accepted training set for {cls}")
        selected[cls] = min(eligible, key=lambda v: v["training_loss"])
    save(
        frozen,
        {
            "training_feeds_uM": TRAIN,
            "objective": "equal mean of each feed's profile RMSE over 15-55 µm",
            "solver": "native CPU direct line, 30 depth bins, 2 min",
            "candidates": candidates,
            "selected": selected,
            "binary_sha256": runs[500, allowed[0][0], allowed[0][1]]["binary_sha256"],
        },
    )


def predict(data, directory, frozen, output, workers):
    trained = json.loads(frozen.read_text())
    if tuple(trained["training_feeds_uM"]) != TRAIN:
        raise ValueError("unexpected training conditions")
    directory.mkdir(parents=True, exist_ok=True)
    sweep = dict(zip(FEEDS, observations(data, "gradient"), strict=True))
    wt = observations(data, "independent800")
    selected = trained["selected"]
    lookup = {(v["diffusion"], v["stall"]): name for name, v in selected.items()}
    cases = [(f, d, s, directory, 2, 30) for d, s in lookup for f in (200, 800, 1100)]
    params = selected["nutrient_and_load"]
    cases.extend(
        (800, params["diffusion"], params["stall"], directory, dt, n)
        for dt, n in ((1, 30), (2, 60))
    )
    refinements = {}
    outcomes = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for path in pool.map(run_case, cases):
            r = json.loads(path.read_text())
            f = r["feed"]
            if f == 800 and r["stall"] is not None:
                key = (r["dt_minutes"], r["bins"])
                refinements[key] = (r, not qualified(r))
                if key != (2, 30):
                    continue
            record = {
                "class": lookup[r["diffusion"], r["stall"]],
                "feed_uM": f,
                "nutrient_budget_fraction": r["nutrient_balance_fraction"],
                "biomass_budget_fraction": r["biomass_balance_fraction"],
                "maximum_uM": r["maximum_glucose_uM"],
                "binary_sha256": r["binary_sha256"],
                "wall_seconds": r["wall_seconds"],
                "passes_numerics": qualified(r),
            }
            if qualified(r):
                profile = np.array(r["profile"], float)
                record["predicted_depth_um"] = r["growth_depth_um"]
                if f in HOLDOUT:
                    record["sweep"] = score(profile, r["growth_depth_um"], sweep[f])
                if f == 800:
                    record["independent_800"] = [
                        score(profile, r["growth_depth_um"], o) for o in wt
                    ]
            outcomes.append(record)
    save(
        output,
        {
            "frozen_training_sha256": hashlib.sha256(frozen.read_bytes()).hexdigest(),
            "outcomes": outcomes,
            "loaded_model_refinement": check_refinement(refinements, sweep[800]),
        },
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("fit", "predict"))
    parser.add_argument("data", type=Path)
    parser.add_argument("runs", type=Path)
    parser.add_argument("frozen", type=Path)
    parser.add_argument("--predictions", type=Path)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if args.stage == "fit":
        fit(args.data, args.runs, args.frozen, args.workers)
    elif args.predictions is None:
        parser.error("predict requires --predictions")
    else:
        predict(args.data, args.runs, args.frozen, args.predictions, args.workers)
