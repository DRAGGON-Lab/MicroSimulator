"""Fit the width-averaged mobile-rod chamber at 500/800 µM, score the reserved feeds."""

import argparse
import csv
from pathlib import Path

import numpy as np
from chamber import chamber
from inputs import save, verified

FEEDS = (200, 500, 800, 1100)
X = 60 - 0.066 * np.arange(1, 871)
INTERIOR = (X >= 15) & (X <= 55)


def profiles(path):
    with path.open() as handle:
        rows = list(csv.reader(handle))
    values = np.asarray([r[1:] for r in rows[2:]], float)
    replicates = np.asarray(rows[1][1:], int)
    groups = []
    for rep in np.unique(replicates):
        block = values[:, replicates == rep]
        crossings = [np.max(X[:720][ch[:720] > 0.05]) for ch in block.T if (ch[:720] > 0.05).any()]
        avg = np.divide(
            np.nansum(block, axis=1),
            np.isfinite(block).sum(axis=1),
            out=np.full(len(X), np.nan),
            where=np.isfinite(block).any(axis=1),
        )
        groups.append((avg, crossings, block))
    return groups


def score(run, obs):
    avg, crossings, _ = obs
    pred = np.array(run["profile"], float)
    mask = INTERIOR & np.isfinite(avg)
    if np.count_nonzero(mask) < 100 or not np.isfinite(pred[mask]).all():
        raise ValueError("missing profile over the measured interior")
    return {
        "profile_rmse_per_h": np.mean((avg[mask] - pred[mask]) ** 2) ** 0.5,
        "depth_error_um": None
        if run["growth_depth_um"] is None
        else run["growth_depth_um"] - np.mean(crossings),
        "observed_growth_25": np.interp(25, X[mask][::-1], avg[mask][::-1]),
        "predicted_growth_25": np.interp(25, X[mask][::-1], pred[mask][::-1]),
    }


def run_study(data):
    measured = dict(zip(FEEDS, profiles(verified(data, "gradient.csv")), strict=True))
    independent = profiles(verified(data, "independent800.csv"))
    training, models = [], {}
    for stall in (None, 50.0, 200.0):
        for diffusion in (150.0, 300.0, 600.0):
            runs = [chamber(f, diffusion, stall, 42) for f in (500, 800)]
            loss = np.mean([score(r, measured[r["feed"]])["profile_rmse_per_h"] for r in runs])
            training.append({"stall": stall, "diffusion": diffusion, "loss": loss})
            models[stall, diffusion] = runs
    # Retain the best candidate within each model class; the reserved data never enter selection.
    classes = {}
    for label, use_load in (("nutrient", False), ("nutrient_and_load", True)):
        best = min(
            (v for v in training if (v["stall"] is not None) == use_load), key=lambda v: v["loss"]
        )
        d, stall = best["diffusion"], best["stall"]
        runs = list(models[stall, d])
        runs.extend(chamber(f, d, stall, 42) for f in (200, 1100))
        runs.extend(
            chamber(f, d, stall, seed)
            for seed in ((43, 44, 45, 46) if use_load else (43,))
            for f in FEEDS
        )
        if use_load:
            # Independently assess time, space, and initial-condition sensitivity.
            runs.extend(
                chamber(800, d, stall, 42, **params)
                for params in ({"dt_minutes": 1}, {"n": 60}, {"warm_minutes": 240})
            )
        for r in runs:
            r["score"] = score(r, measured[r["feed"]])
            if r["feed"] == 800:
                r["independent_scores"] = [score(r, o) for o in independent]
            if max(r["nutrient_balance_fraction"], r["biomass_balance_fraction"]) > 1e-4:
                raise RuntimeError("accepted simulation exceeded budget tolerance")
            # Archive the full predicted profile on a regular 1 µm grid.
            full = np.asarray(r.pop("profile"), float)[::-1]
            r.pop("samples_per_window")
            interpolated = np.interp(np.arange(4, 60), X[::-1], full)
            r["profile_per_h_at_4_to_59_um"] = [
                float(v) if np.isfinite(v) else None for v in interpolated
            ]
        classes[label] = {"fit": best, "runs": runs}

    def observed_summary(group):
        avg, cross, block = group
        grid = np.arange(4, 60)

        def sample(v):
            return [float(y) if np.isfinite(y) else None for y in np.interp(grid, X[::-1], v[::-1])]

        uncertainty = np.full((2, len(X)), np.nan)
        finite = np.isfinite(block).any(axis=1)
        uncertainty[:, finite] = np.nanquantile(block[finite], [0.1, 0.9], axis=1)
        return {
            "mean_depth_um": np.mean(cross),
            "chambers": block.shape[1],
            "detected_depths_um": cross,
            "depth_sd_um": np.std(cross, ddof=1),
            "profile_per_h_at_4_to_59_um": sample(avg),
            "chamber_p10_per_h": sample(uncertainty[0]),
            "chamber_p90_per_h": sample(uncertainty[1]),
        }

    return {
        "observed": {f: observed_summary(group) for f, group in measured.items()},
        "independent_800": [observed_summary(group) for group in independent],
        "training_grid": training,
        "models": classes,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("data", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    save(args.output, run_study(args.data))
