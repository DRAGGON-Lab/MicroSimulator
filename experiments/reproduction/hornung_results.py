"""Summarize absolute-time, per-recording transfer without fitting any coefficients."""

import argparse
import json
from pathlib import Path

import numpy as np
from hornung_channel import read_frozen
from inputs import save


def first_crossing(area, dt):
    matches = np.flatnonzero(np.asarray(area) >= 500.0)
    return float(matches[0] * dt) if matches.size else None


def summarize(evidence):
    original = read_frozen(evidence / "hornung-chamber.json", "chamber")
    current = json.loads((evidence / "predictive/hornung-chamber-cpu.json").read_text())
    if current.keys() != original.keys():
        raise ValueError("native results must cover every archived chamber movie")
    series = {}
    for name, obs in original.items():
        run = current[name]
        pred = np.asarray(run["native_area_um2"])
        truth = np.asarray(obs["observed_um2"])
        if pred.shape != truth.shape:
            raise ValueError(f"incomplete native movie {name}")
        dt = obs["interval_h"]
        i = round(16 / dt)
        series[name] = {
            "feed_uM": obs["feed_uM"],
            "native_rmse_um2": run["native_rmse_um2"],
            "historical_rmse_um2": obs["rmse_um2"],
            "final_predicted_to_measured_ratio": float(pred[-1] / truth[-1]),
            "time_nearest_16h": i * dt,
            "predicted_to_measured_ratio_nearest_16h": float(pred[i] / truth[i]),
            "hours_to_500_um2_native": first_crossing(pred, dt),
            "hours_to_500_um2_observed": first_crossing(truth, dt),
        }
    feeds = {}
    for feed in sorted({r["feed_uM"] for r in series.values()}):
        rows = [r for r in series.values() if r["feed_uM"] == feed]
        ratios = [r["final_predicted_to_measured_ratio"] for r in rows]
        feeds[feed] = {
            "movies": len(rows),
            "median_native_rmse_um2": float(np.median([r["native_rmse_um2"] for r in rows])),
            "median_historical_rmse_um2": float(
                np.median([r["historical_rmse_um2"] for r in rows])
            ),
            "final_ratio_range": [min(ratios), max(ratios)],
        }
    return {"feeds": feeds, "movies": series}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("evidence", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    save(args.output, summarize(args.evidence))
