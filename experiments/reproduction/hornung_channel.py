"""Fit Hornung channel physiology on the 390 µM experiments and score frozen predictions."""

import argparse
import hashlib
import json
import re
import zipfile
from pathlib import Path

import numpy as np
from inputs import save, verified
from microsimulator import (
    BackendKind,
    GridBoundaryKind,
    SignalGridAffineReaction,
    SignalIntegrationKind,
    Simulation,
)
from microsimulator.flow_reference import duct_grid
from PIL import Image
from scipy.integrate import cumulative_trapezoid
from scipy.linalg import solve_banded
from scipy.optimize import least_squares

DISTANCE = np.arange(1, 29, dtype=float)
HALF_LENGTH = 37.5
SERIES = {
    "nd004_series1": 97.5,
    "nd004_series2": 97.5,
    "nd004_series3": 97.5,
    "nd004_series4": 390.0,
    "nd004_series5": 390.0,
    "nd004_series6": 390.0,
    "nd004_series7": 585.0,
    "nd004_series8": 585.0,
    "nd112_series2": 48.75,
    "nd112_series3": 48.75,
    "nd112_series7": 585.0,
    "nd112_series8": 585.0,
}


# Historical evidence used as the fixed calibration and the absolute-time
# comparison. New native fits and predictions are written separately.
FROZEN_SHA256 = {
    "channel": "75bf57c05eda23729a1d8e9e35e20f2fb06d0d2122c18015e1ad48dd156645cb",
    "chamber": "1fd743d639794dec250cdfa258c03bbb1b7e6153dfc92a23a64b3c9c92ebdf62",
}


def read_frozen(path, study):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != FROZEN_SHA256[study]:
        raise ValueError(f"{study} evidence differs from the frozen calibration")
    return json.loads(raw)


def calibration(image):
    info = dict(line.split("=", 1) for line in image.tag_v2[270].splitlines() if "=" in line)
    if info.get("unit") != "micron" or image.tag_v2[282] != image.tag_v2[283]:
        raise ValueError("expected equal spatial calibration in microns")
    return 1 / float(image.tag_v2[282]), float(info["finterval"]) / 3600


def observe(archive, series):
    files = [s for s in archive.namelist() if s.split("/")[1:2] == [series]]
    (movie,) = (s for s in files if s.endswith(".tif"))
    with archive.open(movie) as stream, Image.open(stream) as image:
        pixel, interval = calibration(image)
        height = image.height
        if not 74 < height * pixel < 84:
            raise ValueError(f"unexpected channel orientation in {movie}")
    fields = sorted(s for s in files if Path(s).name.startswith("step2") and s.endswith(".dat.nmt"))
    if not fields:
        raise ValueError(f"missing final displacement fields for {series}")
    profiles = []
    fractions = []
    for name in fields:
        frames = re.search(r"(\d+)TO(\d+)\.dat\.nmt$", name)
        if frames is None:
            raise ValueError(f"missing time indices in {name}")
        elapsed = (int(frames[2]) - int(frames[1])) * interval
        with archive.open(name) as f:
            data = np.loadtxt(f, usecols=(1, 3, 15))
        y, v, flags = data.T
        good = (flags == 0) & np.isfinite(v)
        levels, indices = np.unique(y, return_inverse=True)
        count = np.bincount(indices[good], minlength=len(levels))
        valid = count > 0
        mean = (
            np.bincount(indices[good], weights=v[good], minlength=len(levels))[valid] / count[valid]
        )
        mean *= pixel / elapsed
        x = (levels[valid] - (height - 1) / 2) * pixel
        if min(x) > -DISTANCE[-1] or max(x) < DISTANCE[-1]:
            raise ValueError("incomplete central profile")
        profiles.append((np.interp(DISTANCE, x, mean) - np.interp(-DISTANCE, x, mean)) / 2)
        fractions.append(float(good.mean()))
    return {
        "feed_uM": SERIES[series],
        "pairs": len(fields),
        "pixel_um": pixel,
        "frame_interval_h": interval,
        "valid_vector_fraction": np.mean(fractions),
        "velocity_um_h": np.mean(profiles, axis=0).tolist(),
    }


def velocity(feed, rate, scale, affinity, nodes=151):
    # Center node has symmetry; the final node lies on the feed boundary.
    x = np.linspace(0, HALF_LENGTH, nodes)
    k = (scale / (x[1] - x[0])) ** 2
    c = np.zeros(nodes - 1)
    for _ in range(64):
        diag = 2 * k + 1 / (1 + c) ** 2
        mat = np.zeros((3, len(c)))
        mat[0, 1:] = -k
        mat[0, 1] = -2 * k
        mat[1] = diag
        mat[2, :-1] = -k
        right = np.r_[c[1:], feed / affinity]
        left = np.r_[c[1], c[:-1]]
        delta = solve_banded((1, 1), mat, k * (left + right - 2 * c) - c / (1 + c))
        c += delta
        if np.max(abs(delta)) < 1e-9:
            all_c = np.r_[c, feed / affinity]
            return np.interp(
                DISTANCE, x, rate * cumulative_trapezoid(all_c / (1 + all_c), x, initial=0)
            )
    raise RuntimeError("steady channel nutrient calculation did not converge")


def native_velocity(feed, rate, scale, affinity, n=100, *, backend=BackendKind.CPU, device_index=0):
    # A native fixed ghost site lies one grid spacing from the first unknown.
    # The center has no flux half a spacing beyond the last cell center.
    h = HALF_LENGTH / (n + 0.5)
    spec = duct_grid(1, n, 1, (1.0, h, 1.0))
    spec.y_lower.values = [feed / affinity]
    spec.y_upper.kind = GridBoundaryKind.NO_FLUX
    spec.y_upper.values = []
    spec.integration = SignalIntegrationKind.BACKWARD_EULER
    spec.solver.relative_tolerance = 1e-7
    sim = Simulation(backend, device_index=device_index)
    sim.configure_signal_grid(spec, [feed / affinity] * n)
    rx = SignalGridAffineReaction()
    rx.source_rates = [0.0] * n
    for step in range(1000):
        old = np.array(sim.signal_levels)
        rx.loss_rates = (1 / (scale**2 * (1 + old))).tolist()
        sim.set_signal_reaction(rx)
        sim.step(15.0)  # pseudo-time with unit diffusivity; only the stationary field is scored
        c = np.array(sim.signal_levels)
        if np.max(abs(c - old)) < 2e-6:
            v = np.r_[0.0, np.cumsum(rate * c[::-1] / (1 + c[::-1])) * h]
            return np.interp(DISTANCE, h * np.arange(n + 1), v), step + 1
    raise RuntimeError("native steady channel did not converge")


def study(data, *, backend=BackendKind.CPU, device_index=0):
    with zipfile.ZipFile(verified(data, "GrowthChannelExperiments.zip")) as archive:
        records = {series: observe(archive, series) for series in SERIES}
    training = {name: r["velocity_um_h"] for name, r in records.items() if r["feed_uM"] == 390}

    def fit_series(rows):
        def residual(p):
            return (velocity(390, *p) - np.asarray(rows)).ravel()

        fit = least_squares(
            residual, [0.25, 4.0, 20.0], bounds=([0.02, 1.0, 1.0], [1.0, 15.0, 150.0]), xtol=1e-11
        )
        if not fit.success:
            raise RuntimeError(fit.message)
        return fit

    fit = fit_series(list(training.values()))
    leave_one_out = {
        name: fit_series([v for k, v in training.items() if k != name]).x.tolist()
        for name in training
    }
    native_checks = {}
    for feed in sorted(set(SERIES.values())):
        v, steps = native_velocity(feed, *fit.x, backend=backend, device_index=device_index)
        error = np.max(abs(v - velocity(feed, *fit.x)))
        if error > 0.01:
            raise RuntimeError(f"native channel profile differs by {error} µm/h")
        native_checks[feed] = {
            "max_reference_error_um_h": error,
            "steps": steps,
            "velocity_um_h": v.tolist(),
        }
    for r in records.values():
        pred = np.array(native_checks[r["feed_uM"]]["velocity_um_h"])
        r["predicted_um_h"] = pred.tolist()
        r["rmse_um_h"] = np.mean((pred - r["velocity_um_h"]) ** 2) ** 0.5
    return {
        "distance_um": DISTANCE.tolist(),
        "rate_per_h": fit.x[0],
        "scale_um": fit.x[1],
        "affinity_uM": fit.x[2],
        "fit_active_bounds": fit.active_mask.tolist(),
        "native_stationary": native_checks,
        "leave_one_series_out_rate_scale_affinity": leave_one_out,
        "grid_refinement_max_um_h": max(
            np.max(abs(velocity(f, *fit.x) - velocity(f, *fit.x, nodes=301)))
            for f in set(SERIES.values())
        ),
        "series": records,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("data", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--backend", choices=["cpu", "metal", "cuda"], default="cpu")
    p.add_argument("--device-index", type=int, default=0)
    args = p.parse_args()
    save(
        args.output,
        study(args.data, backend=BackendKind[args.backend.upper()], device_index=args.device_index),
    )
