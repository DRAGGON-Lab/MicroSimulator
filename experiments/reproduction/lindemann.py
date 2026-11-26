"""Score frozen Hornung physiology against Lindemann Fig. 5 population rates."""

import argparse
import hashlib
import math
from pathlib import Path

import numpy as np
from hornung_channel import read_frozen
from inputs import save
from PIL import Image

SOURCE = "https://pmc-oa-opendata.s3.amazonaws.com/PMC9064036.1/c9ra02454a-f5.jpg"
SHA256 = "f4c6caa11da0d324532c1a6ca24a948eb0f5fe7d5f27ad9d5a4d3ab5a4692183"
# Black population marker centers (x, y pixels, origin upper left) of this figure.
# Fig. 6 confirms independent replicate experiments up to 30 mM. The article
# reports inactivity at 50 and 100 mM. Its red curves come from Hornung.
MARKERS = {
    0.01: (114, 543),
    0.02: (160, 553),
    0.05: (220, 516),
    0.1: (265, 427),
    0.2: (311, 428),
    0.4: (356, 346),
    0.6: (383, 373),
    1.0: (416, 328),
    2.0: (462, 273),
    6.0: (534, 217),
    8.0: (553, 269),
    10.0: (567, 225),
    20.0: (613, 375),
    30.0: (640, 497),
    50.0: (673, 599),
    100.0: (718, 599),
}


def native_rate(feed, fit, backend, device_index):
    # The primary observable is a bulk perfused rate. A single cell in 1 µL
    # of medium approaches the same well-mixed, constant-feed limit. Its
    # compartment has no replenishment over this short numerical check.
    import microsimulator as ms
    from hornung_predictive import inferred_yield
    from microsimulator.flow_reference import duct_grid

    spec = duct_grid(1, 1, 1, (1000.0, 1000.0, 1000.0))
    for name in ("y_lower", "y_upper"):
        boundary = getattr(spec, name)
        boundary.kind, boundary.values = ms.GridBoundaryKind.NO_FLUX, []
        setattr(spec, name, boundary)
    spec.diffusion = [0.0]
    spec.integration = ms.SignalIntegrationKind.BACKWARD_EULER
    sim = ms.Simulation(ms.BackendKind[backend.upper()], device_index=device_index)
    sim.configure_signal_grid(spec, [feed])
    sim.nutrient_growth = ms.NutrientGrowth(0, fit["affinity_uM"], inferred_yield(fit, 500 * 3600))
    cell = ms.CellInit()
    cell.length, cell.radius, cell.growth_rate = 1.4, 0.43, fit["rate_per_h"]
    cid = sim.add_cell(cell)
    before = sim.cell(cid).length
    for _ in range(12):
        sim.step(1 / 120.0)
    after = sim.cell(cid).length
    return math.log(
        (after + 2 * cell.radius) / (before + 2 * cell.radius)
    ) / sim.time, sim.signal_levels[0]


def score(figure, fit, backend="cpu", device_index=0):
    if hashlib.sha256(figure.read_bytes()).hexdigest() != SHA256:
        raise ValueError("Fig. 5 image checksum differs from the digitized original")
    rows = []
    with Image.open(figure) as image:
        pixels = np.asarray(image.convert("RGB"))
    for dose, (x, y) in MARKERS.items():
        # Major ticks at (.01, 114), (100, 718) and (0, 599), (.5, 115).
        if abs(x - (114 + math.log10(dose / 0.01) * 151)) > 1.5:
            raise ValueError(f"marker calibration mismatch at {dose} mM")
        if max(pixels[y, x]) > 70:
            raise ValueError(f"missing dark marker at {dose} mM")
        mu = (599 - y) * 0.5 / (599 - 115)
        pred = fit["rate_per_h"] * dose / (dose + fit["affinity_uM"] / 1000)
        sensitivity = [
            rate * dose / (dose + affinity / 1000)
            for rate, _, affinity in fit["leave_one_series_out_rate_scale_affinity"].values()
        ]
        simulated, final_feed = native_rate(dose * 1000, fit, backend, device_index)
        group = "primary" if dose > 0.05 else "spatial_gradient"
        rows.append(
            {
                "feed_mM": dose,
                "group": group,
                "observed_rate_per_h": mu,
                "native_rate_per_h": simulated,
                "final_external_uM": final_feed,
                "predicted_rate_per_h": pred,
                "residual_per_h": pred - mu,
                "training_leave_one_out_range_per_h": [min(sensitivity), max(sensitivity)],
                "observed_population_doubling_h": math.log(2) / mu if mu > 0 else None,
                "predicted_population_doubling_h": math.log(2) / pred,
            }
        )
    errors = [r["residual_per_h"] for r in rows if r["group"] == "primary"]
    observed_feeds = [s["feed_uM"] / 1000 for s in fit["series"].values()]
    overlap = [
        r["residual_per_h"]
        for r in rows
        if r["group"] == "primary" and min(observed_feeds) <= r["feed_mM"] <= max(observed_feeds)
    ]
    return {
        "descriptive_rmse_within_original_channel_feed_range_per_h": float(
            np.mean(np.square(overlap)) ** 0.5
        ),
        "doi": "10.1039/C9RA02454A",
        "backend": backend,
        "device_index": device_index,
        "native_primary_rmse_per_h": float(
            np.mean(
                [
                    (r["native_rate_per_h"] - r["observed_rate_per_h"]) ** 2
                    for r in rows
                    if r["group"] == "primary"
                ]
            )
            ** 0.5
        ),
        "source": SOURCE,
        "sha256": SHA256,
        "observable": (
            "Population growth rate from the authors' generation times. "
            "log(2)/rate gives the implied population doubling time."
        ),
        "digitization_precision_per_h": 2 * 0.5 / (599 - 115),
        "primary_rule": (
            "Feed above 0.05 mM (authors' spatial-gradient range excluded). "
            "Equal weight per independent concentration summary. No refitting."
        ),
        "primary_rmse_per_h": float(np.mean(np.square(errors)) ** 0.5),
        "primary_mae_per_h": float(np.mean(np.abs(errors))),
        "rows": rows,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("figure", type=Path)
    p.add_argument("channel", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--backend", choices=("cpu", "metal", "cuda"), default="cpu")
    p.add_argument("--device-index", type=int, default=0)
    args = p.parse_args()
    save(
        args.output,
        score(args.figure, read_frozen(args.channel, "channel"), args.backend, args.device_index),
    )
