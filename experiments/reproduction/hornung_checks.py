"""Check chamber footprint extraction and numerical sensitivity at both PCA feeds."""

import argparse
import io
import json
import zipfile
from pathlib import Path

import numpy as np
from hornung_chamber import footprint, simulate
from inputs import save, verified
from PIL import Image, ImageDraw
from scipy.ndimage import binary_erosion


def crossing(values, dt, threshold=500):
    hits = np.flatnonzero(np.asarray(values) >= threshold)
    return float(hits[0] * dt) if len(hits) else None


def run(data, evidence):
    fit = json.loads((evidence / "hornung-channel.json").read_text())
    chambers = json.loads((evidence / "hornung-chamber.json").read_text())
    summary = {}
    # Each row shows the same movie in the first, middle and final frames.
    panel = Image.new("RGB", (3 * 184, 10 * 134 + 22), "white")
    draw = ImageDraw.Draw(panel)
    for col, label in enumerate(("First frame", "Middle frame", "Last frame")):
        draw.text((col * 184 + 12, 3), label, fill="black")
    with zipfile.ZipFile(verified(data, "GrowthChamberExperiments.zip")) as z:
        for row, name in enumerate(sorted(s for s in z.namelist() if s.endswith(".tif"))):
            series = Path(name).parent.name[-3:]
            obs = chambers[series]
            result = {
                "reference_end_um2": obs["predicted_um2"][-1],
                "reference_rmse_um2": obs["rmse_um2"],
            }
            raw = z.read(name)
            with Image.open(io.BytesIO(raw)) as im:
                frames = (0, im.n_frames // 2, im.n_frames - 1)

                def inspect(t, image, mask, frames=frames, row=row):
                    if t not in frames:
                        return
                    lo, hi = np.percentile(image, [1, 99])
                    gray = np.uint8(255 * np.clip((image - lo) / max(1.0, hi - lo), 0, 1))
                    rgb = np.repeat(gray[:, :, None], 3, axis=2)
                    rgb[mask & ~binary_erosion(mask)] = [255, 65, 52]
                    thumb = Image.fromarray(rgb)
                    thumb.thumbnail((178, 114))
                    panel.paste(thumb, (frames.index(t) * 184 + 6, row * 134 + 22))

                result_default = footprint(im, series, inspect=inspect)
                if not np.array_equal(result_default["observed_um2"], obs["observed_um2"]):
                    raise ValueError("segmentation differs from scored archive")
            draw.text((6, row * 134 + 137), f"nd143_xy{series}", fill="black")
            for label in ("observed", "predicted"):
                result[f"{label}_hours_to_500"] = crossing(obs[f"{label}_um2"], obs["interval_h"])
            if series in ("009", "165"):
                args = (obs, obs["feed_uM"], fit["rate_per_h"], fit["scale_um"], fit["affinity_uM"])
                for label, params in (
                    ("halved_step", {"steps_per_frame": 8}),
                    ("halved_spacing", {"h": 1.0}),
                ):
                    pred = simulate(*args, **params)
                    result[label] = {
                        "end_area_um2": pred[-1],
                        "rmse_um2": np.mean((np.array(pred) - obs["observed_um2"]) ** 2) ** 0.5,
                    }
                for contrast in (0.20, 0.30):
                    with Image.open(io.BytesIO(raw)) as im:
                        other = footprint(im, series, contrast=contrast)["observed_um2"]
                    result[f"contrast_{contrast:.2f}"] = {
                        "end_area_um2": other[-1],
                        "hours_to_500": crossing(other, obs["interval_h"]),
                    }
            summary[series] = result
    save(evidence / "hornung-checks.json", summary)
    panel.save(evidence / "hornung-footprints.png")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("evidence", type=Path)
    args = parser.parse_args()
    run(args.data, args.evidence)
