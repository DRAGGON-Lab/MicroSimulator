"""Locate early chamber errors in visible area, resolved objects and pole elongation."""

import argparse
import io
import json
import math
import zipfile
from collections import Counter, defaultdict
from itertools import pairwise
from pathlib import Path

import numpy as np
from hornung_chamber import footprint, visible_outline
from hornung_channel import read_frozen
from hornung_predictive import EVIDENCE, chamber_run
from inputs import INPUTS, save, verified
from microsimulator import BackendKind
from PIL import Image
from scipy import ndimage as ndi

FRAMES = 9  # First four hours, with the TIFF's actual acquisition interval.


def component_lengths(labels, dx):
    """Return projected major-axis extent only for plausible isolated rod silhouettes."""
    lengths = {}
    for i, box in enumerate(ndi.find_objects(labels), 1):
        yx = np.argwhere(labels[box] == i) * dx
        if len(yx) < 8:
            continue
        axes = np.linalg.eigh(np.cov(yx.T))[1]
        width, length = np.ptp(yx @ axes, axis=0) + dx
        if 0.55 <= width <= 1.50 and 1.2 <= length <= 3.6 and length >= 1.3 * width:
            lengths[i] = float(length)
    return lengths


def track_masks(masks, dx, dt):
    """Link only unique overlaps, including ineligible shapes in the merge/split check."""
    segments = defaultdict(list)
    counts, resolved = [], []
    previous = None
    active = {}
    for frame, mask in enumerate(masks):
        labels, count = ndi.label(mask)
        lengths = component_lengths(labels, dx)
        counts.append(count)
        resolved.append(len(lengths))
        links = {}
        if previous is not None:
            overlap = (previous > 0) & (labels > 0)
            pairs = np.unique(np.stack([previous[overlap], labels[overlap]], axis=1), axis=0)
            outgoing, incoming = Counter(pairs[:, 0]), Counter(pairs[:, 1])
            links = {
                j: active[i]
                for i, j in pairs
                if i in active and outgoing[i] == 1 and incoming[j] == 1
            }
        active = {j: links.get(j, (frame, j)) for j in lengths}
        for j, length in lengths.items():
            segments[active[j]].append((frame * dt, length))
        previous = labels
    rates = []
    for values in segments.values():
        if len(values) >= 3:
            time, length = np.array(values).T
            rates.append(float(np.polyfit(time, np.log(length), 1)[0]))
    return {
        "area_um2": [float(m.sum() * dx**2) for m in masks],
        "components": counts,
        "rod_shaped": resolved,
        "track_slopes_per_h": rates,
    }


# The lower, nearly horizontal founder in movie 165 remains distinct until frame 6.
# Manual centerline guides in original image pixels (x_left, y_left, x_right, y_right).
# Endpoints extend into the bright surround. The raw intensity locates the poles.
LOWER_FOUNDER_GUIDES = [
    (236, 367, 276, 369),
    (226, 350.5, 270, 351.5),
    (226, 351.5, 271, 350.7),
    (225, 352.5, 272, 350.0),
    (225, 352.5, 272, 349.7),
    (225, 353, 273, 349.8),
]


def intensity_length(image, guide, dx, fraction):
    x0, y0, x1, y1 = guide
    span = np.hypot(x1 - x0, y1 - y0)
    distance = np.linspace(0, span, math.ceil(10 * span) + 1)
    x, y = x0 + (x1 - x0) * distance / span, y0 + (y1 - y0) * distance / span
    profile = ndi.map_coordinates(image.astype(float), [y, x], order=1)
    low, high = np.quantile(profile, [0.1, 0.9])
    threshold = low + fraction * (high - low)
    middle = len(profile) // 2
    if profile[middle] >= threshold:
        raise ValueError("centerline guide misses the dark rod")
    left = np.flatnonzero(profile[:middle] >= threshold)
    right = np.flatnonzero(profile[middle:] >= threshold)
    if not len(left) or not len(right):
        raise ValueError("centerline guide does not bracket both poles")

    def crossing(i):
        return distance[i] + (
            (threshold - profile[i])
            / (profile[i + 1] - profile[i])
            * (distance[i + 1] - distance[i])
        )

    poles = np.array([crossing(left[-1]), crossing(middle + right[0] - 1)])
    xy = np.column_stack([x0 + (x1 - x0) * poles / span, y0 + (y1 - y0) * poles / span])
    return float(np.diff(poles)[0] * dx), xy.tolist()


def traced_founder(raw, dx, dt):
    output = {}
    with Image.open(io.BytesIO(raw)) as movie:
        for fraction in (0.35, 0.50, 0.65):
            lengths, poles = [], []
            for frame, guide in enumerate(LOWER_FOUNDER_GUIDES):
                movie.seek(frame)
                length, points = intensity_length(np.asarray(movie), guide, dx, fraction)
                lengths.append(length)
                poles.append(points)
            rate = np.polyfit(np.arange(len(lengths)) * dt, np.log(lengths), 1)[0]
            output[str(fraction)] = {
                "lengths_um": lengths,
                "poles_xy_px": poles,
                "rate_per_h": float(rate),
            }
    return output


def founder_figure(raw, row, target):
    """Show the raw exposures and intensity-derived pole positions at half contrast."""
    import matplotlib.pyplot as plt

    fig, axes = plt.subplots(3, 3, figsize=(7, 7), layout="constrained")
    with Image.open(io.BytesIO(raw)) as movie:
        for frame, ax in enumerate(axes.flat):
            movie.seek(frame)
            roi = np.asarray(movie)[317:383, 225:280]
            lo, hi = np.percentile(roi, [1, 97])
            ax.imshow(roi, cmap="gray", vmin=lo, vmax=hi, extent=(224.5, 279.5, 382.5, 316.5))
            if frame < len(LOWER_FOUNDER_GUIDES):
                poles = row["lower_founder_raw_profile"]["0.5"]["poles_xy_px"][frame]
                ax.plot(*np.array(poles).T, "o-", color="#31b4ac", lw=1.2, ms=3)
            if frame == 0:
                ax.plot([229, 229 + 1 / row["camera_pixel_um"]], [378, 378], color="black", lw=2)
                ax.text(229, 375, "1 µm", fontsize=9)
            count = row["visual_cell_count_by_frame"][frame]
            ax.set_title(f"{frame * row['interval_h']:.1f} h, {count} cells")
            ax.axis("off")
    fig.savefig(target, dpi=150)
    plt.close(fig)


def assess(data, backend, device_index, figure=None):
    observations = read_frozen(EVIDENCE / "hornung-chamber.json", "chamber")
    fit = read_frozen(EVIDENCE / "hornung-channel.json", "channel")
    founders = json.loads((EVIDENCE / "predictive/hornung-founders.json").read_text())
    result = {
        "backend": backend.name,
        "device_index": device_index,
        "archive_md5": INPUTS["GrowthChamberExperiments.zip"][1],
        "movies": {},
    }
    with zipfile.ZipFile(verified(data, "GrowthChamberExperiments.zip")) as archive:
        for name in sorted(n for n in archive.namelist() if n.endswith(".tif")):
            movie = Path(name).parent.name[-3:]
            obs = observations[movie]
            dx, dt = 2 * obs["pixel_um"], obs["interval_h"]
            raw = archive.read(name)
            row = {
                "feed_uM": obs["feed_uM"],
                "interval_h": dt,
                "camera_pixel_um": obs["pixel_um"],
                "observed": {},
            }
            for contrast in (0.20, 0.25, 0.30):
                masks = []
                with Image.open(io.BytesIO(raw)) as image:
                    footprint(
                        image,
                        movie,
                        contrast,
                        lambda _, __, m, masks=masks: masks.append(m),
                        max_frames=FRAMES,
                    )
                row["observed"][f"{contrast:.2f}"] = track_masks(masks, dx, dt)
            if not np.allclose(row["observed"]["0.25"]["area_um2"], obs["observed_um2"][:FRAMES]):
                raise ValueError(f"early masks disagree with scored archive in movie {movie}")
            simulated, cells = [], []

            def capture(sim, simulated=simulated, obs=obs, dx=dx, cells=cells):
                simulated.append(visible_outline(sim, obs, dx))
                cells.append({c.id: c.length + 2 * c.radius for c in sim.cells()})

            run = chamber_run(
                obs,
                founders[movie]["0.25"],
                fit,
                backend,
                device_index,
                2.0,
                4,
                FRAMES,
                500 * 3600,
                inspect=capture,
            )
            row["native"] = track_masks(simulated, dx, dt)
            row["native"]["device"] = run["device"]
            row["native"]["cells"] = [len(c) for c in cells]
            # Within-identity elongation excludes divisions and removals between observations.
            rates = [
                np.log(b[i] / a[i]) / dt for a, b in pairwise(cells) for i in a.keys() & b.keys()
            ]
            row["native"]["median_identity_interval_rate_per_h"] = float(np.median(rates))
            if movie == "165":
                row["visual_cell_count_by_frame"] = [2, 2, 3, 3, 3, 3, 4, 4, 4]
                row["lower_founder_raw_profile"] = traced_founder(raw, dx / 2, dt)
                # Compare only the two native founders, over the same time and before division.
                founders_by_id = {}
                for identity in cells[0]:
                    lengths = [state[identity] for state in cells[:6] if identity in state]
                    if len(lengths) >= 3:
                        rate = np.polyfit(np.arange(len(lengths)) * dt, np.log(lengths), 1)[0]
                        founders_by_id[identity] = {
                            "lengths_um": lengths,
                            "rate_per_h": float(rate),
                        }
                row["native_founders_before_division"] = founders_by_id
                counts_by_seed = {42: row["native"]["cells"]}
                for seed in range(43, 55):
                    counts = []
                    chamber_run(
                        obs,
                        founders[movie]["0.25"],
                        fit,
                        backend,
                        device_index,
                        2.0,
                        4,
                        FRAMES,
                        500 * 3600,
                        seed=seed,
                        inspect=lambda sim, counts=counts: counts.append(sim.cell_count),
                    )
                    counts_by_seed[seed] = counts
                row["native_counts_by_seed"] = counts_by_seed
                if figure is not None:
                    founder_figure(raw, row, figure)
            result["movies"][movie] = row
    if result["movies"].keys() != observations.keys():
        raise ValueError("missing source movies")
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("data", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--backend", required=True, choices=("cpu", "metal", "cuda"))
    p.add_argument("--device-index", type=int, default=0)
    p.add_argument("--founder-figure", type=Path, help="save annotated raw frames from movie 165")
    args = p.parse_args()
    save(
        args.output,
        assess(
            args.data, BackendKind[args.backend.upper()], args.device_index, args.founder_figure
        ),
    )
