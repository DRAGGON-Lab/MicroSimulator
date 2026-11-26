"""Reconstruct a feasible set of founder capsules from a single phase-contrast mask."""

import argparse
import zipfile
from pathlib import Path

import numpy as np
from hornung_chamber import LENGTH, WIDTH, footprint
from inputs import save, verified
from PIL import Image
from scipy import ndimage as ndi
from scipy.signal import correlate

RADIUS = 0.43


def endpoints(rod):
    midpoint = np.array(rod[:2])
    half_axis = np.array([np.cos(rod[2]), np.sin(rod[2])]) * rod[3] / 2
    return midpoint - half_axis, midpoint + half_axis


def segment_distance(first, second):
    """Minimum distance of two closed planar segments, including intersecting axes."""
    a, b = endpoints(first)
    c, d = endpoints(second)
    u, v = b - a, d - c

    def cross(x, y):
        return x[0] * y[1] - x[1] * y[0]

    denom = cross(u, v)
    if abs(denom) > 1e-12:
        t, s = cross(c - a, v) / denom, cross(c - a, u) / denom
        if 0 <= t <= 1 and 0 <= s <= 1:
            return 0.0

    def point_distance(point, start, direction):
        t = np.clip(np.dot(point - start, direction) / np.dot(direction, direction), 0, 1)
        return np.linalg.norm(point - (start + t * direction))

    return min(
        point_distance(a, c, v),
        point_distance(b, c, v),
        point_distance(c, a, u),
        point_distance(d, a, u),
    )


def templates(spacing):
    # Search one-cell outlines spanning projected lengths 1.46 to 3.06 µm.
    for length in (1.4, 1.0, 1.8, 0.6, 2.2):
        span = int(np.ceil((length / 2 + RADIUS) / spacing))
        y, x = np.mgrid[-span : span + 1, -span : span + 1] * spacing
        for theta in np.arange(12) * np.pi / 12:
            ax, ay = np.cos(theta), np.sin(theta)
            along = np.clip(ax * x + ay * y, -length / 2, length / 2)
            mask = (x - along * ax) ** 2 + (y - along * ay) ** 2 <= RADIUS**2
            yield length, theta, mask


def fit_capsules(mask, spacing, origin):
    """Greedily minimize pixel mismatches with strictly nonoverlapping rods."""
    if not np.any(mask):
        raise ValueError("a nonempty first-frame mask is required")
    # Fit connected components in tight crops. This preserves the original pixel grid.
    labels, _ = ndi.label(mask)
    pieces = []
    for index, bounds in enumerate(ndi.find_objects(labels), 1):
        ys, xs = bounds
        pieces.append((labels[bounds] == index, ys.start, xs.start))
    rods = []
    predicted = np.zeros_like(mask)
    bank = list(templates(spacing))
    for component, yoff, xoff in pieces:
        pad = max(template.shape[0] // 2 for _, _, template in bank)
        target = np.pad(component, pad)
        covered = np.zeros_like(target)
        yy, xx = np.nonzero(target)
        # Correlation scores on target pixels are invariant for remaining candidates:
        # two accepted continuous capsules cannot cover a shared pixel center.
        candidates = []
        for length, theta, template in bank:
            scores = np.rint(
                correlate(target.astype(float), template.astype(float), mode="same", method="fft")[
                    yy, xx
                ]
            ).astype(int)
            gain = 2 * scores - template.sum()
            for row in np.flatnonzero(gain > 0):
                y, x = int(yy[row]), int(xx[row])
                rod = (
                    (x + xoff - pad + 0.5) * spacing - origin[0],
                    (y + yoff - pad + 0.5) * spacing - origin[1],
                    theta,
                    length,
                )
                candidates.append((gain[row], rod, y, x, template))
        candidates.sort(key=lambda candidate: -candidate[0])
        for _, rod, y, x, template in candidates:
            if covered[y, x]:
                continue
            a, b = endpoints(rod)
            if np.any(np.minimum(a, b) < RADIUS) or np.any(
                np.maximum(a, b) > np.array([WIDTH, LENGTH]) - RADIUS
            ):
                continue
            if any(
                segment_distance(rod, other) < 2 * RADIUS + 1e-5
                for other in rods
                if np.hypot(rod[0] - other[0], rod[1] - other[1])
                <= (rod[3] + other[3]) / 2 + 2 * RADIUS + 1e-5
            ):
                continue
            rods.append(rod)
            span = template.shape[0] // 2
            covered[y - span : y + span + 1, x - span : x + span + 1] |= template
        # Count capsule pixels that protrude beyond the segmented component.
        yl, xl = max(0, yoff - pad), max(0, xoff - pad)
        yh = min(mask.shape[0], yoff - pad + covered.shape[0])
        xh = min(mask.shape[1], xoff - pad + covered.shape[1])
        predicted[yl:yh, xl:xh] |= covered[
            yl - yoff + pad : yh - yoff + pad, xl - xoff + pad : xh - xoff + pad
        ]
    if not rods:
        raise ValueError("no physical capsule could be resolved in the first image")
    return {
        "xy_theta_length": [list(rod) for rod in rods],
        "pixel_um": spacing,
        "segmented_um2": float(mask.sum() * spacing**2),
        "rasterized_um2": float(predicted.sum() * spacing**2),
        "intersection_over_union": float((predicted & mask).sum() / (predicted | mask).sum()),
        "maximum_overlap_um": max(
            [0.0]
            + [2 * RADIUS - segment_distance(a, b) for i, a in enumerate(rods) for b in rods[:i]]
        ),
    }


def reconstruct(data):
    result = {}
    with zipfile.ZipFile(verified(data, "GrowthChamberExperiments.zip")) as archive:
        for file in sorted(s for s in archive.namelist() if s.endswith(".tif")):
            series = Path(file).parent.name[-3:]
            result[series] = {}
            # The ZIP stream need only inflate the first image.
            for contrast in (0.20, 0.25, 0.30):
                masks = []
                with archive.open(file) as stream, Image.open(stream) as image:
                    obs = footprint(
                        image,
                        series,
                        contrast,
                        lambda _, __, m, masks=masks: masks.append(m),
                        first_frame_only=True,
                    )
                result[series][f"{contrast:.2f}"] = fit_capsules(
                    masks[0], 2 * obs["pixel_um"], obs["crop_origin_um"]
                )
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    save(args.output, reconstruct(args.data))
