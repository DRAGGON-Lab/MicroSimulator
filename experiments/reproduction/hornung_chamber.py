"""Compare absolute-time colony footprints with a two-opening chamber simulation."""

import argparse
import io
import json
import zipfile
from pathlib import Path

import microsimulator as ms
import numpy as np
from hornung_channel import calibration
from inputs import save, verified
from microsimulator import CellInit, ContactDynamicsParameters, Simulation, Vec3
from microsimulator.microfluidics import LayoutDevice
from PIL import Image
from scipy import ndimage as ndi
from scipy.sparse import diags, eye, kron
from scipy.sparse.linalg import spsolve

# Each seed is a first-image colony center in fractional crop coordinates. Wall
# landmarks specify the visible left/top/bottom wall or centered opening axis.
# For crops lacking a landmark along an axis, align the crop center to the device.
# Device dimensions read from the 10 µm scale bar in Hornung Fig. 1c.
WIDTH, LENGTH, OPENING = 50.0, 60.0, 10.0
PORT_LENGTH = 5.0
WALL_MARGIN = 1.0
LANDMARKS = {
    "009": ([(0.274, 0.50)], ("left", 0.012), ("top", 0.022)),
    "013": ([(0.364, 0.55)], ("left", 0.018), None),
    "025": ([(0.394, 0.565)], ("left", 0.014), ("bottom", 0.99)),
    "032": ([(0.532, 0.265), (0.395, 0.45)], ("mid", 0.50), ("top", 0.114)),
    "059": ([(0.319, 0.525)], ("left", 0.056), ("bottom", 0.976)),
    "060": ([(0.445, 0.231), (0.606, 0.761)], ("mid", 0.48), ("bottom", 0.924)),
    "061": ([(0.557, 0.473)], ("mid", 0.50), ("top", 0.079)),
    "165": ([(0.585, 0.67)], None, None),
    "184": ([(0.48, 0.38), (0.195, 0.58), (0.626, 0.58)], ("left", 0.027), None),
    "214": ([(0.493, 0.335), (0.316, 0.78)], ("left", 0.01), None),
}


def origin(landmark, size, span):
    if landmark is None:
        return (size - span) / 2
    side, fraction = landmark
    return size * fraction - {"mid": span / 2, "left": 0, "top": 0, "bottom": span}[side]


def disk(radius):
    y, x = np.ogrid[-radius : radius + 1, -radius : radius + 1]
    return x * x + y * y <= radius**2


def footprint(movie, series, contrast=0.25, inspect=None, *, first_frame_only=False):
    pixel, interval = calibration(movie)
    # Average 2x2 camera pixels before filtering. ImageJ stores 16-bit phase data.
    h, w = movie.height // 2, movie.width // 2
    spacing = pixel * 2
    y, x = np.ogrid[:h, :w]
    seeds, xwall, ywall = LANDMARKS[series]
    ox = origin(xwall, w * spacing, WIDTH)
    oy = origin(ywall, h * spacing, LENGTH)
    domain = ((x + 0.5) * spacing > ox + WALL_MARGIN) & (
        (x + 0.5) * spacing < ox + WIDTH - WALL_MARGIN
    )
    domain = (
        domain
        & ((y + 0.5) * spacing > oy + WALL_MARGIN)
        & ((y + 0.5) * spacing < oy + LENGTH - WALL_MARGIN)
    )
    starts = [((x - w * sx) ** 2 + (y - h * sy) ** 2) * spacing**2 < 2.5**2 for sx, sy in seeds]
    seed_mask = np.logical_or.reduce(starts)
    previous = seed_mask
    area = []
    initial = []
    for t in range(1 if first_frame_only else movie.n_frames):
        movie.seek(t)
        image = (
            np.asarray(movie, dtype=float)[: 2 * h, : 2 * w].reshape(h, 2, w, 2).mean(axis=(1, 3))
        )
        # The normalized local dark contrast suppresses uneven illumination.
        blurred = ndi.gaussian_filter(image, 1.4 / spacing)
        response = (blurred - image) / np.maximum(blurred, 1.0)
        if t == 0:
            static = np.where(seed_mask, 0.0, np.maximum(0, response))
            threshold = contrast * np.quantile(response[seed_mask], 0.98)
            if threshold <= 0:
                raise ValueError("first frame lacks positive cell contrast")
        candidate = (response - static > threshold) & domain
        candidate = ndi.binary_opening(candidate, structure=disk(1))
        candidate = ndi.binary_closing(candidate, structure=disk(3))
        candidate = ndi.binary_fill_holes(candidate)
        # Only keep components connected to a colony in the preceding frame.
        seeds_now = ndi.maximum_filter(previous, size=9) & candidate
        mask = ndi.binary_propagation(seeds_now, mask=candidate)
        if not np.any(mask):
            raise ValueError(f"lost all colonies in {series}, frame {t}")
        if t == 0:
            for region in starts:
                yy, xx = np.nonzero(mask & region)
                if len(xx) < 4:
                    raise ValueError(f"unresolved initial colony in {series}")
                initial.append(
                    [
                        float((xx.mean() + 0.5) * spacing - ox),
                        float((yy.mean() + 0.5) * spacing - oy),
                        len(xx) * spacing**2,
                    ]
                )
        previous = mask
        area.append(mask.sum() * spacing**2)
        if inspect is not None and (t == 0 or t in (movie.n_frames // 2, movie.n_frames - 1)):
            inspect(t, image, mask)
    return {
        "interval_h": interval,
        "observed_um2": area,
        "initial_xy_area": initial,
        "pixel_um": pixel,
        "crop_origin_um": [ox, oy],
        "crop_size_um": [w * spacing, h * spacing],
    }


def monod_grid(h):
    nx, ny = round(WIDTH / h), round(LENGTH / h)

    def lap(n):
        d = np.full(n, 2.0)
        d[[0, -1]] = 1
        return diags((-np.ones(n - 1), d, -np.ones(n - 1)), (-1, 0, 1), format="csr")

    a = (kron(eye(ny), lap(nx)) + kron(lap(ny), eye(nx))).tocsr()
    boundary = np.zeros((ny, nx))
    slots = abs((np.arange(nx) + 0.5) * h - WIDTH / 2) < OPENING / 2
    boundary[0, slots] = 2
    boundary[-1, slots] = 2
    return a + diags(boundary.ravel()), boundary.ravel(), nx, ny


# Midpoint quadrature on the cylinder projection, plus three equal-area
# angular sectors on each semicircular cap. Coordinates rotate with each rod.
_LONG, _CROSS = np.meshgrid((np.arange(6) + 0.5) / 6 - 0.5, (np.arange(3) + 0.5) * 2 / 3 - 1)
_THETA = np.tile(np.array([-np.pi / 3, 0, np.pi / 3]), 2)
_END = np.repeat([-1.0, 1.0], 3)
_AXIAL = np.r_[_LONG.ravel(), _END / 2]
_TIP = np.r_[np.zeros(18), _END * (2 / 3) * np.cos(_THETA)]
_TRANSVERSE = np.r_[_CROSS.ravel(), (2 / 3) * np.sin(_THETA)]


def cell_grid_weights(cells, h, nx, ny):
    """Distribute each capsule's projected area and retain the weights for uptake."""
    radius = np.array([cell.radius for cell in cells])[:, None]
    length = np.array([cell.length for cell in cells])[:, None]
    cx = np.array([cell.position.x for cell in cells])[:, None]
    cy = np.array([cell.position.y - PORT_LENGTH for cell in cells])[:, None]
    ax = np.array([cell.direction.x for cell in cells])[:, None]
    ay = np.array([cell.direction.y for cell in cells])[:, None]
    along = length * _AXIAL + radius * _TIP
    across = radius * _TRANSVERSE
    x = np.clip((cx + along * ax - across * ay) / h - 0.5, 0, nx - 1)
    y = np.clip((cy + along * ay + across * ax) / h - 0.5, 0, ny - 1)
    ix, iy = x.astype(int), y.astype(int)
    fx, fy = x - ix, y - iy
    area = (2 * radius * length) * np.r_[np.ones(18) / 18, np.zeros(6)]
    area += np.pi * radius**2 * np.r_[np.zeros(18), np.ones(6) / 6]
    # Bilinear deposition conserves integrated area under grid refinement.
    indices = np.stack(
        [
            iy * nx + ix,
            iy * nx + np.minimum(nx - 1, ix + 1),
            np.minimum(ny - 1, iy + 1) * nx + ix,
            np.minimum(ny - 1, iy + 1) * nx + np.minimum(nx - 1, ix + 1),
        ],
        axis=-1,
    )
    weights = area[:, :, None] * np.stack(
        [(1 - fx) * (1 - fy), fx * (1 - fy), (1 - fx) * fy, fx * fy], axis=-1
    )
    shape = (len(cells), indices.shape[1] * 4)
    return indices.reshape(shape), weights.reshape(shape)


def chamber_device():
    return LayoutDevice(
        (
            ((0.0, PORT_LENGTH, 0.0), (WIDTH, PORT_LENGTH + LENGTH, 1.0)),
            ((WIDTH / 2 - OPENING / 2, 0.0, 0.0), (WIDTH / 2 + OPENING / 2, PORT_LENGTH, 1.0)),
            (
                (WIDTH / 2 - OPENING / 2, PORT_LENGTH + LENGTH, 0.0),
                (WIDTH / 2 + OPENING / 2, LENGTH + 2 * PORT_LENGTH, 1.0),
            ),
        ),
        (WIDTH, LENGTH + 2 * PORT_LENGTH),
    )


def outline(sim, observation):
    dx = 0.20
    mask = np.zeros((round(LENGTH / dx), round(WIDTH / dx)), dtype=bool)
    for c in sim.cells():
        px, py = c.position.x, c.position.y - PORT_LENGTH
        ax, ay = c.direction.x, c.direction.y
        extent = c.length / 2 + c.radius + dx
        x0, x1 = (
            max(0, int((px - extent) / dx)),
            min(mask.shape[1], int((px + extent) / dx) + 1),
        )
        y0, y1 = (
            max(0, int((py - extent) / dx)),
            min(mask.shape[0], int((py + extent) / dx) + 1),
        )
        if x0 >= x1 or y0 >= y1:
            continue
        yy, xx = np.ogrid[y0:y1, x0:x1]
        rx, ry = (xx + 0.5) * dx - px, (yy + 0.5) * dx - py
        along = np.clip(ax * rx + ay * ry, -c.length / 2, c.length / 2)
        mask[y0:y1, x0:x1] |= (rx - along * ax) ** 2 + (ry - along * ay) ** 2 <= c.radius**2
    outline_mask = ndi.binary_fill_holes(ndi.binary_closing(mask, structure=disk(3)))
    ox, oy = observation["crop_origin_um"]
    width, height = observation["crop_size_um"]
    yy, xx = np.ogrid[: mask.shape[0], : mask.shape[1]]
    x, y = (xx + 0.5) * dx, (yy + 0.5) * dx
    visible = (x >= max(-ox, WALL_MARGIN)) & (x < min(width - ox, WIDTH - WALL_MARGIN))
    visible = visible & (y >= max(-oy, WALL_MARGIN)) & (y < min(height - oy, LENGTH - WALL_MARGIN))
    return float((outline_mask & visible).sum() * dx**2)


def _legacy_founders(observation, radius, rng):
    for x, y, area in observation["initial_xy_area"]:
        # Estimate integer founder count, distributing the measured component
        # area evenly among rods within the first-frame colony.
        count = max(1, round(area / 1.8))
        length = max(0.15, (area / count - np.pi * radius**2) / (2 * radius))
        for i in range(count):
            theta = rng.uniform(0, 2 * np.pi)
            yield (x + 0.8 * (i % 3 - min(2, count - 1) / 2), y + 0.8 * (i // 3), theta, length)


def seed_rods(sim, founders, radius, rate, rng):
    targets = {}
    for x, y, theta, length in founders:
        cell = CellInit()
        cell.position = Vec3(x, y + PORT_LENGTH, 0.5)
        cell.direction = Vec3(np.cos(theta), np.sin(theta), 0.0)
        cell.radius, cell.length, cell.growth_rate = radius, length, rate
        targets[sim.add_cell(cell)] = length + rng.uniform(0.4, 1.8)
    return targets


def simulate(
    observation,
    feed,
    rate,
    scale,
    affinity,
    *,
    h=2.0,
    steps_per_frame=4,
    founders=None,
    backend=ms.BackendKind.CPU,
    device_index=0,
):
    # Dimensionless quasi-steady Monod field on the entire 2D device, with
    # local uptake proportional to projected bacterial coverage.
    a, source, nx, ny = monod_grid(h)
    sim = Simulation(backend, device_index=device_index)
    if hasattr(sim, "growth_law"):
        sim.growth_law = ms.GrowthLaw.CENTERLINE
    device = chamber_device()
    device.add_constraints(sim)
    rng = np.random.default_rng(42)
    radius = 0.43
    if founders is None:
        founders = _legacy_founders(observation, radius, rng)
    targets = seed_rods(sim, founders, radius, rate, rng)
    params = ContactDynamicsParameters()
    dt = observation["interval_h"] / steps_per_frame
    measured = observation["observed_um2"]

    areas = [outline(sim, observation)]
    for step in range(1, (len(measured) - 1) * steps_per_frame + 1):
        for c in sim.cells():
            if c.position.y < PORT_LENGTH or c.position.y > PORT_LENGTH + LENGTH:
                sim.remove_cell(c.id)
                targets.pop(c.id)
            elif c.length >= targets[c.id]:
                targets.pop(c.id)
                for child in sim.divide(c.id, 0.5):
                    targets[child] = sim.cell(child).length + rng.uniform(1.4, 2.0)
        cells = sim.cells()
        indices, weights = cell_grid_weights(cells, h, nx, ny)
        covered = np.bincount(indices.ravel(), weights=weights.ravel(), minlength=nx * ny)
        density = covered / scale**2
        c = np.zeros(nx * ny)
        for _ in range(32):
            delta = spsolve(
                a + diags(density / (1 + c) ** 2),
                source * feed / affinity - a @ c - density * c / (1 + c),
            )
            c += delta
            if np.max(abs(delta)) < 1e-7:
                break
        else:
            raise RuntimeError("2D steady nutrient solve failed to converge")
        if min(c) < -1e-8:
            raise RuntimeError("negative 2D nutrient concentration")
        local = c[indices]
        activity = np.sum(weights * local / (1 + local), axis=1) / weights.sum(axis=1)
        for rod, active in zip(cells, activity, strict=True):
            # Equal native division conserves sum of pole lengths.
            sim.set_cell_attributes(
                rod.id, rate * active * (rod.length + 2 * radius) / rod.length, 0
            )
        sim.step(dt, params)
        if step % steps_per_frame == 0:
            areas.append(outline(sim, observation))
    return areas


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("data", type=Path)
    p.add_argument("channel", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--backend", choices=("cpu", "metal", "cuda"), default="cpu")
    p.add_argument("--device-index", type=int, default=0)
    args = p.parse_args()
    fit = json.loads(args.channel.read_text())
    result = {}
    with zipfile.ZipFile(verified(args.data, "GrowthChamberExperiments.zip")) as z:
        for f in sorted(s for s in z.namelist() if s.endswith(".tif")):
            name = Path(f).parent.name[-3:]
            # Pillow seeks between TIFF image directories. Buffer one member to
            # avoid repeatedly decompressing a multi-frame ZIP member on backwards seeks.
            with Image.open(io.BytesIO(z.read(f))) as movie:
                obs = footprint(movie, name)
            feed = 19.5 if int(name) >= 165 else 195.0
            pred = simulate(
                obs,
                feed,
                fit["rate_per_h"],
                fit["scale_um"],
                fit["affinity_uM"],
                backend=ms.BackendKind[args.backend.upper()],
                device_index=args.device_index,
            )
            err = np.array(pred) - obs["observed_um2"]
            result[name] = {
                **obs,
                "feed_uM": feed,
                "predicted_um2": pred,
                "rmse_um2": np.mean(err**2) ** 0.5,
            }
    if result.keys() != LANDMARKS.keys():
        raise ValueError("missing chamber movie")
    save(args.output, result)


if __name__ == "__main__":
    main()
