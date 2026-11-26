"""A width-averaged finite-volume nutrient field coupled to native mobile rods.

Reservoir at x=0, closed rear at x=depth. Each depth bin reserves nutrient for
all of its rods. Mechanics can use less. The final diffusion solve returns the
unused amount through the same operator, keeping the nutrient ledger closed.
"""

from collections import deque

import numpy as np
from microsimulator import (
    BackendKind,
    CellInit,
    ContactDynamicsParameters,
    GrowthLaw,
    GrowthLoadLaw,
    Simulation,
    Vec3,
)
from microsimulator.microfluidics import LayoutDevice

RADIUS = 0.35
HEIGHT = 0.76
DEPTH = 60.0
WIDTH = 40.0
MOUTH = 20.0
MAX_RATE = 0.66  # pole-to-pole log slope per hour
AFFINITY = 2.7  # µM
YIELD = 0.4 * 1.80156e-7 / 0.2  # µm³ model biomass / (µM µm³) glucose


class DepthField:
    def __init__(self, depth, section, n, diffusion, feed, dt):
        self.h = depth / n
        self.volume = self.h * section
        self.dt, self.feed = dt, feed
        self.c = np.full(n, float(feed))
        self.k = diffusion * 3600 * dt / self.h**2  # µm²/s to µm²/h
        # Centered cells, inlet is half a spacing away. Back face has zero flux.
        lap = np.diag(np.full(n, 2.0)) - np.eye(n, k=1) - np.eye(n, k=-1)
        lap[0, 0] += 1.0
        lap[-1, -1] -= 1.0
        self.matrix = np.eye(n) + self.k * lap
        self.budget_error = self.consumed = self.supplied = 0.0

    def reserve(self, bins, capacities):
        # Monod sink is monotone. Newton from zero approaches the positive root from below.
        density = np.bincount(bins, weights=capacities, minlength=len(self.c)) / self.volume
        rhs = self.c.copy()
        rhs[0] += 2 * self.k * self.feed
        c = np.zeros_like(self.c)
        for _ in range(100):
            loss = density * c / (AFFINITY + c)
            derivative = density * AFFINITY / (AFFINITY + c) ** 2
            correction = np.linalg.solve(
                self.matrix + np.diag(derivative), rhs - self.matrix @ c - loss
            )
            c += correction
            if np.max(abs(correction)) < 1e-8:
                if np.min(c) < 0:
                    raise ValueError("negative reservation field")
                return c, capacities * c[bins] / (AFFINITY + c[bins])
        raise RuntimeError("Monod reservation failed to converge")

    def settle(self, bins, reserved_c, reserved, used):
        if np.any(used < 0) or np.any(used > reserved):
            raise RuntimeError(
                f"invalid allocation, excess {max(used - reserved):g}, minimum uptake {min(used):g}"
            )
        unused = np.bincount(bins, weights=reserved - used, minlength=len(self.c))
        new = reserved_c + np.linalg.solve(self.matrix, unused / self.volume)
        if np.min(new) < 0 or not np.all(np.isfinite(new)):
            raise RuntimeError("invalid accepted concentration")
        flux = 2 * self.k * self.volume * (self.feed - new[0])
        self.budget_error += abs((new - self.c).sum() * self.volume + used.sum() - flux)
        self.supplied += flux
        self.consumed += used.sum()
        self.c = new


def advance(sim, params, field, cells, bins):
    lengths = np.array([c.length for c in cells])
    area = np.array([np.pi * c.radius**2 for c in cells])
    pole = lengths + 2 * np.array([c.radius for c in cells])
    capacities = field.dt * MAX_RATE * area * pole / YIELD
    c_star, reserved = field.reserve(bins, capacities)
    allowance = reserved * YIELD / area
    # Leave rounding room before handing a limited elongation to native float32.
    # Settle from the accepted geometry, including any substep rounding.
    snapshot = sim._checkpoint()
    ulps = 8
    for _ in range(4):
        trial = Simulation(BackendKind.CPU, snapshot)
        safe = np.maximum(0.0, allowance - ulps * np.spacing(lengths.astype(np.float32)))
        for cell, g in zip(cells, safe / (lengths * field.dt), strict=True):
            trial.set_cell_attributes(cell.id, g, cell.cell_type)
        report = trial.step(field.dt, params)
        after = trial.cells()
        used = area * (np.array([c.length for c in after]) - lengths) / YIELD
        if np.all(used <= reserved):
            field.settle(bins, c_star, reserved, used)
            return trial, after
        # A long sequence of mechanical substeps can round length upwards once
        # per substep. Retry from exactly the same positions and pre-growth lengths.
        ulps = max(ulps * 2, report.report.substeps + 2)
    raise RuntimeError("could not bound native growth by the reserved nutrient")


def chamber(feed, diffusion, stall, seed, *, dt_minutes=2.0, n=30, warm_minutes=120):
    field = DepthField(DEPTH, WIDTH * HEIGHT, n, diffusion, feed, dt_minutes / 60)
    sim = Simulation()
    # Checkpoints and the frozen benchmark use cylinder-length growth rates.
    sim.growth_law = GrowthLaw.CENTERLINE

    def take_step(sim, params, cells):
        bins = np.array([min(n - 1, int((c.position.x - MOUTH) / field.h)) for c in cells])
        return advance(sim, params, field, cells, bins)

    run = tracked_chamber(sim, take_step, stall, seed, dt_minutes, warm_minutes, 1.0)
    net_b = run.pop("net_biomass")
    return {
        **run,
        "feed": feed,
        "diffusion": diffusion,
        "bins": n,
        "nutrient_balance_fraction": field.budget_error / field.consumed,
        "biomass_balance_fraction": abs(net_b - field.consumed * YIELD) / (field.consumed * YIELD),
    }


def tracked_chamber(sim, take_step, stall, seed, dt_minutes, warm_minutes, growth_rate):
    """Seed, displace, divide, export and observe rods with the same geometry and camera timing."""
    if 2 % dt_minutes or warm_minutes % 2:
        raise ValueError("choose a timestep dividing the two-minute observation interval")
    rng = np.random.default_rng(seed)
    device = LayoutDevice(
        (
            ((0.0, 0.0, 0.0), (MOUTH, 60.0, 23.0)),
            ((MOUTH, 10.0, 0.0), (MOUTH + DEPTH, 50.0, HEIGHT)),
        ),
        (80.0, 60.0),
    )
    device.add_constraints(sim)
    params = ContactDynamicsParameters()
    if stall is not None:
        params.growth.law = GrowthLoadLaw.LINEAR
        params.growth.stall_load = stall
    targets = {}
    for y in np.arange(10.4, 49.7, 0.78):
        row_offset = rng.uniform(0.0, 3.15)
        for x in np.arange(MOUTH + 1.6 + row_offset, MOUTH + DEPTH - 1.5, 3.15):
            rod = CellInit()
            rod.position = Vec3(x + rng.uniform(-0.08, 0.08), y, HEIGHT / 2)
            rod.direction = Vec3(1.0, rng.uniform(-0.02, 0.02), 0.0)
            rod.radius, rod.length = RADIUS, rng.uniform(2.0, 2.25)
            rod.growth_rate = growth_rate
            cid = sim.add_cell(rod)
            targets[cid] = rod.length + rng.uniform(0.2, 1.7)
    initial_b = sum(np.pi * RADIUS**2 * (c.length + 2 * RADIUS) for c in sim.cells())
    times = np.arange(7) * 2 / 60
    slope_weights = (times - times.mean()) / sum((times - times.mean()) ** 2)
    histories, tracks = {}, []
    occupancy = []
    lost_b = 0.0
    for step in range(1, round((warm_minutes + 60) / dt_minutes) + 1):
        for c in sim.cells():
            if c.position.x < MOUTH:
                lost_b += np.pi * RADIUS**2 * (c.length + 2 * RADIUS)
                sim.remove_cell(c.id)
                targets.pop(c.id)
                histories.pop(c.id, None)
            elif c.length >= targets[c.id]:
                targets.pop(c.id)
                histories.pop(c.id, None)
                for child in sim.divide(c.id, 0.5):
                    targets[child] = sim.cell(child).length + rng.uniform(1.7, 2.5)
        cells = sim.cells()
        sim, after = take_step(sim, params, cells)
        if step % round(2 / dt_minutes):
            continue
        if step * dt_minutes > warm_minutes:
            occupancy.append(sum(c.position.x >= MOUTH for c in after))
        for c in after:
            hist = histories.setdefault(c.id, deque(maxlen=7))
            hist.append((c.position.x - MOUTH, np.log(c.length + 2 * RADIUS)))
            if len(hist) == 7 and step * dt_minutes > warm_minutes and all(v[0] >= 0 for v in hist):
                rate = sum(w * obs[1] for w, obs in zip(slope_weights, hist, strict=True))
                tracks.append((hist[3][0], rate))
    final_b = sum(np.pi * RADIUS**2 * (c.length + 2 * RADIUS) for c in sim.cells())
    depth, rates = np.asarray(tracks).T
    order = np.argsort(depth)
    depth = depth[order]
    cumulative = np.r_[0.0, np.cumsum(rates[order])]
    x = DEPTH - np.arange(1, 871) * 0.066
    lo, hi = (np.searchsorted(depth, x + offset) for offset in (-1.023, 1.023))
    count = hi - lo
    estimated = np.divide(
        cumulative[hi] - cumulative[lo], count, out=np.full(len(x), np.nan), where=count >= 20
    )
    valid = (np.arange(len(x)) < 720) & (estimated > 0.05)
    endpoint = float(np.max(x[valid])) if valid.any() else None
    return {
        "stall": stall,
        "seed": seed,
        "dt_minutes": dt_minutes,
        "warm_minutes": warm_minutes,
        "growth_depth_um": endpoint,
        "mean_cells": float(np.mean(occupancy)),
        "occupancy_first_last": [occupancy[0], occupancy[-1]],
        "net_biomass": final_b + lost_b - initial_b,
        "profile": [None if not np.isfinite(v) else float(v) for v in estimated],
        "samples_per_window": count.tolist(),
    }
