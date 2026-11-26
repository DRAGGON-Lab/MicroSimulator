"""Independent physiological constraints for the E. coli chamber model."""

import argparse
from math import log, pi
from pathlib import Path

import microsimulator as ms
import numpy as np
from chamber import AFFINITY, MAX_RATE, YIELD
from inputs import save

# Figure 4D, publisher PDF (sha256 in evidence/predictive/dal-physiology.md).
# x positions 155, 189, 198, 275, 362, 448; y=898 at 70 min, y=611 at 100 min.
LENGTH_UM = (15, 19, 20, 29, 39, 49)
POINT_Y_PX = (867, 806, 852, 750, 664, 587)
SEM_PX = (33, 5, 30, 29, 24, 9)
OBSERVED_MIN = 70 + (898 - np.array(POINT_Y_PX)) * 30 / 287
LIQUID_MIN = 70 + (898 - 882) * 30 / 287
# Fig 4A/B shortest-channel birth dimensions. Tubes are nominally 0.9 µm wide.
BIRTH = 2.16
RADIUS = 0.815 / 2
GLUCOSE_PG = 1.80156e-7  # 1 µM · 1 µm³


def generation_time(backend, length, stall, dt_minutes=1.0):
    sim = ms.Simulation(backend)
    sim.growth_law = ms.GrowthLaw.BIOMASS
    wall = ms.PlaneConstraintInit()
    wall.inward_normal = ms.Vec3(1.0, 0, 0)
    wall.point = ms.Vec3(0, 0, 0)
    sim.add_plane_constraint(wall)
    params = ms.ContactDynamicsParameters()
    if stall is not None:
        params.growth.law = ms.GrowthLoadLaw.LINEAR
        params.growth.stall_load = stall
    dt = dt_minutes / 60
    targets = {}
    x = 0.0
    i = 0
    while x < length:
        rod = ms.CellInit()
        # Deterministically stagger cycle phases, including the cell against the closed end.
        pole = BIRTH * (1.0 + ((i * 0.61803398875) % 1.0))
        rod.position = ms.Vec3(x + pole / 2, 0, 0)
        rod.direction = ms.Vec3(1, 0, 0)
        rod.radius, rod.length = RADIUS, pole - 2 * RADIUS
        rod.growth_rate = log(2) * 60 / LIQUID_MIN
        cid = sim.add_cell(rod)
        targets[cid] = 2 * BIRTH
        if i == 0:
            mother = cid
        x += pole
        i += 1
    divisions = []
    for _ in range(round(15 / dt)):
        sim.step(dt, params)
        for c in sim.cells():
            # Export once the rear pole clears the open end.
            if c.position.x - (c.length / 2 + c.radius) >= length:
                sim.remove_cell(c.id)
                del targets[c.id]
            elif c.length + 2 * c.radius >= targets[c.id]:
                del targets[c.id]
                daughters = sim.divide_equal(c.id)
                for cid in daughters:
                    child = sim.cell(cid)
                    targets[cid] = child.length + 2 * child.radius + BIRTH
                if c.id == mother:
                    mother = min(daughters, key=lambda cid: sim.cell(cid).position.x)
                    divisions.append(sim.time * 60)
        if len(divisions) == 5:
            return float(np.mean(np.diff(divisions)[1:]))
    raise ValueError("fewer than five observed mother-cell divisions within 15 hours")


def yang(backend):
    train = 3  # 29 µm in the 19-49 µm fabrication series
    # Only one mechanical ratio can be estimated here. Keep drag=1.
    candidates = [float(x) for x in (50, 100, 200, 400, 800, 1600, 3200)]
    fits = []
    for stall in candidates:
        try:
            duration = generation_time(backend, LENGTH_UM[train], stall)
        except ValueError as e:
            if "within 15 hours" not in str(e):
                raise
            duration = None
        fits.append({"stall": stall, "training_minutes": duration})
    best = min(
        (x for x in fits if x["training_minutes"] is not None),
        key=lambda x: abs(x["training_minutes"] - OBSERVED_MIN[train]),
    )
    runs = []
    for i, length in enumerate(LENGTH_UM):
        pred = generation_time(backend, length, best["stall"])
        runs.append(
            dict(
                length_um=length,
                calibration=i == train,
                observed_min=OBSERVED_MIN[i],
                figure_sem_min=SEM_PX[i] * 30 / 287,
                predicted_min=pred,
                residual_min=pred - OBSERVED_MIN[i],
                unloaded_min=generation_time(backend, length, None),
            )
        )
    refine = generation_time(backend, LENGTH_UM[-1], best["stall"], 0.5)
    return {
        "unloaded_liquid_minutes": LIQUID_MIN,
        "training_grid": fits,
        "selected_stall": best["stall"],
        "results": runs,
        "dt_halved_49_um_minutes": refine,
        "held_out_rmse_min": float(
            np.sqrt(np.mean([r["residual_min"] ** 2 for r in runs if not r["calibration"]]))
        ),
    }


def batch(backend, percent, yield_volume=YIELD):
    c = percent * 10 * 1e6 / 180.156
    volume = 100.0
    sim = ms.Simulation(backend)
    grid = ms.SignalGridSpec()
    grid.signal_count = 1
    grid.spacing = ms.Vec3(volume, 1, 1)
    grid.diffusion = [0.0]
    grid.advection = [ms.Vec3(0, 0, 0)]
    grid.integration = ms.SignalIntegrationKind.BACKWARD_EULER
    sim.configure_signal_grid(grid, [c])
    sim.nutrient_growth = ms.NutrientGrowth(0, AFFINITY, yield_volume)
    cell = ms.CellInit()
    cell.radius = 0.35
    cell.length = 2.0
    cell.growth_rate = MAX_RATE
    cid = sim.add_cell(cell)
    for _ in range(48 * 60):
        sim.step(1 / 60)
        if sim.signal_levels[0] < 1e-5 * c:
            break
        # Float32 rods can stop changing before the last traces are consumed.
        if sim.time > 20 and sim.signal_levels[0] < 0.005 * c:
            break
    final = sim.signal_levels[0]
    gain = pi * sim.cell(cid).radius ** 2 * (sim.cell(cid).length - cell.length)
    return {
        "glucose_percent_w_v": percent,
        "initial_uM": c,
        "unconsumed_fraction": final / c,
        "apparent_dry_mass_yield_g_g": 0.2 * gain / (GLUCOSE_PG * c * volume),
        "consumed_glucose_yield_g_g": 0.2 * gain / (GLUCOSE_PG * (c - final) * volume),
        "observed_time_h": sim.time,
        "dry_mass_increment_pg": 0.2 * gain,
    }


def smaluch(backend):
    # Figure 4B bars. Baseline y=274, 3 g/g at y=9. One pixel is 0.0113 g/g.
    feed = (0.0001, 0.0005, 0.05, 0.1, 0.2, 0.5, 1.0)
    observed = (274 - np.array([90, 149, 247, 241, 247, 261, 267])) * 3 / 265
    batches = []
    for percent, measured in zip(feed, observed, strict=True):
        run = batch(backend, percent)
        run.update(
            figure_yield_g_g=measured, residual_g_g=run["apparent_dry_mass_yield_g_g"] - measured
        )
        batches.append(run)

    # Figure 3B triangle centers. x=465 and 698 enclose eight log10 decades,
    # y=239 and 35 enclose 0 to 0.8/h. The x values are digitized as plotted.
    xs = np.array([514, 523, 534, 543.5, 552, 572.5, 581.5, 601.5, 611, 639.5, 669.5, 689.5])
    ys = np.array([214, 206, 204, 131, 146, 124, 80, 106, 74, 81, 90, 100])
    concentrations = 10 ** (-7 + 8 * (xs - 465) / 233)
    rates = (239 - ys) * 0.8 / 204
    perfusion = []
    for percent, rate in zip(concentrations, rates, strict=True):
        concentration = percent * 10 * 1e6 / 180.156
        sim = ms.Simulation(backend)
        grid = ms.SignalGridSpec()
        grid.signal_count = 1
        # Use a large well-mixed bath so depletion during observation is negligible.
        grid.spacing = ms.Vec3(1e4, 1e4, 1e4)
        grid.diffusion = [0.0]
        grid.advection = [ms.Vec3(0, 0, 0)]
        grid.integration = ms.SignalIntegrationKind.BACKWARD_EULER
        sim.configure_signal_grid(grid, [concentration])
        sim.nutrient_growth = ms.NutrientGrowth(0, AFFINITY, YIELD)
        cell = ms.CellInit()
        cell.radius, cell.length, cell.growth_rate = 0.35, 2.0, MAX_RATE
        cid = sim.add_cell(cell)
        samples = [log(cell.length + 2 * cell.radius)]
        for _ in range(30):
            sim.step(1 / 60)
            samples.append(log(sim.cell(cid).length + 2 * sim.cell(cid).radius))
        remaining = sim.signal_levels[0] / concentration
        if abs(remaining - 1) > 1e-4:
            raise RuntimeError("the perfusion bath drifted by more than 0.01%")
        pred = float(np.polyfit(np.arange(31) / 60, samples, 1)[0])
        perfusion.append(
            dict(
                glucose_percent_w_v=percent,
                observed_per_h=rate,
                predicted_per_h=pred,
                residual_per_h=pred - rate,
                final_feed_fraction=remaining,
            )
        )
    return {
        "batch": batches,
        "perfusion": perfusion,
        "perfusion_rmse_per_h": float(
            np.sqrt(np.mean([v["residual_per_h"] ** 2 for v in perfusion]))
        ),
        "physical_density_pg_um3_reported": [0.13, 0.28],
        "inferred_half_saturation_uM": 486 / 180.156,
        "half_saturation_sd_uM": 234 / 180.156,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--backend", choices=("cpu", "metal", "cuda"), default="cpu")
    p.add_argument("--study", choices=("yang", "smaluch"), required=True)
    a = p.parse_args()
    backend = getattr(ms.BackendKind, a.backend.upper())
    result = yang(backend) if a.study == "yang" else smaluch(backend)
    save(a.output, {"backend": a.backend, **result})
