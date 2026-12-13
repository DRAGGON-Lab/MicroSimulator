"""Reproduce the division comparisons in docs/development/division-orientation.md."""

from __future__ import annotations

import argparse
import csv
import math
from pathlib import Path
from typing import Any

import microsimulator as ms
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
BOUNDS = (0.0, 5e-6, 1e-5, 0.0005, 0.001, 0.01, 0.05, 0.1)
CADENCE = 3  # minutes between images
ROW = dict[str, Any]


def write(path: Path, rows: list[ROW]) -> None:
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def sweep(output: Path) -> None:
    rows: list[ROW] = []
    for name in ("conjugation", "plasmid_segregation"):
        for dt in (0.02, 0.01):
            steps = round(4.26 / dt)
            for seed in range(12):
                context = ms.ModelContext(ms.BackendKind.CPU, 0, seed)
                tutorial, _ = ms.build_model(
                    ROOT / "examples" / "tutorials" / f"{name}.py", context
                )
                # Retain the Run, including its seed, while changing only the law.
                run: ROW = tutorial.run_definition
                spec = run["spec"]["model"]["spec"]
                original = spec["divisionOrientation"]
                for bound in BOUNDS:
                    spec["divisionOrientation"] = (
                        {"type": "Exact"}
                        if bound == 0
                        else {
                            "type": "Planar",
                            "axis": [0, 0, 1],
                            "angle": {"type": "Uniform", "lower": -bound, "upper": bound},
                        }
                    )
                    model = ms.Model.from_definition(run)
                    if bound == 0.001:
                        assert (
                            model.run_definition["spec"]["model"]["spec"]["divisionOrientation"]
                            == original
                        )
                    model.run(steps=steps, dt=dt)
                    span = float(np.ptp(model.positions()[:, 1]))
                    if (span == 0) != (bound == 0):
                        raise AssertionError((name, dt, seed, bound, span))
                    rows.append(
                        dict(
                            model=name,
                            dt=dt,
                            seed=seed,
                            bound=bound,
                            cells=model.cell_count,
                            span=span,
                        )
                    )
            medians = [
                np.median(
                    [
                        r["span"]
                        for r in rows
                        if r["model"] == name and r["dt"] == dt and r["bound"] == a
                    ]
                )
                for a in BOUNDS
            ]
            print(name, dt, "median spans (µm)", np.round(medians, 3))
    write(output / "sweep.csv", rows)


def wrap(angle: float) -> float:
    """Identify opposite axis labels. The endpoints represent the same rod."""
    return (angle + math.pi / 2) % math.pi - math.pi / 2


def yaw(axis: list[float]) -> float:
    return math.atan2(axis[1], axis[0])


def turns(parent: float, directions: list[list[float]]) -> tuple[float, float]:
    left, right = (wrap(yaw(u) - parent) for u in directions)
    opening = wrap(right - left)
    return wrap(left + opening / 2), opening


def shape(model: ms.Model) -> tuple[float, float]:
    """Minor/major ratio of the projected capsule hull and local nematic order."""
    xy = model.positions()[:, :2].astype(float)
    u = model.directions()[:, :2].astype(float)
    half = model.lengths()[:, None] * u / 2
    # Sample the exact support point of the union at evenly spaced normal angles.
    theta = np.arange(256) * (2 * math.pi / 256)
    normals = np.column_stack((np.cos(theta), np.sin(theta)))
    ends = np.vstack((xy - half, xy + half))
    radius = np.tile(model.radii(), 2)
    i = (normals @ ends.T + radius).argmax(axis=1)
    p = ends[i] + radius[i, None] * normals
    p -= p.mean(axis=0)
    q = np.roll(p, -1, axis=0)
    # Area-weight the triangles (origin, p, q) and integrate their second moments.
    w = p[:, 0] * q[:, 1] - p[:, 1] * q[:, 0]
    w /= w.sum()
    mean = w @ (p + q) / 3
    moment = sum(v.T @ (w[:, None] * v) for v in (p, q, p + q)) / 12
    low, high = np.linalg.eigvalsh(moment - np.outer(mean, mean))
    distance = np.linalg.norm(xy[:, None] - xy, axis=2)
    near = distance <= 1.5 * (model.lengths() + 2 * model.radii())[:, None]
    orientation = (u[:, 0] + 1j * u[:, 1]) ** 2
    order = 0.5 + 0.5 * np.abs(near @ orientation) / near.sum(axis=1)
    return math.sqrt(low / high), float(order.mean())


def colony(seed: int, dt: float, bound: float, events: list[ROW]) -> ROW:
    """A geometry benchmark with three-minute observations and stable lineage IDs."""
    law = (
        ms.exact_orientation()
        if bound == 0
        else ms.planar_turn(ms.uniform(-bound, bound), (0, 0, 1))
    )
    strain = (
        ms.Strain("rod")
        .with_radius(0.7)
        .grows(0.029)
        .divides_after_adding(ms.normal(3.5, 0.7).at_least(1.5))
    )
    model = (
        ms.Model.builder("sister observations")
        .seed(seed)
        .time_unit("min")
        .division_orientation(law)
        .inoculate(strain, [ms.Founder(length=4.45)])
        .build()
    )
    steps = round(CADENCE / dt)
    key = dict(seed=seed, dt=dt, bound=bound)
    pending: list[ROW] = []
    d2 = None
    for frame in range(1, 61):
        for step in range(steps):
            model.step(dt)
            for event in model.last_step.division_events:
                parent = yaw(event.parent_direction)
                common, opening = turns(parent, event.placed_directions)
                final_common, final_opening = turns(parent, event.final_directions)
                a, b = event.daughter_ids
                # Placement is at the beginning of the step, before contact and growth.
                row = dict(
                    **key,
                    parent=event.parent_id,
                    first=a,
                    second=b,
                    time=(frame - 1) * CADENCE + step * dt,
                    lag=CADENCE - step * dt,
                    common=common,
                    opening=opening,
                    final_common=final_common,
                    final_opening=final_opening,
                    first_image=None,
                    plus3=None,
                    plus6=None,
                    plus12=None,
                )
                pending.append(row)
                events.append(row)
        xy = model.positions()[:, :2].astype(float)
        axes = model.directions()[:, :2].astype(float)
        if model.cell_count == 2:
            line = xy[0] - xy[1]
            d2 = abs(float(line @ axes[0])) / np.linalg.norm(line)
        angles = dict(zip(model.ids().tolist(), np.arctan2(axes[:, 1], axes[:, 0]), strict=True))
        alive = []
        for row in pending:
            a, b = row["first"], row["second"]
            if a not in angles or b not in angles:
                continue
            elapsed = round(frame * CADENCE - row["time"] - row["lag"])
            column = {0: "first_image", 3: "plus3", 6: "plus6", 12: "plus12"}.get(elapsed)
            if column:
                row[column] = wrap(angles[b] - angles[a])
            if elapsed < 12:
                alive.append(row)
        pending = alive
    if d2 is None:
        raise ValueError("No two-cell frame at this cadence")
    aspect, order = shape(model)
    return dict(**key, d2=d2, cells=model.cell_count, aspect=aspect, order=order)


def observations(output: Path) -> None:
    all_events: list[ROW] = []
    all_colonies: list[ROW] = []
    for dt in (0.15, 0.075):
        for bound in (0.0, 0.001, 0.05):
            events: list[ROW] = []
            colonies = [colony(seed, dt, bound, events) for seed in range(12, 24)]
            all_events.extend(events)
            all_colonies.extend(colonies)
            observed = np.array(
                [abs(r["first_image"]) for r in events if r["first_image"] is not None]
            )
            band = np.mean((observed >= 0.1) & (observed <= 0.5))
            d2 = [r["d2"] for r in colonies]
            print(
                f"dt={dt:g} bound={bound:g} observed={len(observed)}/{len(events)} "
                f"band={band:.2%} d2={np.mean(d2):.5f} [{min(d2):.5f},{max(d2):.5f}] "
                f"aspect={np.mean([r['aspect'] for r in colonies]):.3f} "
                f"order={np.mean([r['order'] for r in colonies]):.3f}"
            )
    write(output / "events.csv", all_events)
    write(output / "colonies.csv", all_colonies)


def figure_area(path: Path) -> float:
    """Digitize only the unobscured wings of Fig. 13d from the embedded PPM."""
    with path.open("rb") as stream:
        if (
            stream.readline().strip() != b"P6"
            or stream.readline().split() != [b"1167", b"875"]
            or stream.readline().strip() != b"255"
        ):
            raise ValueError("Expected the original 1167 by 875 pixel panel from pdfimages")
        rgb = np.frombuffer(stream.read(), dtype=np.uint8).reshape(875, 1167, 3)
    y, x = np.where(np.all(rgb == 128, axis=2))
    keep = (x > 153) & (x < 1056) & (np.abs(x - 604) >= 55) & (y >= 690) & (y <= 778)
    x, y = x[keep], y[keep]
    columns = np.unique(x)
    heights = np.array([np.median(y[x == c]) for c in columns])
    angle = np.linspace(0.1, 0.5, 401)
    area = 0.0
    for sign in (-1, 1):
        trace = np.interp(604 + sign * angle * 904 / 1.4, columns, heights)
        area += float(np.trapezoid((779 - trace) / 71.4, angle))
    return area


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "build" / "division")
    parser.add_argument(
        "--figure", type=Path, help="Optional original Figure 13d PPM from pdfimages"
    )
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    if args.figure:
        print(f"Experimental density integral from 0.1 to 0.5 rad ~ {figure_area(args.figure):.2f}")
    observations(args.output)
    sweep(args.output)
