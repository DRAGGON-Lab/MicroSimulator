"""Compare two-cell mechanics with Dell'Arciprete et al. (2018), doi:10.7488/ds/2444.

See docs/development/sister-mechanics.md for assumptions and interpretation.
The archive is only accessed with --download. No experimental data ship here.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import math
import subprocess
from dataclasses import dataclass, replace
from pathlib import Path

import microsimulator as ms
import numpy as np

ARCHIVE = "https://datashare.ed.ac.uk/server/api/core/bitstreams"
STIFFNESS = (1e-5, 5e-5, 2e-4, 1e-3, 1e-2)
OUTER = (0, 10, 15, 18, 19, 20)  # fixed total of 20 sites per rod
METRICS = ("distance", "alignment", "opening")


def tracks(folder: Path, download: bool):
    with Path(__file__).with_name("colony_tracks.csv").open() as manifest:
        for item in csv.DictReader(manifest):
            path = folder / item["name"]
            if not path.exists() and download:
                folder.mkdir(parents=True, exist_ok=True)
                url = f"{ARCHIVE}/{item['bitstream']}/content"
                data = subprocess.run(
                    [
                        "curl",
                        "--fail",
                        "--silent",
                        "--show-error",
                        "--location",
                        "--max-time",
                        "60",
                        "--retry",
                        "2",
                        url,
                    ],
                    check=True,
                    stdout=subprocess.PIPE,
                ).stdout
                if hashlib.sha256(data).hexdigest() != item["sha256"]:
                    raise ValueError(f"unexpected download for {path.name}")
                path.write_bytes(data)
            if not path.exists():
                raise FileNotFoundError(f"missing {path}, use --download to fetch the archive")
            if hashlib.sha256(path.read_bytes()).hexdigest() != item["sha256"]:
                raise ValueError(f"unexpected file contents for {path}")
            yield int(path.name.split("_")[1]), np.loadtxt(path, delimiter=",", skiprows=1)


def unit(v):
    return v / np.linalg.norm(v, axis=-1, keepdims=True)


def geometry(frame):
    x = frame[:, 2:4]
    u = unit(frame[:, 4:])
    return x - x.mean(axis=0), u, np.linalg.norm(frame[:, 4:], axis=1)


def measure(x, u):
    line = x[1] - x[0]
    cosines = np.abs(u @ unit(line))
    angle = math.acos(min(1.0, abs(u[0] @ u[1])))
    return np.array([np.linalg.norm(line), cosines.mean(), angle])


@dataclass
class Pair:
    colony: int
    times: np.ndarray
    frames: np.ndarray
    reason: str
    mother_minutes: int
    initial_length: float
    mother_axis: np.ndarray | None

    def observed(self):
        return np.array([measure(*geometry(frame)[:2]) for frame in self.frames])


def pair_window(colony, rows):
    # The archive has track IDs but no parent IDs. Use only the isolated pair.
    times, counts = np.unique(rows[:, 1].astype(int), return_counts=True)
    start = times[counts == 2][0]
    stop = times[(times > start) & (counts > 2)][0]
    take = (times >= start) & (times < stop) & (counts == 2)
    frames = np.array([rows[rows[:, 1] == t] for t in times[take]])
    # Row ordering is immaterial to the measurements but must be consistent
    # across timestamps when assigning each rod its measured growth.
    frames = np.array([frame[frame[:, 0].argsort()] for frame in frames])
    if times[take][-1] != stop - 1:
        raise ValueError(f"no last two-cell frame for colony {colony}")
    if start == times[0]:
        reason = "already paired"
    elif np.count_nonzero(rows[:, 1] == start - 1) != 1:
        reason = "missing previous minute"
    elif len(np.unique(rows[(rows[:, 1] >= start) & (rows[:, 1] < stop), 0])) != 2:
        reason = "track identity changed"
    else:
        reason = ""
    if not reason and not np.all(frames[:, :, 0] == frames[0, :, 0]):
        raise ValueError(f"inconsistent tracking in colony {colony}")
    initial = rows[rows[:, 1].argmin()]
    return Pair(
        colony,
        times[take] - start,
        frames,
        reason,
        int(start - times[0]),
        float(np.linalg.norm(initial[4:])),
        rows[rows[:, 1] == start - 1][0, 4:].copy() if not reason else None,
    )


def relative_tip_motion(pair):
    """Track measured physical endpoints without assuming a width or a stationary slide."""
    x = pair.frames[:, :, 2:4]
    vectors = pair.frames[:, :, 4:].copy()
    # Assign the outward label once, then keep it by angular continuity.
    reference = x[0] - x[0].mean(axis=0)
    for v in vectors:
        v[np.sum(reference * v, axis=1) < 0] *= -1
        reference = v
    distances = []
    for poles in (x + vectors / 2, x - vectors / 2):
        relative = poles[:, 1] - poles[:, 0]
        distances.append(np.linalg.norm(relative - relative[0], axis=1))
    return np.column_stack(distances)


@dataclass(frozen=True)
class Case:
    name: str
    stiffness: float = 0
    outer: int = 0
    binding: float = 0
    width: float = 1
    dt: float = 0.1
    placement: str = "project"
    friction: float = 0
    squeezed: bool = False


def placement(pair, case):
    x, u, lengths = geometry(pair.frames[0])
    end = geometry(pair.frames[-1])[2]
    # Positive points away from the partner, independent of endpoint labels.
    u *= np.where(np.sum(x * u, axis=1, keepdims=True) >= 0, 1, -1)
    axis = unit(x[1] - x[0])
    if case.placement == "scale":
        factor = np.linalg.norm(x[1] - x[0]) / lengths.mean()
        lengths *= factor
        end *= factor
    if case.placement == "preset":
        # Replace only the two initial directions with an actual seeded split.
        source = (
            ms.Model.builder("placement")
            .seed(pair.colony)
            .division_orientation(ms.surface_colony_turn())
            .inoculate(
                ms.Strain("rod").divides_when(ms.cell.length > 3),
                [ms.Founder(length=4, direction=(*axis, 0))],
            )
            .build()
        )
        source.step(0)
        u = source.directions()[:, :2].astype(float)
        u[0] *= -1
    straight = lengths - case.width
    target = end - case.width
    if min(*straight, *target) <= 0:
        raise ValueError("width must be smaller than measured length")
    if case.placement != "raw":
        # Separate projected support intervals while preserving their midpoint.
        reach = 0.5 * straight @ np.abs(u @ axis) + case.width
        gap = max(0.0, reach - np.linalg.norm(x[1] - x[0]))
        x += np.array([[-0.5], [0.5]]) * gap * axis
    return x, u, straight, target


def inner_cap_gap(pair, width):
    """Signed gap of the two facing cap spheres, an upper bound on capsule clearance."""
    x, u, lengths, _ = placement(pair, Case("caps", width=width, placement="raw"))
    caps = x - u * lengths[:, None] / 2
    return np.linalg.norm(caps[1] - caps[0]) - width


def replay(pair, case):
    x, u, lengths, end = placement(pair, case)
    # Match elapsed time and final length. Center trajectories are never imposed.
    steps = round(pair.times[-1] / case.dt)
    rates = np.expm1(np.log(end / lengths) / steps) / case.dt
    height = case.width / 2
    if case.squeezed:
        height -= 1e-4
        device = ms.Chamber(
            planes=[
                ms.PlaneConstraintInit(inward_normal=(0, 0, 1)),
                ms.PlaneConstraintInit(inward_normal=(0, 0, -1), point=(0, 0, height * 2)),
            ]
        )
    else:
        device = ms.Substrate()
    adhesion = (
        ms.Adhesion(strength=1, stiffness=case.stiffness / 20, sites=20, binding_rate=case.binding)
        if case.stiffness
        else ms.Adhesion()
    )
    surface = ms.Surface(friction=case.friction, adhesion=adhesion)
    builder = ms.Model.builder("pair").seed(pair.colony).inside(device.with_surface(surface))
    for i in range(2):
        strain = ms.Strain(f"rod{i}").with_radius(case.width / 2).grows(float(rates[i]))
        founder = ms.Founder(
            position=(*x[i], height), direction=(*u[i], 0), length=float(lengths[i])
        )
        builder.inoculate(strain, [founder])
    model = builder.mechanics(ms.Mechanics(mechanics_version=2)).build()
    if case.stiffness:
        # Substrate and chamber expose their actual constraint ids. A
        # manually seeded spring can recruit only at its declared surface.
        floor = next(
            plane.id
            for plane in model.simulation._checkpoint().constraints.planes
            if plane.inward_normal.z == 1
        )
        links = []
        for i, cell in enumerate(model.ids()):
            for pole, count in ((1, case.outer), (-1, 20 - case.outer)):
                if count:
                    link = ms.Link()
                    link.surface = floor
                    link.cell, link.pole, link.count = int(cell), pole, count
                    link.point = ms.Vec3(*(x[i] + pole * u[i] * lengths[i] / 2), height)
                    links.append(link)
        model.simulation.set_links(links)
    predicted = [measure(x, unit(u))]
    for interval in np.diff(pair.times):
        model.run(steps=round(interval / case.dt), dt=case.dt)
        xy = model.positions()[:, :2].astype(float)
        axes = model.directions().astype(float)
        if np.max(abs(axes[:, 2])) > 1e-4:
            raise ValueError("pair left the imaging plane")
        predicted.append(measure(xy, unit(axes[:, :2])))
    np.testing.assert_allclose(model.lengths(), end, rtol=1e-4, atol=1e-4)
    if (
        case.stiffness
        and not case.binding
        and sum(link.count for link in model.simulation.links()) != 40
    ):
        raise ValueError("fixed attachment control lost links")
    return np.asarray(predicted)


def cases():
    yield Case("baseline")
    yield Case("friction", friction=1)
    yield Case("compressed", friction=0.1, squeezed=True)
    for stiffness in STIFFNESS:
        for outer in OUTER:
            yield Case(f"split-{outer}-{stiffness:g}", stiffness, outer)
    for rate in (0.005, 0.02, 0.1, 1):
        yield Case(f"rebind-{rate:g}", 2e-4, 20, binding=rate)
    for name, options in (
        ("fine", dict(dt=0.05)),
        ("thin", dict(width=0.8)),
        ("thick", dict(width=1.2)),
        ("scale", dict(placement="scale")),
        ("raw", dict(placement="raw")),
        ("preset", dict(placement="preset")),
    ):
        yield Case(f"{name}-baseline", **options)
        yield Case(f"{name}-outer", 2e-4, 18, **options)


def choose(predictions, observed, held, splits):
    # Each training colony gets equal weight regardless of its track length.
    scores = {}
    for stiffness in STIFFNESS:
        for outer in splits:
            key = f"split-{outer}-{stiffness:g}"
            scores[key] = np.mean(
                [
                    np.abs(predictions[key][k][1:, 0] - truth[1:, 0]).mean()
                    for k, truth in observed.items()
                    if k != held
                ]
            )
    return min(scores, key=scores.get)


def compare(pairs, output):
    observed = {pair.colony: pair.observed() for pair in pairs if not pair.reason}
    predictions = {
        case.name: {pair.colony: replay(pair, case) for pair in pairs if not pair.reason}
        for case in cases()
    }
    for k in observed:
        np.testing.assert_array_equal(predictions["baseline"][k], predictions["friction"][k])
    predictions["hold"] = {k: np.repeat(q[:1], len(q), axis=0) for k, q in observed.items()}
    with (output / "folds.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["colony", "family", "selected"])
        for family, splits in (("equal", (10,)), ("outer", (15, 18, 19, 20)), ("inner", (0,))):
            predictions[family] = {}
            for k in observed:
                selected = choose(predictions, observed, k, splits)
                predictions[family][k] = predictions[selected][k]
                writer.writerow([k, family, selected])
    with (output / "paths.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["case", "colony", "minute", *METRICS])
        for pair in pairs:
            if pair.reason:
                continue
            for name, paths in {"observed": observed, **predictions}.items():
                for time, values in zip(pair.times, paths[pair.colony], strict=True):
                    writer.writerow([name, pair.colony, time, *values])
    with (output / "errors.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["case", "colony", *["path_mae_" + m for m in METRICS]])
        for name, paths in predictions.items():
            for k, truth in observed.items():
                writer.writerow([name, k, *np.abs(paths[k][1:] - truth[1:]).mean(axis=0)])
    with (output / "summary.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(
            [
                "case",
                "closer",
                *["final_" + m for m in METRICS],
                *["final_mae_" + m for m in METRICS],
                *["path_mae_" + m for m in METRICS],
            ]
        )
        for name, paths in {"observed": observed, **predictions}.items():
            errors = [np.abs(paths[k][1:] - truth[1:]) for k, truth in observed.items()]
            writer.writerow(
                [
                    name,
                    sum(p[-1, 0] < p[0, 0] for p in paths.values()),
                    *np.mean([p[-1] for p in paths.values()], axis=0),
                    *np.mean([e[-1] for e in errors], axis=0),
                    *np.mean([e.mean(axis=0) for e in errors], axis=0),
                ]
            )


def compare_delayed(pairs, output):
    """Start after the earliest observed rearrangement, resetting any links."""
    with (output / "delayed.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["colony", "offset", "minute", "case", *["path_mae_" + m for m in METRICS]])
        for pair in pairs:
            if pair.reason:
                continue
            for offset in (3, 6):
                i = pair.times.searchsorted(offset)
                window = replace(pair, frames=pair.frames[i:], times=pair.times[i:] - pair.times[i])
                for case in (Case("baseline"), Case("outer", 2e-4, 18)):
                    path = replay(window, replace(case, placement="raw"))
                    error = np.abs(path[1:] - window.observed()[1:]).mean(axis=0)
                    writer.writerow([pair.colony, offset, pair.times[i], case.name, *error])


def history(pair, case, seed, fresh):
    """Grow a mother from an empty surface. Let the native split transfer its links."""
    x, u, lengths, end = placement(pair, case)
    axis = unit(x[1] - x[0])
    sim = ms.Simulation()
    sim.add_plane_constraint(ms.PlaneConstraintInit(inward_normal=(0, 0, 1)))
    rod = ms.CellInit()
    rod.radius = case.width / 2
    rod.position = ms.Vec3(0, 0, rod.radius)
    rod.direction = ms.Vec3(*axis, 0)
    rod.length = pair.initial_length - case.width
    steps = round(pair.mother_minutes / case.dt)
    parent_length = lengths.sum() + case.width
    rod.growth_rate = math.expm1(math.log(parent_length / rod.length) / steps) / case.dt
    parent = sim.add_cell(rod)
    p = ms.ContactDynamicsParameters()
    p.mechanics_version = 2 if fresh else 1
    if case.stiffness:
        p.adhesion = ms.Adhesion(
            strength=1,
            stiffness=case.stiffness / 20,
            sites=20,
            binding_rate=case.binding,
            seed=seed,
        )
    for _ in range(steps):
        sim.step(case.dt, p)
    ids = sim.divide(parent, float(lengths[0] / lengths.sum()))
    inherited = sum(link.count for link in sim.links())
    steps = round(pair.times[-1] / case.dt)
    for i, child in enumerate(ids):
        rate = math.expm1(math.log(end[i] / lengths[i]) / steps) / case.dt
        sim.set_cell_attributes(child, rate, 0)
        direction = ms.Vec3(*(-u[i] if i == 0 else u[i]), 0)
        sim.set_cell_geometry(child, sim.cell(child).position, direction, lengths[i])
    for _ in range(steps):
        sim.step(case.dt, p)
    cells = [sim.cell(child) for child in ids]
    xy = np.array([[c.position.x, c.position.y] for c in cells])
    axes = np.array([[c.direction.x, c.direction.y] for c in cells])
    np.testing.assert_allclose([c.length for c in cells], end, rtol=1e-4, atol=1e-4)
    if max(abs(c.direction.z) for c in cells) > 1e-4:
        raise ValueError("pair left the imaging plane")
    return inherited, measure(xy, unit(axes))


def compare_history(pairs, output):
    with (output / "inheritance.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(
            [
                "colony",
                "seed",
                "initial_axes",
                "anchor",
                "binding",
                "inherited",
                *METRICS,
                *["absolute_error_" + m for m in METRICS],
            ]
        )
        for pair in pairs:
            if pair.reason:
                continue
            truth = pair.observed()[-1]
            for placement_kind in ("project", "preset"):
                for rate in (0, 0.002, 0.005, 0.02, 0.1, 1):
                    case = Case("history", 2e-4, binding=rate, placement=placement_kind)
                    for repeat in range(3 if rate else 1):
                        seed = repeat * 100 + pair.colony
                        for fresh in (False, True):
                            held, pred = history(pair, case, seed, fresh)
                            writer.writerow(
                                [
                                    pair.colony,
                                    seed,
                                    placement_kind,
                                    "effective" if fresh else "legacy",
                                    rate,
                                    held,
                                    *pred,
                                    *np.abs(pred - truth),
                                ]
                            )


def ellipse_axis(full, width):
    """Major axis of the equal-second-moment ellipse of a uniform planar capsule."""
    s, r = full - width, width / 2
    area = width * s + math.pi * r**2
    moment = width * s**3 / 12 + math.pi * r**2 * (s**2 + r**2) / 4 + 4 * s * r**3 / 3
    return 4 * np.sqrt(moment / area)


def invert_axis(axis, width):
    if np.any(axis < width):
        raise ValueError("an ellipse major axis cannot be shorter than the width")
    lo, hi = np.full_like(axis, width, dtype=float), axis
    for _ in range(42):
        mid = (lo + hi) / 2
        short = ellipse_axis(mid, width) < axis
        lo, hi = np.where(short, mid, lo), np.where(short, hi, mid)
    return (lo + hi) / 2


def angle_scores(pairs):
    """Held-out log score gain for two Gaussian variances over a single variance."""
    modes = []
    for pair in pairs:
        u = geometry(pair.frames[0])[1]
        mother = pair.mother_axis
        turns = np.arctan2(u[:, 1], u[:, 0]) - math.atan2(mother[1], mother[0])
        a, b = (turns + math.pi / 2) % math.pi - math.pi / 2
        modes.append([(a + b) / math.sqrt(2), (a - b) / math.sqrt(2)])
    squares = np.square(modes)
    separate = (squares.sum(axis=0) - squares) / (len(pairs) - 1)
    shared = separate.mean(axis=1, keepdims=True)
    if np.any(separate <= 0):
        raise ValueError("degenerate training variance for the angle comparison")
    return 0.5 * np.sum(np.log(shared / separate) + squares * (1 / shared - 1 / separate), axis=1)


def pivot_errors(pair, full, width):
    """Condition on the observed turns and compare predicted center-to-center vectors."""
    x, u, _ = geometry(pair.frames[0])
    measured = x[1] - x[0]
    axis = unit(pair.mother_axis)
    if axis @ measured < 0:
        axis = -axis
    u *= np.where((u @ axis)[:, None] < 0, -1, 1)
    straight = full - width
    center = full.mean() * axis
    inner = width * axis + straight @ u / 2
    outer = 2 * center - inner
    return [np.linalg.norm(v - measured) for v in (center, inner, outer)]


def compare_measurement(pairs, output):
    """Stress-test the length convention without changing the tracked centers or axes."""
    selected = [p for p in pairs if not p.reason]
    with (output / "measurement.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(
            [
                "colony",
                "width",
                "length_model",
                "inner_cap_gap",
                "span_change",
                "total_length_change",
                "free_mae",
                "outer_mae",
                "angle_score_gain",
                "center_pivot_error",
                "inner_pivot_error",
                "outer_pivot_error",
            ]
        )
        for pair, gain in zip(selected, angle_scores(selected), strict=True):
            x, u, lengths = geometry(pair.frames[0])
            u *= np.where(np.sum(x * u, axis=1, keepdims=True) >= 0, 1, -1)
            for width in (0.8, 1, 1.2):
                for model in ("direct", "ellipse"):
                    sample = pair
                    mother = np.linalg.norm(pair.mother_axis)
                    full = lengths
                    if model == "ellipse":
                        frames = pair.frames.copy()
                        axes = frames[:, :, 4:]
                        sizes = np.linalg.norm(axes, axis=2, keepdims=True)
                        axes *= invert_axis(sizes, width) / sizes
                        sample = replace(pair, frames=frames)
                        mother = float(invert_axis(mother, width))
                        full = geometry(frames[0])[2]
                    tips = x + u * full[:, None] / 2
                    span = np.linalg.norm(tips[1] - tips[0])
                    errors = []
                    for case in (Case("free", width=width), Case("outer", 2e-4, 18, width=width)):
                        error = replay(sample, case)[1:, 0] - pair.observed()[1:, 0]
                        errors.append(np.mean(np.abs(error)))
                    writer.writerow(
                        [
                            pair.colony,
                            width,
                            model,
                            inner_cap_gap(sample, width),
                            span - mother,
                            full.sum() - mother,
                            *errors,
                            gain,
                            *pivot_errors(pair, full, width),
                        ]
                    )


def project_rods(centers, axes, lengths, width, estimator, resolution):
    """Orthographic capsule projection and an explicit center-resolution gate."""
    if resolution < 0 or estimator not in ("direct", "ellipse"):
        raise ValueError("invalid observation model")
    xy = centers[:, :2].astype(float)
    projected = axes[:, :2].astype(float)
    scale = np.linalg.norm(projected, axis=1)
    if np.any(scale == 0) or np.linalg.norm(xy[1] - xy[0]) <= resolution:
        return None
    full = lengths * scale + width
    reported = ellipse_axis(full, width) if estimator == "ellipse" else full
    return xy, unit(projected), reported


def imaging_angles(u, parent):
    """Common rotation and unsigned opening, invariant to rod labels and order."""
    delta = np.arctan2(u[:, 1], u[:, 0]) - math.atan2(parent[1], parent[0])
    common = 0.5 * math.atan2(np.sin(2 * delta).sum(), np.cos(2 * delta).sum())
    opening = math.acos(min(1.0, abs(u[0] @ u[1])))
    return np.array([common, opening])


@dataclass(frozen=True)
class Forecast:
    estimator: str
    growth: float
    added: float
    binding: float
    spread: float
    width: float = 1.0


def training_parameters(training, histories, estimator):
    """Estimate rates on other colonies, with equal weight per colony."""
    ids = {p.colony for p in training}
    distances = {}
    for row in histories:
        colony = int(row["colony"])
        if colony in ids and row["anchor"] == "effective" and row["initial_axes"] == "project":
            by_colony = distances.setdefault(float(row["binding"]), {})
            by_colony.setdefault(colony, []).append(float(row["absolute_error_distance"]))
    if not distances or any(set(group) != ids for group in distances.values()):
        raise ValueError("incomplete training histories")
    errors = {
        rate: np.mean([np.mean(values) for values in group.values()])
        for rate, group in distances.items()
    }
    added, growth, angle_power = [], [], []
    for pair in training:
        sizes = np.array([pair.initial_length, np.linalg.norm(pair.mother_axis)])
        if estimator == "ellipse":
            sizes = invert_axis(sizes, 1)
        initial, final = sizes - 1
        # The last solitary frame precedes the first paired frame by one minute.
        if pair.mother_minutes > 1 and final > initial > 0:
            rate = math.log(final / initial) / (pair.mother_minutes - 1)
            growth.append(rate)
            added.append(final * math.exp(0.5 * rate) - initial)
        u = geometry(pair.frames[0])[1]
        common, opening = imaging_angles(u, pair.mother_axis)
        angle_power.append(common**2 + (opening / 2) ** 2)
    if not growth:
        raise ValueError("no growing founders in training data")
    return Forecast(
        estimator,
        float(np.median(growth)),
        float(np.median(added)),
        min(errors, key=errors.get),
        math.sqrt(np.mean(angle_power)),
    )


def forecast_founder(initial_length, params, seed, resolution, dt=0.25):
    """Use only the founder measurement. Stop at the next split in the simulation."""
    full = initial_length
    if params.estimator == "ellipse":
        full = float(invert_axis(full, params.width))
    rate = math.expm1(params.growth * dt) / dt
    rod = (
        ms.Strain("rod")
        .with_radius(params.width / 2)
        .grows(rate)
        .divides_after_adding(params.added)
    )
    # The bounded normal is shared by both sisters, with independent draws.
    sigma = params.spread
    turn = (
        ms.planar_turn(ms.normal(0, sigma).at_least(-3 * sigma).at_most(3 * sigma), (0, 0, 1))
        if sigma
        else ms.exact_orientation()
    )
    surface = ms.Surface(
        adhesion=ms.Adhesion(strength=1, stiffness=1e-5, sites=20, binding_rate=params.binding)
    )
    model = (
        ms.Model.builder("founder forecast")
        .time_unit("min")
        .seed(seed)
        .inside(ms.Substrate().with_surface(surface))
        .mechanics(ms.Mechanics(mechanics_version=2))
        .division_orientation(turn)
        .inoculate(rod, [ms.Founder(length=full - params.width, direction=(1, 0, 0))])
        .build()
    )
    samples = []
    split = None
    # Bound the run independently of the test recording.
    for step in range(1, round(240 / dt) + 1):
        model.step(dt)
        if model.cell_count > 2:
            break
        if model.cell_count == 1:
            continue
        if split is None:
            split = model.last_step.division_events[0].split_time
        pose = project_rods(
            model.positions(),
            model.directions(),
            model.lengths(),
            params.width,
            params.estimator,
            resolution,
        )
        if pose is not None:
            x, u, sizes = pose
            samples.append((step * dt, measure(x, u), imaging_angles(u, (1, 0)), np.mean(sizes)))
    else:
        raise ValueError("no second division within forecast horizon")
    if split is None:
        raise ValueError("missing physical split")
    return split, samples


def angular_score(predictions, observation):
    """Energy score of the joint angular distribution in radians."""
    samples = np.array(predictions)
    error = np.linalg.norm(samples - observation, axis=1).mean()
    spread = np.linalg.norm(samples[:, None] - samples[None, :], axis=2).mean()
    return error - spread / 2


def compare_forecasts(pairs, output, resolution):
    """Leave out each colony before estimating the founder and link laws."""
    selected = [p for p in pairs if not p.reason]
    with (output / "inheritance.csv").open() as file:
        histories = list(csv.DictReader(file))
    rows = []
    with (output / "forecast_frames.csv").open("w", newline="") as file:
        writer = csv.writer(file)
        writer.writerow(
            [
                "colony",
                "estimator",
                "spread_fraction",
                "seed",
                "phase",
                "split_minute",
                "image_minute",
                "mean_length",
                "common",
                *METRICS,
            ]
        )
        for held in selected:
            training = [p for p in selected if p.colony != held.colony]
            truth = held.observed()
            for estimator in ("direct", "ellipse"):
                params = training_parameters(training, histories, estimator)
                # The archive does not independently identify observation noise.
                # Profile sensitivity from exact inheritance to the observed RMS.
                for fraction in (0, 0.5, 1):
                    trial = replace(params, spread=params.spread * fraction)
                    early, later, ends, separation, timing = [], [], [], [], []
                    for seed in range(12):
                        split, samples = forecast_founder(
                            held.initial_length, trial, seed, resolution
                        )
                        # Integrate over two phases of a one-minute exposure clock.
                        for phase in (0.25, 0.75):
                            images = [s for s in samples if s[0] % 1 == phase]
                            if not images:
                                continue
                            first = images[0]
                            for t, metrics, angles, length in images:
                                writer.writerow(
                                    [
                                        held.colony,
                                        estimator,
                                        fraction,
                                        seed,
                                        phase,
                                        split,
                                        t,
                                        length,
                                        angles[0],
                                        *metrics,
                                    ]
                                )
                            early.append(first[2])
                            timing.append([split, first[0], images[-1][0] - first[0]])
                            ends.append(images[-1][1])
                            separation.append(images[-1][1][0] > first[1][0])
                            later.extend(s[2] for s in images if s[0] - first[0] == 3)
                    if not ends:
                        raise ValueError(f"no resolved pair for colony {held.colony}")
                    scores = {}
                    for offset, angular in [(0, early), (3, later)]:
                        indices = np.flatnonzero(held.times == offset)
                        score = None
                        if len(indices) and angular:
                            axes = geometry(held.frames[indices[0]])[1]
                            score = angular_score(angular, imaging_angles(axes, held.mother_axis))
                        scores[f"angular_score_{offset}"] = score
                    physical, visible, duration = np.mean(timing, axis=0)
                    rows.append(
                        dict(
                            colony=held.colony,
                            estimator=estimator,
                            spread_fraction=fraction,
                            sigma=trial.spread,
                            binding=trial.binding,
                            growth=trial.growth,
                            added=trial.added,
                            resolution=resolution,
                            samples=len(ends),
                            split_time=physical,
                            first_visible=visible,
                            duration=duration,
                            separated=np.mean(separation),
                            observed_separated=int(truth[-1, 0] > truth[0, 0]),
                            **scores,
                            **dict(zip(METRICS, np.mean(ends, axis=0), strict=True)),
                            **{
                                "mae_" + key: value
                                for key, value in zip(
                                    METRICS, np.mean(np.abs(ends - truth[-1]), axis=0), strict=True
                                )
                            },
                        )
                    )
    with (output / "forecasts.csv").open("w", newline="") as file:
        table = csv.DictWriter(file, fieldnames=rows[0].keys())
        table.writeheader()
        table.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--download", action="store_true", help="fetch missing tracking files")
    parser.add_argument("--tracks", type=Path, default=Path("build/colony-tracks"))
    parser.add_argument("--output", type=Path, default=Path("build/sister-mechanics"))
    parser.add_argument(
        "--resolution",
        type=float,
        default=1.0,
        help="minimum resolved center spacing in micrometres",
    )
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    pairs = [pair_window(k, x) for k, x in tracks(args.tracks, args.download)]
    with (args.output / "cohorts.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(
            ["colony", "excluded_because", "minutes", "samples", "first_axis_alignment"]
        )
        values = []
        for pair in pairs:
            x, u, _ = geometry(pair.frames[-1])
            values.append(abs(u[0] @ unit(x[1] - x[0])))
            writer.writerow([pair.colony, pair.reason, pair.times[-1], len(pair.times), values[-1]])
    print(f"All {len(values)} colonies, mean alignment {np.mean(values):.4f}")
    print(f"Replaying {sum(not p.reason for p in pairs)} isolated pairs")
    with (args.output / "poles.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["colony", "minute", "outer_motion", "inner_motion"])
        for pair in pairs:
            if not pair.reason:
                for t, motion in zip(pair.times, relative_tip_motion(pair), strict=True):
                    writer.writerow([pair.colony, t, *motion])
    with (args.output / "caps.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["colony", "width", "inner_cap_gap"])
        for pair in pairs:
            if not pair.reason:
                for width in (0.8, 1, 1.2):
                    writer.writerow([pair.colony, width, inner_cap_gap(pair, width)])
    compare_measurement(pairs, args.output)
    compare(pairs, args.output)
    compare_delayed(pairs, args.output)
    compare_history(pairs, args.output)
    compare_forecasts(pairs, args.output, args.resolution)
    print(args.output / "summary.csv")


if __name__ == "__main__":
    main()
