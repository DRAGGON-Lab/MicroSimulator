"""Predict cross-medium size control on the selected native backend."""

import argparse
import io
import math
import random
import zipfile
from pathlib import Path
from typing import NamedTuple

import numpy as np
from inputs import INPUTS, save, verified
from microsimulator import (
    BackendKind,
    BirthConditionedDivision,
    CellInit,
    ControllerStep,
    DivisionEvent,
    Simulation,
    UniformLengthDivision,
)
from mother_machine import DT, RADIUS, SEED, metrics

QUANTILES = [0.1, 0.5, 0.9]
N_LINEAGES, BURN, KEEP = 32, 8, 32
MEASURES = [
    "added_vs_birth_slope",
    "birth_quantiles_um",
    "added_quantiles_um",
    "generation_quantiles_min",
    "division_quantiles_um",
]
PROTOCOL_SHA = "4d419f87b4e7119be942b650027e8050d6caa20868ba0ccaaa7abe95ea365dea"


def summarize(records, groups):
    """Percentile intervals from 999 cluster bootstrap draws with replacement."""
    groups, inverse = np.unique(groups, return_inverse=True)
    if len(groups) < 2:
        raise ValueError("at least two independent clusters required")
    blocks = [records[inverse == i] for i in range(len(groups))]
    rng = np.random.default_rng(71)
    samples = []
    for draw in rng.integers(len(blocks), size=(999, len(blocks))):
        rows = np.concatenate([blocks[i] for i in draw])
        samples.append(stat_vector(rows))
    report = metrics(records)
    report["division_quantiles_um"] = np.quantile(records[:, 1], QUANTILES).tolist()
    low, high = np.quantile(samples, [0.025, 0.975], axis=0)
    report["clusters"] = len(groups)
    report["cluster_intervals"] = dict(
        zip(
            MEASURES,
            [[low[0], high[0]]]
            + [np.column_stack((low[i : i + 3], high[i : i + 3])).tolist() for i in (1, 4, 7, 10)],
            strict=True,
        )
    )
    return report


def stat_vector(rows):
    birth, division, duration = rows.T
    added = division - birth
    centered = birth - birth.mean()
    slope = np.sum(centered * added) / np.sum(centered**2)
    return [
        slope,
        *np.quantile(birth, QUANTILES),
        *np.quantile(added, QUANTILES),
        *np.quantile(duration, QUANTILES),
        *np.quantile(division, QUANTILES),
    ]


def compare(prediction, observation):
    result = {}
    for key in MEASURES:
        values = np.atleast_1d(prediction[key])
        intervals = np.atleast_2d(observation["cluster_intervals"][key])
        result[key] = {
            "errors": (values - observation[key]).tolist(),
            "inside_cluster_interval": (
                (values >= intervals[:, 0]) & (values <= intervals[:, 1])
            ).tolist(),
        }
    return result


def jun_data(path):
    tables = {}
    with zipfile.ZipFile(verified(path, "Ecoli_data.zip")) as archive:
        for name in sorted(archive.namelist()):
            if name.startswith("E. coli") and name.endswith(".txt"):
                with io.TextIOWrapper(archive.open(name), newline=None) as stream:
                    table = np.loadtxt(stream, skiprows=1)
                keep = np.isfinite(table).all(axis=1) & (table[:, 2:7] > 0).all(axis=1)
                tables[Path(name).stem] = (table[keep], int(sum(~keep)))
    if len(tables) != 7:
        raise ValueError("expected seven Jun media")
    return tables


def fit(tables, rate):
    media = []
    for rows in tables:
        birth, division, added = rows[:, 4:7].T
        slope, intercept = np.polyfit(birth, added, 1)
        predicted = intercept + slope * birth
        if (predicted <= 0).any():
            raise ValueError("conditional mean outside model domain")
        growth = rows[:, 2] * math.log(2)
        media.append(
            (
                growth.mean(),
                birth.mean(),
                added.mean(),
                slope,
                np.std(added / predicted),
                np.std(growth) / growth.mean(),
                np.std(division) / division.mean(),
            )
        )
    rates, sizes, adds, slopes, add_cvs, rate_cvs, division_cvs = np.array(media).T

    def transfer(values):
        return np.exp(np.polyval(np.polyfit(rates, np.log(values), 1), rate))

    return {
        "rate_per_min": rate,
        "reference_birth": transfer(sizes),
        "mean_added": transfer(adds),
        "slope": slopes.mean(),
        "residual_cv": add_cvs.mean(),
        "rate_cv": rate_cvs.mean(),
        "division_cv": division_cvs.mean(),
    }


class LineageCycle(NamedTuple):
    track: int
    generation: int  # One-based cycle index within the track.
    start: float
    duration: float
    birth: float
    division: float


def lineage_cycles(
    parameters, mode, backend, device_index, generations=BURN + KEEP, partition=None, *, seed=SEED
):
    birth, added = parameters["reference_birth"], parameters["mean_added"]
    if mode == "absolute":
        spread = (birth + added) * math.sqrt(3) * parameters["division_cv"]
        policy = UniformLengthDivision(
            max(2 * RADIUS, birth + added - spread - 2 * RADIUS),
            birth + added + spread - 2 * RADIUS,
        )
    else:
        policy = BirthConditionedDivision(
            added,
            birth,
            parameters["slope"] if mode == "birth_conditioned" else 0.0,
            parameters["residual_cv"],
        )
    rng, rates = random.Random(seed), random.Random(seed + 1)
    sigma = math.sqrt(math.log1p(parameters["rate_cv"] ** 2))
    sim = Simulation(backend, device_index=device_index)
    for track in range(N_LINEAGES):
        founder = CellInit()
        founder.radius, founder.length = RADIUS, birth - 2 * RADIUS
        state = {}
        (cid,) = policy.initialize_founders(sim, state, rng, (founder,))
        start = 0.0
        for gen in range(generations):
            cell = sim.cell(cid)
            pole = cell.length + 2 * cell.radius
            target = state[policy.state_key]["targets"][str(cid)] + 2 * cell.radius
            mu = parameters["rate_per_min"] * rates.lognormvariate(-0.5 * sigma**2, sigma)
            sim.set_cell_attributes(cid, mu, 0)
            # With constant rate, a single native exponential step lands at the
            # first observation time above target; rounding is checked below.
            elapsed = max(0, math.floor(math.log(target / pole) / (mu * DT)) + 1) * DT
            sim.step(elapsed)
            ctx = ControllerStep(sim, gen, sim.time, rng, state)
            if not policy.requests(ctx):
                sim.step(DT)
                elapsed += DT
                ctx = ControllerStep(sim, gen, sim.time, rng, state)
            (request,) = policy.requests(ctx)
            parent = sim.cell(request.parent_id)
            division = parent.length + 2 * parent.radius
            fraction = request.first_fraction if partition is None else partition(gen + 1, parent)
            first, second = sim.divide(request.parent_id, fraction)
            event = DivisionEvent(parent, sim.cell(first), sim.cell(second))
            policy.on_division(ctx, event)
            policy.forget(ctx, (second,))
            sim.remove_cell(second)
            cid = first
            yield LineageCycle(track, gen + 1, start, elapsed, pole, division)
            start += elapsed
        sim.remove_cell(cid)


def lineage(parameters, mode, backend, device_index):
    records = [
        (c.birth, c.division, c.duration)
        for c in lineage_cycles(parameters, mode, backend, device_index)
        if c.generation > BURN
    ]
    return summarize(np.array(records), np.repeat(np.arange(N_LINEAGES), KEEP))


def predict(data, backend, device_index):
    tables = jun_data(data)
    growth = {k: rows[:, 2].mean() * math.log(2) for k, (rows, _) in tables.items()}
    device = Simulation(backend, device_index=device_index).backend_info
    if device.kind != backend or not device.native:
        raise RuntimeError("selected backend must execute natively")
    out = {
        "protocol_sha256": PROTOCOL_SHA,
        "jun_archive_sha256": INPUTS["Ecoli_data.zip"][1],
        "device": device.device,
        "backend": backend.name,
        "device_index": device_index,
        "Jun": {},
        "Wang": {},
    }
    for name in (*tables, "Wang"):
        training = [rows for k, (rows, _) in tables.items() if k != name]
        parameters = fit(training, growth["TSB" if name == "Wang" else name])
        modes = (
            ("birth_conditioned",) if name == "Wang" else ("absolute", "adder", "birth_conditioned")
        )
        result = {
            "training_media": sorted(k for k in tables if k != name),
            "parameters": parameters,
            "predicted": {mode: lineage(parameters, mode, backend, device_index) for mode in modes},
        }
        if name == "Wang":
            out["Wang"] = result
        else:
            rows, excluded = tables[name]
            measured = summarize(rows[:, [4, 5, 3]], rows[:, 0])
            out["Jun"][name] = {
                **result,
                "measured": measured,
                "excluded": excluded,
                "scores": {mode: compare(result["predicted"][mode], measured) for mode in modes},
            }
    out["mean_absolute_slope_error"] = {
        mode: np.mean(
            [
                abs(v["scores"][mode]["added_vs_birth_slope"]["errors"][0])
                for v in out["Jun"].values()
            ]
        )
        for mode in ("absolute", "adder", "birth_conditioned")
    }
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--backend", choices=("cpu", "metal", "cuda"), required=True)
    parser.add_argument("--device-index", type=int, default=0)
    args = parser.parse_args()
    save(args.output, predict(args.data, BackendKind[args.backend.upper()], args.device_index))
