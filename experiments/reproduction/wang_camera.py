"""Compare Wang camera measurements with the same observations of native lineages."""

import argparse
import math
import random
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np
from inputs import INPUTS, save
from microsimulator import BackendKind, Simulation
from mother_machine import SEED
from mother_machine_transfer import (
    BURN,
    KEEP,
    N_LINEAGES,
    fit,
    jun_data,
    lineage_cycles,
    stat_vector,
)
from wang import ARCHIVE_SHA, PIXEL_UM, measure_cycle, measured_cycles, tracks

WINDOWS = {"early": (BURN + 1, BURN + KEEP), "late": (51, 82)}


def summary(records):
    rows = np.asarray(records)
    stats = stat_vector(rows[:, :3])
    return {
        "cycles": len(rows),
        "added_vs_birth_slope": float(stats[0]),
        "birth_um": stats[1:4],
        "added_um": stats[4:7],
        "duration_min": stats[7:10],
        "division_um": stats[10:13],
    }


def camera_frames(cycle, phase):
    """One continuous one-minute camera clock per track. Cell events stay on native time."""
    if not 0 <= phase < 1:
        raise ValueError("camera phase must be in [0, 1) minute")
    first = math.ceil(cycle.start - phase)
    next_flag = math.ceil(cycle.start + cycle.duration - phase)
    times = np.arange(first, next_flag) + phase
    if not len(times):
        raise ValueError("entire cycle occurred between exposures; no daughter flag is observable")
    # Constant-rate native pole growth has a log-linear trajectory between these endpoints.
    mu = math.log(cycle.division / cycle.birth) / cycle.duration
    lengths = cycle.birth * np.exp(mu * (times - cycle.start)) / PIXEL_UM
    flags = np.zeros(len(times))
    flags[0] = 1
    return np.column_stack([times, flags, lengths]), next_flag + phase


def daughter_shares(mother, daughter, audit):
    """Match two newborns at the same exposure. cell1 may also contain an older row there."""
    newborns = defaultdict(list)
    if daughter is not None:
        for t, flag, length in daughter:
            if flag == 1:
                newborns[t].append(length)
    result = []
    for age, i in enumerate(np.flatnonzero(mother[:, 1] == 1), 1):
        t, _, old = mother[i]
        matches = newborns.get(t, [])
        if len(matches) != 1:
            audit["missing_or_ambiguous_sister"] += 1
            continue
        young = matches[0]
        if i == 0 or t != mother[i - 1, 0] + 1:
            audit["missing_parent_frame"] += 1
            continue
        parent = mother[i - 1, 2]
        if not all(np.isfinite(v) and v > 0 for v in (old, young, parent)):
            audit["invalid_lengths"] += 1
            continue
        # Broad same-family check allowing growth, reframing and segmentation uncertainty.
        if not 0.8 <= (old + young) / parent <= 1.25:
            audit["failed_family_length_check"] += 1
            continue
        audit["paired"] += 1
        result.append((age, old / (old + young)))
    return result


def observation(data):
    records, shares = defaultdict(list), defaultdict(list)
    audit, pairing = Counter(), Counter()
    for identity, mother, daughter in tracks(data / "wang.zip", audit, paired=True):
        date = identity[0]
        shares[date].extend(daughter_shares(mother, daughter, pairing))
        for age, _, row, reason in measured_cycles(mother, BURN):
            if reason is None:
                records[date].append((age, *row))
            else:
                audit[reason] += 1
    return (
        {k: np.array(v) for k, v in records.items()},
        {k: np.array(v) for k, v in shares.items()},
        dict(audit),
        dict(pairing),
    )


def in_window(rows, window):
    low, high = WINDOWS[window]
    return rows[(rows[:, 0] >= low) & (rows[:, 0] <= high), 1:]


def age_pools(shares):
    return shares[shares[:, 0] <= 50, 1], shares[(shares[:, 0] >= 51) & (shares[:, 0] <= 82), 1]


def empirical_partition(shares, seed=SEED):
    # Rows describe the daughter born at the *end* of the current native cycle.
    young, old = (np.sort(pool) for pool in age_pools(shares))
    rng = random.Random(seed + 3)

    def sample(generation, parent):
        pool = old if generation + 1 >= 51 else young
        diameter = 2 * parent.radius
        pole = parent.length + diameter
        # Each daughter must accommodate two hemispheres. Native fractions divide
        # the remaining cylinder after allocating a diameter to each daughter.
        if pole == 2 * diameter:
            return 0.5
        low = np.searchsorted(pool, diameter / pole, side="right")
        high = np.searchsorted(pool, 1 - diameter / pole, side="left")
        if high <= low:
            raise ValueError("no measured partition is compatible with native rod geometry")
        share = pool[rng.randrange(low, high)]
        return float((share * pole - diameter) / (pole - 2 * diameter))

    return sample


def simulate(parameters, backend, device_index, generations, shares=None, *, seed=SEED):
    rng = random.Random(seed + 2)
    phases = [rng.random() for _ in range(N_LINEAGES)]
    events, camera = [], []
    exclusions = Counter()
    partition = None if shares is None else empirical_partition(shares, seed)
    for c in lineage_cycles(
        parameters, "birth_conditioned", backend, device_index, generations, partition, seed=seed
    ):
        frames, next_time = camera_frames(c, phases[c.track])
        row, reason = measure_cycle(frames, next_time)
        events.append((c.generation, c.birth, c.division, c.duration))
        if reason is None:
            camera.append((c.generation, *row[:3]))
        else:
            exclusions[reason] += 1
    out = {"camera_exclusions": dict(exclusions)}
    for mode, rows in (("event", events), ("camera", camera)):
        rows = np.array(rows)
        out[mode] = {
            w: summary(in_window(rows, w)) for w, (_, hi) in WINDOWS.items() if hi <= generations
        }
    return out


def assess(data, backend, device_index):
    tables = jun_data(data)
    training = [rows for rows, _ in tables.values()]
    records, shares, exclusions, pairing = observation(data)
    device = Simulation(backend, device_index=device_index).backend_info
    if not device.native or device.kind != backend:
        raise RuntimeError("requested native device is unavailable")
    all_rows = np.concatenate(list(records.values()))
    early = in_window(all_rows, "early")
    rate = float(early[:, 3].mean())
    proxy = float(tables["TSB"][0][:, 2].mean() * math.log(2))
    result = {
        "backend": backend.name,
        "device": device.device,
        "device_index": device_index,
        "wang_archive_sha256": ARCHIVE_SHA,
        "jun_archive_sha256": INPUTS["Ecoli_data.zip"][1],
        "quantiles": [0.1, 0.5, 0.9],
        "cycle_windows": WINDOWS,
        "seed": SEED,
        "tracks_simulated": N_LINEAGES,
        "excluded": exclusions,
        "sister_pairing": pairing,
        "observed": {w: summary(in_window(all_rows, w)) for w in WINDOWS},
        "pooled_rate_per_min": rate,
        "proxy_rate_per_min": proxy,
        "pooled": {},
        "by_test_date": {},
    }
    for label, mu in (("proxy_rate", proxy), ("matched_rate", rate)):
        result["pooled"][label] = simulate(fit(training, mu), backend, device_index, BURN + KEEP)
    tail_errors = defaultdict(lambda: defaultdict(list))
    models = ("equal", "mean_partition", "measured_partition")
    for date in sorted(records):
        train = np.concatenate([v for d, v in records.items() if d != date])
        pairs = np.concatenate([v for d, v in shares.items() if d != date])
        mu = float(in_window(train, "early")[:, 3].mean())
        params = fit(training, mu)
        young, old = age_pools(pairs)
        mean_shares = np.array([(1, young.mean()), (51, old.mean())])
        row = {
            "training_dates": sorted(records.keys() - {date}),
            "training_rate_per_min": mu,
            "training_pairs": {
                window: {
                    "count": len(pool),
                    "mean": float(pool.mean()),
                    "quantiles": np.quantile(pool, [0.1, 0.5, 0.9]).tolist(),
                }
                for window, pool in (("1-50", young), ("51-82", old))
            },
            "measured": {w: summary(in_window(records[date], w)) for w in WINDOWS},
        }
        for label, distribution in zip(models, (None, mean_shares, pairs), strict=True):
            for seed in (SEED, SEED + 100, SEED + 200):
                prediction = simulate(
                    params, backend, device_index, WINDOWS["late"][1], distribution, seed=seed
                )["camera"]
                if seed == SEED:
                    row[label] = prediction
                for window in WINDOWS:
                    error = (
                        prediction[window]["birth_um"][2] - row["measured"][window]["birth_um"][2]
                    )
                    tail_errors[seed][window, label].append(abs(error))
        result["by_test_date"][date] = row
    result["test_date_birth_p90_mae_um_by_seed"] = {
        seed: {w: {label: float(np.mean(errors[w, label])) for label in models} for w in WINDOWS}
        for seed, errors in tail_errors.items()
    }
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("data", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--backend", required=True, choices=("cpu", "metal", "cuda"))
    p.add_argument("--device-index", type=int, default=0)
    args = p.parse_args()
    save(args.output, assess(args.data, BackendKind[args.backend.upper()], args.device_index))
