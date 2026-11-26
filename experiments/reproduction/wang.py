"""Compare frozen predictions to the experimental MG1655 old-pole trajectories."""

import argparse
import hashlib
import json
import re
import zipfile
from collections import Counter
from pathlib import Path

import numpy as np
from inputs import save
from mother_machine import metrics
from mother_machine_transfer import BURN, PROTOCOL_SHA, compare, summarize

ARCHIVE_SHA = "12536aaa3a51421eabfebe6a7db4a1c5fd39bdfd9bba181cf9cdbea827d9cf30"
PIXEL_UM = 0.0645
MOTHER = re.compile(r"ch\d+_cell0\.dat\Z")


def digest(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def measure_cycle(frames, next_time):
    """Score intact camera frames in archive units, ending at the next daughter flag."""
    times, lengths = frames[:, 0], frames[:, 2]
    if (
        not np.isfinite(frames).all()
        or not np.allclose(np.diff(times), 1.0)
        or not np.isclose(next_time - times[-1], 1.0)
    ):
        return None, "gap_or_nonfinite"
    if (lengths <= 0).any() or lengths[-1] <= lengths[0]:
        return None, "nonpositive"
    centered = times - times.mean()
    rate = np.dot(centered, np.log(lengths)) / np.dot(centered, centered)
    if rate <= 0:
        return None, "nonpositive_growth_rate"
    return (lengths[0] * PIXEL_UM, lengths[-1] * PIXEL_UM, next_time - times[0], rate), None


def measured_cycles(rows, burn_in):
    # The first image containing the daughter carries the division flag.
    events = np.flatnonzero(rows[:, 1] == 1)
    for k in range(burn_in, len(events) - 1):
        i, j = events[k : k + 2]
        measurement, reason = measure_cycle(rows[i:j], rows[j, 0])
        yield k + 1, i, measurement, reason


def cycles(rows, burn_in):
    records, counts = [], Counter()
    for _, _, measurement, reason in measured_cycles(rows, burn_in):
        if reason is None:
            records.append(list(measurement[:3]))
        else:
            counts[reason] += 1
    counts["included"] += len(records)
    return records, counts


def read_track(raw, name):
    header, *body = raw.splitlines()
    if header.split()[:3] not in (
        [b"time", b"division", b"length"],
        [b"index", b"division", b"length"],
    ):
        raise ValueError(f"unexpected header in {name}")
    if not body:
        return np.empty((0, 3))
    traj = np.loadtxt(body, usecols=(0, 1, 2), ndmin=2)
    if not np.isin(traj[:, 1], (0, 1)).all():
        raise ValueError(f"unexpected division flag in {name}")
    return traj


def tracks(path, counts, *, paired=False):
    if digest(path) != ARCHIVE_SHA:
        raise ValueError("Wang source archive checksum mismatch")
    seen = {}
    with zipfile.ZipFile(path) as archive:
        names = set(archive.namelist())
        for name in sorted(names):
            member = Path(name)
            if (
                len(member.parts) < 5
                or member.parts[0].startswith("__")
                or member.parts[1] != "E. coli MG1655 (CGSC 6300)"
                or not MOTHER.fullmatch(member.name)
            ):
                continue
            raw = archive.read(name)
            # The deposit repeats some trajectories in a "dead" subdirectory.
            identity = tuple(p for p in member.parts[2:] if p != "dead")
            checksum = hashlib.sha256(raw).hexdigest()
            if identity in seen:
                if seen[identity] != checksum:
                    raise ValueError(f"conflicting copies of trajectory {identity}")
                counts["duplicate_trajectories"] += 1
                continue
            seen[identity] = checksum
            sister = name.removesuffix("_cell0.dat") + "_cell1.dat"
            daughter = None
            if paired and sister in names:
                daughter = read_track(archive.read(sister), sister)
            yield identity, read_track(raw, name), daughter


def observed(path):
    groups, records = [], []
    sources, counts = Counter(), Counter()
    total = 0
    for identity, traj, _ in tracks(path, counts):
        total += 1
        cycles_in_mother, reasons = cycles(traj, BURN)
        counts.update(reasons)
        date = identity[0]
        records.extend(cycles_in_mother)
        groups.extend([date] * len(cycles_in_mother))
        sources[date] += len(cycles_in_mother)
    if not records:
        raise ValueError("empty old-pole cycle set")
    records, groups = np.array(records), np.array(groups)
    return {
        "archive_sha256": ARCHIVE_SHA,
        "trajectories": total,
        "cycle_counts": dict(counts),
        "included_by_date": dict(sources),
        "date_metrics": {date: metrics(records[groups == date]) for date in sorted(sources)},
        "measured": summarize(records, groups),
    }


def score(path, predictions):
    args = json.loads(predictions.read_text())
    if args["protocol_sha256"] != PROTOCOL_SHA:
        raise ValueError("predictions use a different protocol")
    result = observed(path)
    prediction = args["Wang"]["predicted"]["birth_conditioned"]
    result.update(
        {
            "predictions_sha256": digest(predictions),
            "protocol_sha256": PROTOCOL_SHA,
            "backend": args["backend"],
            "predicted": prediction,
            "score": compare(prediction, result["measured"]),
        }
    )
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("predictions", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    save(args.output, score(args.archive, args.predictions))
