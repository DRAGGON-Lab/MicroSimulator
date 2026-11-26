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


def cycles(rows, burn_in):
    # The flag appears on the first image containing the daughter. Parent
    # length is its last intact observation, one frame before the next flag.
    events = np.flatnonzero(rows[:, 1] == 1)
    records, counts = [], Counter()
    for i, j in zip(events[burn_in:], events[burn_in + 1 :], strict=False):
        segment = rows[i : j + 1]
        birth, division = rows[i, 2] * PIXEL_UM, rows[j - 1, 2] * PIXEL_UM
        duration = rows[j, 0] - rows[i, 0]
        if not np.isfinite(segment[:-1]).all() or not np.allclose(np.diff(segment[:, 0]), 1.0):
            counts["gap_or_nonfinite"] += 1
            continue
        if birth <= 0 or division <= birth or duration <= 0 or np.any(segment[:-1, 2] <= 0):
            counts["nonpositive"] += 1
            continue
        # OLS specific elongation from all intact frames within the cycle.
        # The sign of its numerator is the sign of the fitted log-length slope.
        times = segment[:-1, 0]
        if np.dot(times - times.mean(), np.log(segment[:-1, 2])) <= 0:
            counts["nonpositive_growth_rate"] += 1
            continue
        records.append([birth, division, duration])
    counts["included"] += len(records)
    return records, counts


def observed(path):
    if digest(path) != ARCHIVE_SHA:
        raise ValueError("Wang source archive checksum mismatch")
    seen, groups, records = {}, [], []
    sources = Counter()
    counts = Counter()
    with zipfile.ZipFile(path) as archive:
        for name in sorted(archive.namelist()):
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
            header, *body = raw.splitlines()
            if header.split()[:3] not in (
                [b"time", b"division", b"length"],
                [b"index", b"division", b"length"],
            ):
                raise ValueError(f"unexpected header in {name}")
            traj = np.loadtxt(body, usecols=(0, 1, 2), ndmin=2)
            if not np.isin(traj[:, 1], (0, 1)).all():
                raise ValueError(f"unexpected division flag in {name}")
            cycles_in_mother, reasons = cycles(traj, BURN)
            counts.update(reasons)
            # Hierarchical sampling. Resample independent acquisition dates.
            date = identity[0]
            records.extend(cycles_in_mother)
            groups.extend([date] * len(cycles_in_mother))
            sources[date] += len(cycles_in_mother)
    if not records:
        raise ValueError("empty old-pole cycle set")
    records, groups = np.array(records), np.array(groups)
    return {
        "archive_sha256": ARCHIVE_SHA,
        "trajectories": len(seen),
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
