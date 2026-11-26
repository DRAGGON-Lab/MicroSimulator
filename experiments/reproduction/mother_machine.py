"""Measure size control in held-out fields and native lineages in all seven Jun media."""

import argparse
import io
import zipfile
from pathlib import Path

import numpy as np
from inputs import save, verified
from microsimulator import CellInit, Simulation

RADIUS = 0.35  # assumed effective radius; the archive omits widths
DT = 0.25  # min
SEED = 42


def metrics(records):
    b, d, t = np.array(records).T
    return {
        "cycles": len(b),
        "added_vs_birth_slope": float(np.polyfit(b, d - b, 1)[0]),
        "birth_quantiles_um": np.quantile(b, [0.1, 0.5, 0.9]).tolist(),
        "added_quantiles_um": np.quantile(d - b, [0.1, 0.5, 0.9]).tolist(),
        "generation_quantiles_min": np.quantile(t, [0.1, 0.5, 0.9]).tolist(),
    }


def slope_interval(records, groups):
    # Resample fields (or complete generated lineages), preserving the covariance
    # and size of each cluster. Sufficient statistics give the pooled OLS slope.
    b, d, _ = np.asarray(records).T
    a = d - b
    stats = []
    for group in np.unique(groups):
        g = groups == group
        stats.append([g.sum(), b[g].sum(), a[g].sum(), (b[g] ** 2).sum(), (b[g] * a[g]).sum()])
    rng = np.random.default_rng(71)
    n, bs, ads, bb, ba = (
        np.array(stats)[rng.integers(len(stats), size=(2000, len(stats)))].sum(axis=1).T
    )
    return np.quantile((ba - bs * ads / n) / (bb - bs**2 / n), [0.025, 0.975]).tolist()


def founder(sim, birth):
    cell = CellInit()
    cell.radius, cell.length = RADIUS, birth - 2 * RADIUS
    return sim.add_cell(cell)


def cycle(sim, cid, target, rate):
    birth = sim.cell(cid).length + 2 * RADIUS
    # L(t) = L_birth * 2**(rate*t) using the authors' fitted doublings/min.
    # Convert pole-length growth to the native cylinder-length growth coefficient.
    change = np.expm1(rate * DT * np.log(2)) / DT
    steps = 0
    while True:
        length = sim.cell(cid).length
        pole = length + 2 * RADIUS
        if pole >= max(target, 4 * RADIUS):
            break
        sim.set_cell_attributes(cid, change * pole / length, 0)
        sim.step(DT)
        steps += 1
        if steps > 100000:
            raise RuntimeError("cycle did not finish")
    first, second = sim.divide(cid, 0.5)
    sim.remove_cell(second)
    if abs(2 * (sim.cell(first).length + 2 * RADIUS) - pole) > 1e-5:
        raise RuntimeError("division failed the pole-length balance")
    return first, (birth, pole, steps * DT)


def evaluate(table):
    # Exclude cycles with invalid or unobservable duration, growth or size increment.
    keep = (table[:, 2:4] > 0).all(axis=1) & (table[:, 6] > 0)
    rows = table[keep]
    even = rows[:, 0].astype(int) % 2 == 0
    train, test = rows[even], rows[~even]
    slope, intercept = np.polyfit(train[:, 4], train[:, 6], 1)
    residual = train[:, 6] - (intercept + slope * train[:, 4])
    test_records = test[:, [4, 5, 3]]
    output = {
        "excluded": int(sum(~keep)),
        "training_cycles": len(train),
        "training_fields": np.unique(train[:, 0]).tolist(),
        "test_fields": np.unique(test[:, 0]).tolist(),
        "training_slope": slope,
        "measured": metrics(test_records),
        "measured_slopes_by_field": [
            metrics(test_records[test[:, 0] == f])["added_vs_birth_slope"]
            for f in np.unique(test[:, 0])
        ],
    }
    output["measured"]["cluster_slope_interval"] = slope_interval(test_records, test[:, 0])
    for policy in ("absolute", "adder", "birth_dependent"):
        rng = np.random.default_rng(SEED)
        sim = Simulation()

        def target(birth, j, policy=policy):
            if policy == "absolute":
                return train[j, 5]
            if policy == "adder":
                return birth + train[j, 6]
            return birth + max(0.0, intercept + slope * birth + residual[j])

        conditional = []
        for b in test[:, 4]:
            j = rng.integers(len(train))
            child, record = cycle(sim, founder(sim, b), target(b, j), train[j, 2])
            conditional.append(record)
            sim.remove_cell(child)
        lineage = []
        for _ in range(32):
            cid = founder(sim, rng.choice(train[:, 4]))
            for generation in range(40):
                b = sim.cell(cid).length + 2 * RADIUS
                j = rng.integers(len(train))
                cid, record = cycle(sim, cid, target(b, j), train[j, 2])
                if generation >= 8:
                    lineage.append(record)
            sim.remove_cell(cid)
        output[policy] = {"conditional": metrics(conditional), "lineage": metrics(lineage)}
        output[policy]["lineage"]["cluster_slope_interval"] = slope_interval(
            lineage, np.repeat(np.arange(32), 32)
        )
        output[policy]["conditional"]["cluster_slope_interval"] = slope_interval(
            conditional, test[:, 0]
        )
    return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    report = {}
    with zipfile.ZipFile(verified(args.data, "Ecoli_data.zip")) as archive:
        for name in sorted(archive.namelist()):
            if name.startswith("E. coli") and name.endswith(".txt"):
                with io.TextIOWrapper(archive.open(name), newline=None) as stream:
                    report[Path(name).stem] = evaluate(np.loadtxt(stream, skiprows=1))
    if len(report) != 7:
        raise ValueError("expected seven media")
    save(args.output, report)
