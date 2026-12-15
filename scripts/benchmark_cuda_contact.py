"""Compare three staged MicroSimulator packages on the same CUDA device."""

import argparse
import csv
import hashlib
import itertools
import json
import math
import random
import subprocess
import sys
import time
from contextlib import ExitStack
from pathlib import Path

CASES = (
    "aligned-4096",
    "mixed-4096",
    "mixed-16384",
    "divide-1024",
    "dense-64",
    "dense-256",
    "dense-1024",
    "trap",
    "fine",
)


def build_model(ms, case, seed):
    if case in ("trap", "fine"):
        example = Path(__file__).resolve().parents[1] / "examples" / "microfluidic_trap.py"
        model, _ = ms.build_model(example, ms.ModelContext(ms.BackendKind.CUDA, 0, seed=seed))
        if case == "fine":
            definition = model.run_definition
            lattice = definition["spec"]["model"]["spec"]["numerics"]["lattice"]
            lattice["spacing"] = [1.0, 1.0, 0.375]
            model = ms.Model.from_definition(definition, ms.Backend(ms.BackendKind.CUDA, 0))
        return model, 0.001, 60
    shape, size = case.split("-")
    count = int(size)
    side = math.ceil(math.sqrt(count))
    pitch = {"dense": 5.1, "divide": 10.0}.get(shape, 5.0)
    growing = shape in ("dense", "divide")
    rng = random.Random(seed)
    founders = []
    for i in range(count):
        angle = rng.uniform(0, 2 * math.pi)
        axis = (1.0, 0.0, 0.0) if shape == "aligned" else (math.cos(angle), math.sin(angle), 0.0)
        length = rng.uniform(2.0, 3.95) if growing else 2.0 + i % 3 / 8
        founders.append(
            ms.Founder(
                position=(i % side * pitch, i // side * pitch, 0.0),
                direction=axis,
                length=length,
                radius=0.5,
            )
        )
    strain = (
        ms.Strain("cell")
        .grows(0.8 if growing else 0.2)
        .divides_when(ms.cell.length >= 4.0, ms.Jitter.XY)
    )
    model = (
        ms.Model.builder("colony")
        .on(ms.Backend(ms.BackendKind.CUDA, 0))
        .seed(seed)
        .inoculate(strain, founders)
        .mechanics(ms.Mechanics())
        .build()
    )
    dt, steps = {"dense": (0.02, 120), "divide": (0.01, 64)}.get(shape, (0.001, 80))
    return model, dt, steps


def measure(ms, case, seed):
    import numpy as np

    model, dt, steps = build_model(ms, case, seed)
    for _ in range(5):
        model.step(dt)
    start = time.perf_counter_ns()
    for _ in range(steps):
        model.step(dt)
    arrays = [model.ids(), model.positions(), model.directions(), model.lengths()]
    if case in ("trap", "fine"):
        arrays.append(model.simulation.signal_levels)
    elapsed = time.perf_counter_ns() - start
    digest = hashlib.sha256(b"".join(np.asarray(a).tobytes() for a in arrays))
    return round(elapsed / steps / 1000, 3), model.cell_count, digest.hexdigest()


def worker(package):
    sys.path.insert(0, str(package))
    import microsimulator as ms
    import microsimulator._core as core

    if not Path(core.__file__).resolve().is_relative_to(package):
        raise RuntimeError(f"Unexpected extension {core.__file__}")
    for request in sys.stdin:
        print(json.dumps(measure(ms, *json.loads(request))), flush=True)


def compare(packages):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(
        ["case", "round", "seed", "order", "base_us", "off_us", "on_us", "final_cells", "sha256"]
    )
    with ExitStack() as stack:
        workers = {}
        for label, package in zip("BFG", packages, strict=True):
            process = stack.enter_context(
                subprocess.Popen(
                    [sys.executable, __file__, "--worker", str(package.resolve())],
                    text=True,
                    stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                )
            )
            stack.callback(process.stdin.close)
            workers[label] = process
        for case in CASES:
            for i, seed in enumerate((42, 173, 901) * 4):
                # Each variant occupies every position four times.
                order = list(itertools.permutations(workers))[i % 6]
                results = {}
                for label in order:
                    process = workers[label]
                    print(json.dumps([case, seed]), file=process.stdin, flush=True)
                    results[label] = json.loads(process.stdout.readline())
                if len({tuple(r[1:]) for r in results.values()}) != 1:
                    raise RuntimeError(f"State mismatch {case} {seed} {results}")
                writer.writerow(
                    [
                        case,
                        i + 1,
                        seed,
                        "".join(order),
                        *(results[k][0] for k in workers),
                        *results["B"][1:],
                    ]
                )
                sys.stdout.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("packages", nargs="*", type=Path, help="base, loop OFF, loop ON")
    args = parser.parse_args()
    if args.worker:
        worker(args.worker)
    elif len({p.resolve() for p in args.packages}) == 3 and len(args.packages) == 3:
        compare(args.packages)
    else:
        parser.error("provide three distinct package roots")
