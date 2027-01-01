"""Compare five-state trap snapshots at time 0.25 across seeds and resolutions.

Run with python scripts/check_eps_trap.py from the repository root. Each row
checks the viewer amounts against the runtime. The floor area uses a fixed
illustrative film density cutoff, independent of the viewer color scale.
"""

import json
import math
from pathlib import Path
from typing import Any, cast

import microsimulator as ms


def snapshot(seed: int, dx: float, dt: float) -> None:
    context = ms.ModelContext(ms.BackendKind.CPU, 0, seed, experimental_eps=True)
    path = Path(__file__).resolve().parents[1] / "examples/microfluidic_trap_eps_fragments.py"
    document = ms.build_model(path, context)[0].run_definition
    run = cast(dict[str, Any], document["spec"])
    spec = run["model"]["spec"]
    spec["numerics"]["lattice"]["spacing"] = [dx, dx, 1]
    spec["numerics"]["flow"]["resolveInterval"] = round(0.05 / dt)
    model = ms.Model.from_definition(document, ms.cpu(experimental_eps=True))
    assert cast(dict[str, Any], model.run_definition["spec"])["seed"] == str(seed)
    model.run(steps=round(0.25 / dt), dt=dt)
    (layer,) = json.loads(ms.dumps_scene(model))["frame"]["matrix"]
    free = [p for p in layer["fragments"] if not p["wall_links"]]
    attached = [p for p in layer["fragments"] if p["wall_links"]]
    pools = [
        sum(c["amount"] for c in layer["coatings"]),
        layer["mobile_amount"],
        sum(face["amount"] for face in layer["film"]),
        sum(p["amount"] for p in free),
        sum(p["amount"] for p in attached),
    ]
    total = model.matrix_state(ms.Signal("EPS"))["total_amount"]
    assert math.isclose(sum(pools), total, rel_tol=1e-12)
    area = dx**2 * sum(
        face["face"] % 6 == 4 and face["amount"] / dx**2 >= 1e-5 for face in layer["film"]
    )
    print(seed, dx, dt, *pools, total, len(free), len(attached), area, sep=",")


if __name__ == "__main__":
    print("seed,dx,dt,coat,liquid,film,free,attached,total,n_free,n_attached,floor_area")
    for spacing, step in [(1, 0.01), (1, 0.005), (0.5, 0.01)]:
        for run in range(5):
            snapshot(run, spacing, step)
