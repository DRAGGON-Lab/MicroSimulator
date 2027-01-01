"""Check the five EPS states during a pulse and a closed redistribution period.

Run with python scripts/check_eps_fragments.py from the repository root.
Each CSV row is one observation. Errors after the pulse are relative to
the measured amount at time one, allowing for optional first-order decay.
"""

import math
from pathlib import Path
from typing import Any, cast

import microsimulator as ms
import numpy as np


def check(dt: float, decay: float) -> None:
    context = ms.ModelContext(ms.BackendKind.CPU, 0, 42, experimental_eps=True)
    example = Path(__file__).resolve().parents[1] / "examples" / "eps_material_balance.py"
    document = ms.build_model(example, context)[0].run_definition
    run = cast(dict[str, Any], document["spec"])
    spec = run["model"]["spec"]
    spec["numerics"]["signals"]["solver"].update(absoluteTolerance=1e-10, relativeTolerance=5e-7)
    coating = spec["environment"]["media"][0]["coating"]
    coating["decayRate"] = decay
    coating["aggregateAdsorption"] = dict(bindingRate=0.2, releaseRate=0.8, saturationDensity=0.5)
    coating["wallAdhesion"].update(bindingRate=300, reach=0.35, stiffness=1, sites=4)
    # Wall capture changes the producer's speed. A timer keeps production
    # independent of its trajectory. Integrate 2(1-t) at each step midpoint.
    producer = spec["strains"][0]
    producer["expression"] = [{"name": "timer", "value": 1.0}]
    producer["exchange"][0]["value"] = ms.max(0, 2 - dt - 2 * ms.Species("timer")).to_json()
    model = ms.Model.from_definition(document, ms.cpu(experimental_eps=True))
    eps = ms.Signal("EPS")
    volume = math.prod(spec["numerics"]["lattice"]["spacing"])
    end = round(1 / dt)
    baseline = 0.0
    for step in range(1, 4 * end + 1):
        model.step(dt)
        state = model.matrix_state(eps)
        time = step * dt
        particles = state["aggregates"]
        amounts = [
            sum(state["bound_amount"]),
            float(np.sum(model.field(eps), dtype=np.float64)) * volume,
            sum(state["wall_amount"]),
            sum(p["amount"] for p in particles if not p["wall_links"]),
            sum(p["amount"] for p in particles if p["wall_links"]),
        ]
        total = sum(amounts)
        assert min(amounts) >= 0
        assert math.isclose(total, state["total_amount"], abs_tol=1e-12)
        if step == end:
            baseline = total
            if decay == 0:
                assert abs(total - 1) < 1e-5
        if step >= end:
            expected = baseline * math.exp(-decay * (time - 1))
            assert abs(total - expected) < 2e-5
        print(dt, decay, round(time, 6), *amounts, total, sep=",")


if __name__ == "__main__":
    print("dt,decay,time,coating,liquid,film,free,attached,total")
    for step_size in (0.02, 0.01, 0.005):
        check(step_size, 0)
    check(0.01, 0.2)
