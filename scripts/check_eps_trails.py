"""Run the CPU EPS trail controls and closed-chamber conservation check.

Run from the repository root with python scripts/check_eps_trails.py.
The contact-only speed sweep uses a short production pulse over the first
2 µm of travel so each cell starts the measurement with the same dose.
"""

from pathlib import Path
from typing import Any, NamedTuple, cast

import microsimulator as ms
import numpy as np

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
CONTEXT = ms.ModelContext(ms.BackendKind.CPU, 0, 42, experimental_eps=True)
CPU = ms.cpu(experimental_eps=True)
EPS = ms.Signal("EPS")


def balance(mode: str) -> None:
    model = ms.build_model(EXAMPLES / "eps_material_balance.py", CONTEXT)[0]
    document = model.run_definition
    run = cast(dict[str, Any], document["spec"])
    spec = run["model"]["spec"]
    if mode == "tight":
        spec["numerics"]["signals"]["solver"].update(
            absoluteTolerance=1e-10, relativeTolerance=5e-7
        )
    if mode == "no_release":
        coating = spec["environment"]["media"][0]["coating"]
        for rule in ("adsorption", "wallAdsorption"):
            coating[rule]["releaseRate"] = 0
    model = ms.Model.from_definition(document, CPU)
    for tick in range(1, 11):
        model.run(steps=10, dt=0.01)
        state = model.matrix_state(EPS)
        amounts = [
            sum(state["bound_amount"]),
            state["mobile_amount"],
            sum(state["wall_amount"]),
            sum(p["amount"] for p in state["aggregates"]),
        ]
        total = sum(amounts)
        expected = tick / 10
        print(
            f"{mode},{expected:.1f},"
            + ",".join(f"{n:.8g}" for n in amounts)
            + f",{len(state['aggregates'])},{total:.9g},{total - expected:.3g}"
        )
        assert abs(total - expected) < (2e-5 if mode == "default" else 1e-6)
        if mode == "no_release":
            assert state["mobile_amount"] == 0
            assert abs(total - tick * 10 * float(np.float32(0.01))) < 1e-12


class Trail(NamedTuple):
    floor: float
    ceiling: float
    peak: float
    width: float
    total: float


def trail(mode: str, speed: float, z: float, dy: float, dt: float) -> Trail:
    document = ms.build_model(EXAMPLES / "eps_trail.py", CONTEXT)[0].run_definition
    run = cast(dict[str, Any], document["spec"])
    spec = run["model"]["spec"]
    spec["numerics"]["lattice"]["spacing"] = [0.25, dy, 0.5]
    source = spec["strains"][0]
    source["founders"][0]["position"][2] = z
    source["swimming"] = speed
    # The engine evaluates production at the end of the step. Shift the
    # pulse by half a step to integrate it at the midpoint.
    dose = (speed / 2 * ms.max(0, 5 + speed * dt / 2 - ms.cell.x)).to_json() if speed else 1
    source["exchange"][0]["value"] = dose
    coating = spec["environment"]["media"][0]["coating"]
    coating["decayRate"] = 0
    coating["adsorption"]["releaseRate"] = 0 if mode == "contact" else 0.1
    coating["wallAdsorption"]["releaseRate"] = 0
    if mode != "liquid":
        coating["depositionRate"] = 0.01
    model = ms.Model.from_definition(document, CPU)
    model.run(steps=round((10 / speed if speed else 1) / dt), dt=dt)
    state = model.matrix_state(EPS)
    shape = model.field(EPS).shape
    faces = np.asarray(state["wall_faces"])
    amount = np.asarray(state["wall_amount"])
    floor = faces % 6 == 4
    x, y, _ = np.unravel_index(faces[floor] // 6, shape)
    # Layout adds a one-site solid halo on either side. Use face centres
    # in physical coordinates to average a single pass between x=7 and 11.
    x_um = (x - 0.5) * 0.25
    band = (x_um >= 7) & (x_um < 11) if speed else (x_um >= 2.5) & (x_um < 3.5)
    profile = np.bincount(
        y[band], weights=np.asarray(state["wall_density"])[floor][band], minlength=shape[1]
    ) / (16 if speed else 4)
    # Width of a uniform strip with the same second moment about the path.
    y_axis = (np.arange(shape[1], dtype=np.float64) - 0.5) * dy - 4
    width = np.sqrt(12 * np.average(y_axis**2, weights=profile)) if profile.sum() else 0
    return Trail(
        amount[floor].sum(),
        amount[faces % 6 == 5].sum(),
        profile.max() / coating["density"],
        width,
        state["total_amount"],
    )


if __name__ == "__main__":
    print("mode,time,coating,liquid,film,fragments,count,total,error")
    for mode in ("default", "tight", "no_release"):
        balance(mode)
    print("mode,speed,z,dy,dt,floor,ceiling,peak_thickness_um,equivalent_width_um,total")
    cases = [
        (mode, 2, z, 0.125, 0.025) for mode in ("contact", "liquid", "combined") for z in (0.5, 1)
    ]
    cases += [("contact", speed, 0.5, 0.125, 0.025) for speed in (0, 1, 4)]
    cases += [("contact", 2, 0.5, dy, 0.025) for dy in (0.5, 0.25, 0.0625)]
    cases += [("contact", 2, 0.5, 0.125, dt) for dt in (0.05, 0.0125)]
    results = {case: trail(*case) for case in cases}
    for case, values in results.items():
        print(*case, *(f"{v:.7g}" for v in values), sep=",")
        assert abs(values.total - 1) < 5e-5
    contact, clear, liquid, middle, combined, outside, stationary, slow, fast = (
        results[c] for c in cases[:9]
    )
    assert contact.floor > 0 and contact.ceiling == 0 and clear.floor == clear.ceiling == 0
    assert stationary.floor > 0 and slow.peak > contact.peak > fast.peak > 0
    assert liquid.width > contact.width and combined.floor > liquid.floor
    assert middle.floor > 0 and np.isclose(middle.floor, middle.ceiling)
    np.testing.assert_allclose(outside, middle)
    fine_grid = results["contact", 2, 0.5, 0.0625, 0.025]
    fine_time = results["contact", 2, 0.5, 0.125, 0.0125]
    assert np.isclose(contact.floor, fine_grid.floor, rtol=0.01)
    assert np.isclose(contact.width, fine_grid.width, rtol=0.05)
    assert np.isclose(contact.peak, fine_grid.peak, rtol=0.01)
    np.testing.assert_allclose(contact, fine_time, rtol=0.01)
