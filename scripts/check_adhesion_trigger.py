"""Exercise protein-driven cell adhesion alongside ordinary wall links.

A synthetic signal pulse drives an intracellular precursor and then a
displayed protein. All quantities are illustrative, in model units.
"""

import math
import tempfile
from pathlib import Path
from typing import NamedTuple

import microsimulator as ms

CUE = ms.Signal("cue")
INSIDE = ms.Species("A")
DISPLAY = ms.Species("B").with_cell_adhesion(
    half_density=0.05,
    binding_rate=3,
    unbinding_rate=1,
    strength=0.4,
    stiffness=8,
    sites=64,
)
WALL_BASE = 0.1


class Sample(NamedTuple):
    time: float
    cue: float
    inside: float
    display: float
    density: float
    links: int
    wall_links: int


def model_for(*, cue: float = 1, transfer: float = 1, partner: float = 1) -> ms.Model:
    # A sealed voxel of volume 64. The producer alone removes signal at a rate of 64 * cue.
    floor = ms.PlaneConstraintInit()
    floor.point = ms.Vec3(0, 0, -0.5)
    floor.inward_normal = ms.Vec3(0, 0, 1)
    bath = (
        ms.Chamber(
            planes=[floor],
            lattice=ms.Lattice(origin=(-2, -2, -2), shape=(1, 1, 1), spacing=(4, 4, 4)),
        )
        .carrying(CUE, ms.Medium(diffusion=1.0, initial=cue))
        .with_surface(ms.Surface(adhesion=ms.Adhesion(strength=1, binding_rate=WALL_BASE)))
    )
    moved = transfer * INSIDE
    a = (
        ms.Strain("producer")
        .consumes(CUE, 64 * CUE)
        .expresses(INSIDE, CUE - moved)
        .expresses(DISPLAY, moved - DISPLAY)
    )
    b = ms.Strain("partner").expresses(DISPLAY, 0).starting_with(DISPLAY, partner)
    return (
        ms.Model.builder("adhesion-trigger")
        .on(ms.cpu(experimental_cell_adhesion=True))
        .seed(42)
        .inside(bath)
        .inoculate(a, [ms.Founder(position=(0, -0.5, 0), length=2)])
        .inoculate(b, [ms.Founder(position=(0, 0.5, 0), length=2)])
        .mechanics(ms.Mechanics())
        .build()
    )


def sample(model: ms.Model) -> Sample:
    # No lifecycle changes in this fixture. Producer and partner remain in slots 0 and 1.
    bonds = model.cell_bonds()
    display = float(model.levels(DISPLAY)[0])
    return Sample(
        model.time,
        float(model.field(CUE).item()),
        float(model.levels(INSIDE)[0]),
        display,
        display * 0.25,  # B/S for the uncompressed rods, r=0.5
        bonds[0].count if bonds else 0,
        sum(group.count for group in model.links()),
    )


def trace(dt: float, *, resume: bool = False, **options: float) -> list[Sample]:
    model = model_for(**options)
    assert len(model.find_cell_contacts().contacts) == 2
    rows = [sample(model)]
    for step in range(1, round(6 / dt) + 1):
        model.step(dt)
        if resume and step == round(2 / dt):
            with tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "active.json"
                model.save(path)
                model = ms.Model.load(path, ms.cpu(experimental_cell_adhesion=True))
        rows.append(sample(model))
    return rows


def display_error(rows: list[Sample]) -> float:
    # Unit-rate cascade, initially (cue, inside, display) = (1, 0, 0).
    return max(abs(r.display - 0.5 * r.time**2 * math.exp(-r.time)) for r in rows)


def main() -> None:
    dt = 1 / 32
    rows = trace(dt)
    assert rows == trace(dt, resume=True)
    assert rows[1].inside > 0 and rows[1].display == 0
    assert rows[2].display > 0 and rows[2].links == 0
    assert max(r.links for r in rows) > 0
    for control in (trace(dt, cue=0), trace(dt, transfer=0), trace(dt, partner=0)):
        assert all(r.links == 0 for r in control)
        assert [r.wall_links for r in control] == [r.wall_links for r in rows]
    coarse, fine = display_error(rows), display_error(trace(dt / 2))
    assert fine < 0.55 * coarse
    print("Time    Cue   A       B        Density    Pair links   Wall links")
    for row in rows[:: round(0.5 / dt)]:
        print("{:4.1f}  {:.3f}  {:.3f}    {:.3f}    {:.4f}      {:3d}         {:3d}".format(*row))
    print(f"Peak occupancy {max(r.links for r in rows)}/64. Controls and exact restart passed.")


if __name__ == "__main__":
    main()
