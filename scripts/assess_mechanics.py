"""Measure mechanical responses against the limits in ADR 0040.

Run without arguments to exercise every available device kind. Requesting a
specific unavailable backend is an error. The differences measure model changes
required by the ADR, not tolerances that current kernels are expected to pass.
"""

from __future__ import annotations

import argparse
import csv
import math
from pathlib import Path

import microsimulator as ms


def rod():
    cell = ms.CellInit()
    cell.direction = ms.Vec3(1, 0, 0)
    cell.length, cell.radius, cell.growth_rate = 2, 0.5, 0
    return cell


def tether(cell, pole, x, y=0):
    link = ms.Link()
    link.cell, link.pole, link.point, link.count = cell, pole, ms.Vec3(x, y, 0), 1
    return link


def rupture(backend, degrees):
    # Rotate rod and anchor together. The unsaturated pull is always 2 pN.
    angle = math.radians(degrees)
    x, y = math.cos(angle), math.sin(angle)
    sim = ms.Simulation(backend)
    cell = rod()
    cell.direction, cell.fixed = ms.Vec3(x, y, 0), True
    cid = sim.add_cell(cell)
    sim.set_links([tether(cid, 1, 2 * x, 2 * y)])
    p = ms.ContactDynamicsParameters()
    p.mechanics_version = 2
    p.adhesion = ms.Adhesion(stiffness=2, strength=1)
    return sim.step(0.1, p).link_tensions[0]


def recruitment(backend):
    # One stretched link and three empty sites at the positive pole.
    sim = ms.Simulation(backend)
    floor = sim.add_plane_constraint(
        ms.PlaneConstraintInit(inward_normal=(0, 0, 1), point=(0, 0, -0.5))
    )
    cell = rod()
    cell.fixed = True
    cid = sim.add_cell(cell)
    link = tether(cid, 1, 1.25)
    link.surface = floor
    sim.set_links([link])
    p = ms.ContactDynamicsParameters()
    p.mechanics_version = 2
    p.adhesion = ms.Adhesion(sites=4, strength=10, stiffness=2, binding_rate=1000)
    before = sim.step(0.1, p).link_tensions[0]
    links = sim.links()
    index = next(i for i, link in enumerate(links) if link.pole == 1)
    if links[index].count != 4:
        raise RuntimeError("expected saturation after the recruitment step")
    after = sim.step(0.1, p).link_tensions[index]
    return after - before


def restrained_growth(backend, dt):
    sim = ms.Simulation(backend)
    cell = rod()
    cell.growth_rate = 0.1
    cid = sim.add_cell(cell)
    sim.set_links([tether(cid, 1, 1), tether(cid, -1, -1)])
    p = ms.ContactDynamicsParameters()
    p.mechanics_version = 2
    p.axial_stiffness = 100
    p.adhesion = ms.Adhesion(stiffness=100, strength=1000)
    growth = p.growth
    growth.law, growth.stall_load = ms.GrowthLoadLaw.LINEAR, 5
    p.growth = growth
    moving = sim.step(dt, p)
    if moving.report.substeps != 1:
        raise RuntimeError("the analytical reference is for a single substep")
    # Symmetry gives 2F/k = dt*g*R*(1 - F/stall) - R*F/K.
    load = 0.2 * dt / (2 / 100 + 0.2 * dt / 5 + 2 / 100)
    sim.set_cell_attributes(cid, 0, 0)
    stopped = sim.step(dt, p)
    # For equal and opposing pulls the conjugate axial load is the force at one end.
    residual = sum(stopped.link_tensions) / 2 - stopped.axial_loads[0]
    return moving.axial_loads[0], load, residual


def wall_recovery(backend, friction):
    sim = ms.Simulation(backend)
    sim.add_plane_constraint(ms.PlaneConstraintInit(inward_normal=(0, 0, 1), point=(0, 0, -0.495)))
    cid = sim.add_cell(rod())
    p = ms.ContactDynamicsParameters()
    p.mechanics_version = 2
    p.surface_friction = friction
    sim.step(0.01, p)
    return sim.cell(cid).position.z


def instruction(op, first=0, second=0, value=0):
    result = ms.RateInstruction()
    result.operation, result.first, result.second, result.value = op, first, second, value
    return result


def elastic_exchange(backend, release):
    # One closed voxel. Unit yield, no synthesis, no diffusion or external flux.
    sim = ms.Simulation(backend, species_count=1)
    grid = ms.SignalGridSpec()
    shape = ms.GridShape()
    shape.x = shape.y = shape.z = 1
    grid.shape = shape
    grid.origin, grid.spacing = ms.Vec3(-2, -2, -2), ms.Vec3(4, 4, 4)
    grid.signal_count, grid.diffusion, grid.advection = 1, [0], [ms.Vec3()]
    sim.configure_signal_grid(grid, [10])
    if not release:
        for sign in (-1, 1):
            sim.add_plane_constraint(
                ms.PlaneConstraintInit(inward_normal=(-sign, 0, 0), point=(1.4 * sign, 0, 0))
            )
    cell = rod()
    cell.species, cell.compression = [1], 0.2 if release else 0
    cid = sim.add_cell(cell)
    terms = [
        instruction(ms.RateOp.CONSTANT),
        instruction(ms.RateOp.CELL_VOLUME_CHANGE_RATE),
        instruction(ms.RateOp.CONSTANT, value=-1),
        instruction(ms.RateOp.DIVIDE, 1, 2),
    ]
    sim.set_coupled_rate_plan(ms.CoupledRatePlan(1, 1, terms, [0], [3]))
    p = ms.ContactDynamicsParameters()
    p.mechanics_version = 2
    p.axial_stiffness = 100
    sim.step(0.1, p)
    end = sim.cell(cid)
    if not math.isclose(end.length + end.compression, cell.length + cell.compression, abs_tol=1e-6):
        raise RuntimeError("rest length changed during pure elastic deformation")
    return (10 - sim.signal_levels[0]) * grid.voxel_volume


def measurements(backend):
    for angle in (0, 30, 45, 90):
        yield f"tension_{angle}deg", "pN", rupture(backend, angle), 1
    yield "recruitment_jump", "pN", recruitment(backend), 0
    for dt in (0.1, 0.05, 0.025):
        load, reference, residual = restrained_growth(backend, dt)
        yield f"growth_load_{dt:g}", "pN", load, reference
        yield f"unbalanced_load_{dt:g}", "pN", residual, 0
    free = wall_recovery(backend, 0)
    yield "normal_recovery", "um", wall_recovery(backend, 1), free
    for release in (True, False):
        name = "release" if release else "compression"
        yield f"uptake_{name}", "amount", elastic_exchange(backend, release), 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choices = {b.name.lower(): b for b in ms.BackendKind}
    parser.add_argument("--backend", choices=choices, action="append")
    parser.add_argument("--output", type=Path, default=Path("build/mechanics/response.csv"))
    args = parser.parse_args()
    rows = []
    for name in args.backend or choices:
        backend = choices[name]
        if not ms.backend_available(backend):
            if args.backend:
                parser.error(f"{name} unavailable")
            print(f"{name} unavailable, skipped")
            continue
        rows.extend((name, *row) for row in measurements(backend))
    if not rows:
        parser.error("no backend available")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["backend", "quantity", "unit", "measured", "adr_0040_reference"])
        writer.writerows(rows)
    print(args.output)


if __name__ == "__main__":
    main()
