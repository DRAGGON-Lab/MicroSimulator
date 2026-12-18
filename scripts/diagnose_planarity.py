"""Record stage-local Z motion without changing the 3D solver or its random stream.

The fixtures drive the engine one call at a time, so each of their stages is one
engine call. A model steps natively, so each of its steps is one stage, recorded
with the divisions, removals and strain transitions the step performed, and a
daughter's change over the step is measured from its parent. Observing a stage
only reads cell geometry and lineage before and after it.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

from microsimulator import (
    MODEL_CONTROLLER_KIND,
    Backend,
    BackendKind,
    CellInit,
    Chamber,
    ContactDynamicsParameters,
    Founder,
    GridBoundary,
    GridBoundaryKind,
    GridShape,
    Jitter,
    Model,
    ModelContext,
    PlaneConstraintInit,
    SignalGridSpec,
    SignalGridVelocityField,
    Strain,
    Vec3,
    backend_available,
    build_model,
    cell,
)
from microsimulator._core import (  # pyright: ignore[reportMissingModuleSource]
    Simulation,
    capture_simulation_scene,
    simulation_of,
)
from microsimulator.scene import dumps_scene


def cells(simulation):
    return [
        dict(
            id=c.id,
            center=[c.position.x, c.position.y, c.position.z],
            direction=[c.direction.x, c.direction.y, c.direction.z],
            length=c.length,
            radius=c.radius,
        )
        for c in simulation.cells()
    ]


class Trace:
    def __init__(self, simulation, plane_z=0.0, tolerance=1e-6):
        self.simulation = simulation
        self.plane_z = plane_z
        self.tolerance = tolerance
        self.events = []
        self.first_event = None
        self.initial = json.loads(dumps_scene(capture_simulation_scene(simulation)))["frame"]
        self.record("initialization", [], cells(simulation))

    def record(self, stage, before, after, **details):
        entry = dict(
            stage=stage,
            time=self.simulation.time,
            cells=len(after),
            max_center_z=max((abs(c["center"][2]) for c in after), default=0.0),
            max_center_displacement_from_plane=max(
                (abs(c["center"][2] - self.plane_z) for c in after), default=0.0
            ),
            max_direction_z=max((abs(c["direction"][2]) for c in after), default=0.0),
        )
        previous = {c["id"]: c for c in before}
        entry["max_stage_center_change_z"] = max(
            (
                abs(c["center"][2] - previous[c["id"]]["center"][2])
                for c in after
                if c["id"] in previous
            ),
            default=0.0,
        )
        entry["max_stage_direction_change_z"] = max(
            (
                abs(c["direction"][2] - previous[c["id"]]["direction"][2])
                for c in after
                if c["id"] in previous
            ),
            default=0.0,
        )
        entry.update(details)
        self.events.append(entry)
        if (
            self.first_event is None
            and max(entry["max_center_displacement_from_plane"], entry["max_direction_z"])
            > self.tolerance
        ):
            self.first_event = dict(**entry, before=before, after=after)

    def observe(self, stage, action):
        """Run one engine call on the traced simulation and record it as a stage."""

        before = cells(self.simulation)
        result = action()
        self.record(stage, before, cells(self.simulation))
        return result

    def step_model(self, model, dt):
        """Step the model whose simulation is traced and record the step as a stage."""

        before = cells(self.simulation)
        model.step(dt)
        step = model.last_step
        after = cells(self.simulation)
        # A cell born in the step is compared with the parent it came from.
        known = {c["id"]: c for c in before}
        for c in after:
            parent = self.simulation.lineage_parent(c["id"])
            if c["id"] not in known and parent in known:
                before.append(dict(known[parent], id=c["id"]))
        self.record(
            "model_step",
            before,
            after,
            divisions=step.divisions,
            removals=step.removals,
            transitions=step.transitions,
            flow_resolved=step.flow_resolved,
        )

    def report(self):
        return dict(
            plane_z=self.plane_z,
            tolerance=self.tolerance,
            initial_geometry=self.initial["cells"],
            constraints=self.initial["constraints"],
            backend=self.initial["backend"],
            first_out_of_plane=self.first_event,
            final_geometry=cells(self.simulation),
            stages=self.events,
        )


def add(simulation, position=(0, 0, 0), direction=(1, 0, 0), length=4.0, radius=0.5):
    rod = CellInit()
    rod.position, rod.direction = Vec3(*position), Vec3(*direction)
    rod.length, rod.radius, rod.growth_rate = length, radius, 0.0
    return simulation.add_cell(rod)


def engine_mechanics():
    """The engine's default contact dynamics, as the fixtures step with them."""

    parameters = ContactDynamicsParameters()
    growth = parameters.growth
    return dict(
        contact_stiffness=parameters.contact_stiffness,
        wall_stiffness=parameters.wall_stiffness,
        overlap_tolerance=parameters.overlap_tolerance,
        candidate_margin=parameters.candidate_margin,
        max_overlap_recovery=parameters.max_overlap_recovery,
        max_growth_fraction=parameters.max_growth_fraction,
        max_iterations=parameters.max_iterations,
        max_refinements=parameters.max_refinements,
        max_step_halvings=parameters.max_step_halvings,
        load=dict(
            law=growth.law.name.lower(),
            sensitivity=growth.sensitivity,
            free_load=growth.free_load,
            stall_load=growth.stall_load,
        ),
    )


def deepest_overlap(simulation):
    contacts = simulation.find_cell_contacts().contacts
    walls = simulation.find_external_contacts().contacts
    return max([0.0, *(-contact.signed_separation for contact in (*contacts, *walls))])


def resolve(trace, dt, tolerance=2e-3, max_steps=60):
    """Step the contact solve until no overlap deeper than the tolerance remains.

    Returns the deepest overlap before each step and after the last. The cells
    of these fixtures do not grow, so each step only moves them apart, by at
    most the recovery limit.
    """

    simulation = trace.simulation
    parameters = ContactDynamicsParameters()
    overlaps = [deepest_overlap(simulation)]
    while overlaps[-1] > tolerance and len(overlaps) <= max_steps:
        trace.observe(
            "growth_contact_and_chemistry",
            lambda: simulation.step(dt, parameters),
        )
        overlaps.append(deepest_overlap(simulation))
    return overlaps


def division_model(backend, seed, direction) -> Model:
    """One oversized founder that divides on the model's first step, with XY jitter."""

    rod = Strain("rod").with_radius(0.5).divides_when(cell.length >= 3.0, Jitter.XY)
    return (
        Model.builder("planarity-diagnostic")
        .on(Backend(backend, 0))
        .seed(seed)
        .inside(Chamber())
        .inoculate(rod, [Founder(direction=direction, length=4.0)])
        .build()
    )


def fixtures(backend, seed, dt):
    results = {}
    for name in ("separated_planar", "crossing", "coincident_parallel"):
        simulation = Simulation(backend)
        add(simulation)
        add(
            simulation,
            position=(0, 3, 0) if name == "separated_planar" else (0, 0, 0),
            direction=(0, 1, 0) if name == "crossing" else (1, 0, 0),
        )
        normals = [
            [c.normal.x, c.normal.y, c.normal.z] for c in simulation.find_cell_contacts().contacts
        ]
        trace = Trace(simulation)
        overlaps = resolve(trace, dt)
        results[name] = dict(
            classification="expected 3D contact behavior",
            mechanics=engine_mechanics(),
            contact_normals=normals,
            overlap_by_step=overlaps,
            **trace.report(),
        )
    for name, direction in (("planar_division", (1, 0, 0)), ("inherited_tilt", (1, 0, 0.2))):
        model = division_model(backend, seed, direction)
        trace = Trace(simulation_of(model))
        trace.step_model(model, 0.0)
        results[name] = dict(
            classification="expected inherited geometry and normalized XY jitter",
            model_step_dt=0.0,
            division_target=3.0,
            jitter_z=False,
            mechanics=model.definition["spec"]["mechanics"],
            **trace.report(),
        )
    simulation = Simulation(backend)
    add(simulation, position=(0, 0, 0.8))
    for height, normal in ((-1.0, 1.0), (1.0, -1.0)):
        plane = PlaneConstraintInit()
        plane.point, plane.inward_normal = Vec3(0, 0, height), Vec3(0, 0, normal)
        simulation.add_plane_constraint(plane)
    trace = Trace(simulation, plane_z=0.8)
    penetrations = resolve(trace, dt)
    results["finite_height_constraints"] = dict(
        classification="expected 3D wall contact; finite height is not strict 2D",
        mechanics=engine_mechanics(),
        wall_penetration_by_step=penetrations,
        **trace.report(),
    )
    simulation = Simulation(backend)
    shape = GridShape()
    shape.x, shape.y, shape.z = 1, 1, 3
    spec = SignalGridSpec()
    spec.shape, spec.signal_count, spec.diffusion, spec.advection = shape, 1, [0.0], [Vec3()]
    boundary = GridBoundary()
    boundary.kind, boundary.values = GridBoundaryKind.FIXED, [0.0]
    spec.z_lower, spec.z_upper = boundary, boundary
    field = SignalGridVelocityField()
    field.x_faces, field.y_faces, field.z_faces = [0.0] * 6, [0.0] * 6, [0.2] * 4
    spec.velocity_field = field
    simulation.configure_signal_grid(spec)
    add(simulation, position=(0, 0, 1), length=1.0)
    trace = Trace(simulation, plane_z=1.0)
    trace.observe("flow_drift", lambda: simulation.step(dt, ContactDynamicsParameters()))
    results["vertical_flow"] = dict(
        classification="expected prescribed 3D advection",
        prescribed_velocity=[0.0, 0.0, 0.2],
        drift_dt=dt,
        **trace.report(),
    )
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("cpu", "metal", "cuda"), default="cpu")
    parser.add_argument("--seed", type=int, default=17)
    parser.add_argument("--dt", type=float, default=0.02)
    parser.add_argument("--model", type=Path)
    parser.add_argument("--scenario", help="Convenience alias for a JSON string scenario parameter")
    parser.add_argument("--parameter", action="append", default=[], metavar="NAME=JSON")
    parser.add_argument("--steps", type=int, default=1000)
    parser.add_argument("--max-cells", type=int, default=128)
    parser.add_argument("--plane-z", type=float, default=0.0)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not math.isfinite(args.dt) or args.dt <= 0 or args.steps < 1 or args.max_cells < 1:
        parser.error("dt, steps and max-cells must be positive and finite")
    if not math.isfinite(args.plane_z):
        parser.error("plane-z must be finite")
    if not args.model and (args.scenario is not None or args.parameter):
        parser.error("scenario and parameters require a model")
    backend = getattr(BackendKind, args.backend.upper())
    if not backend_available(backend):
        parser.error(f"{args.backend} backend unavailable; no fallback performed")
    result = dict(
        diagnostic_version=2,
        seed=args.seed,
        dt=args.dt,
        backend=args.backend,
        fixtures=fixtures(backend, args.seed, args.dt),
    )
    if args.model:
        parameters = {}
        for parameter in args.parameter:
            try:
                key, value = parameter.split("=", 1)
                if not key or key in parameters:
                    raise ValueError("parameter names must be nonempty and unique")
                parameters[key] = json.loads(value)
            except (ValueError, json.JSONDecodeError) as error:
                parser.error(f"invalid parameter {parameter!r}: {error}")
        if args.scenario is not None:
            if "scenario" in parameters:
                parser.error("provide scenario once, using --scenario or --parameter")
            parameters["scenario"] = args.scenario
        model, provenance = build_model(
            args.model,
            ModelContext(backend, 0, seed=args.seed, parameters=parameters),
        )
        trace = Trace(simulation_of(model), args.plane_z)
        completed = 0
        for _ in range(args.steps):
            if model.cell_count >= args.max_cells:
                break
            trace.step_model(model, args.dt)
            completed += 1
        definition = model.definition
        result["tutorial"] = dict(
            model=str(args.model),
            parameters=parameters,
            model_definition=definition,
            controller_kind=MODEL_CONTROLLER_KIND,
            mechanics=definition["spec"]["mechanics"],
            completed_steps=completed,
            stop_reason="max_cells" if model.cell_count >= args.max_cells else "steps",
            provenance=provenance,
            requested_steps=args.steps,
            max_cells=args.max_cells,
            **trace.report(),
        )
    encoded = json.dumps(result, indent=2, allow_nan=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(encoded)
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
