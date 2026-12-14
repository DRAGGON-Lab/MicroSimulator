"""Device models as Python builds them: the example chips and the design tool's windows."""

from __future__ import annotations

import json
import math
from collections.abc import Callable
from pathlib import Path

import microsimulator as ms
import numpy as np
import pytest
from microsimulator.design import DesignWindow, load_design_scene
from numpy.typing import NDArray

_EXAMPLES = Path(__file__).resolve().parents[2] / "examples"
_TRAP_CHAMBER = Path(__file__).resolve().parent / "fixtures" / "design" / "trap_chamber.scene.json"
_MIXER = Path(__file__).resolve().parent / "fixtures" / "design" / "mixer.scene.json"

# The trap example's device: a trap 40 deep from its mouth at x = 0, beside a
# channel 20 wide and 120 long, all 1.5 high.
_TRAP_BACK_X = 40.0
_TRAP_HALF_Y = 10.0
_TRAP_HALF_Z = 0.75
_CHANNEL_WIDTH = 20.0
_CHANNEL_HALF_LENGTH = 60.0


def _example(filename: str, seed: int, backend: ms.BackendKind = ms.BackendKind.CPU) -> ms.Model:
    return ms.build_model(_EXAMPLES / filename, ms.ModelContext(backend, 0, seed=seed))[0]


def _grid(model: ms.Model) -> ms.SignalGridSpec:
    grid = model.simulation._checkpoint().signal_grid  # pyright: ignore[reportPrivateUsage]
    assert grid is not None
    return grid.spec


def _fluid(spec: ms.SignalGridSpec) -> NDArray[np.bool_]:
    shape = (spec.shape.x, spec.shape.y, spec.shape.z)
    return np.asarray(spec.obstacles, dtype=np.uint8).reshape(shape) == 0


def _velocity(model: ms.Model) -> list[float]:
    field = _grid(model).velocity_field
    assert field is not None
    return field.x_faces + field.y_faces + field.z_faces


def test_trap_example_builds_steps_and_transports_nutrient() -> None:
    model = _example("microfluidic_trap.py", 11)
    model.run(steps=20, dt=0.02)

    simulation = model.simulation
    upstream = simulation.sample_signals(
        ms.Vec3(-_CHANNEL_WIDTH * 0.5, -_CHANNEL_HALF_LENGTH + 10.0, 0.0)
    )[0]
    trap_interior = simulation.sample_signals(ms.Vec3(_TRAP_BACK_X * 0.5, 0.0, 0.0))[0]
    assert upstream > 5.0
    assert trap_interior > 5.0
    assert upstream >= trap_interior - 1.0e-3
    with pytest.raises(ValueError, match="inside a grid obstacle"):
        simulation.sample_signals(ms.Vec3(_TRAP_BACK_X * 0.5, _TRAP_HALF_Y + 20.0, 0.0))
    assert model.cell_count >= 1


def test_trap_flow_changes_with_free_cells_and_resumes_at_refresh(tmp_path: Path) -> None:
    model = _example("microfluidic_trap.py", 42)
    initial = _velocity(model)
    model.run(steps=200, dt=0.02)
    cells = model.simulation.cells()
    assert len(cells) > 1 and all(not cell.fixed for cell in cells)
    assert np.max(np.abs(np.subtract(_velocity(model), initial))) > 0.01

    archive = tmp_path / "trap.json"
    model.save(archive)
    resumed = ms.Model.load(archive)
    # Six steps cross a flow solve, which happens every fifth step.
    resolved = 0
    for _ in range(6):
        model.step(0.02)
        resumed.step(0.02)
        resolved += resumed.last_step.flow_resolved
    assert resolved >= 1
    assert _velocity(resumed) == _velocity(model)
    assert resumed.simulation.signal_levels == model.simulation.signal_levels
    assert np.array_equal(resumed.positions(), model.positions())


def test_trap_example_fills_its_trap_within_the_walls() -> None:
    model = _example("microfluidic_trap.py", 42)
    simulation = model.simulation
    worst_overlap = 0.0
    # Long enough for the colony to reach the trap's mouth and press on all
    # three of its walls.
    for step in range(600):
        model.step(0.02)
        if step % 20 == 0:
            report = model.last_step.contacts
            assert report is not None
            worst_overlap = max(worst_overlap, report.max_overlap)

    cells = simulation.cells()
    assert 150 <= len(cells) <= 450
    assert worst_overlap < 0.1
    walls = simulation.find_external_contacts().contacts
    assert walls
    # No cell overlaps a wall more deeply than the step reports, which bounds
    # every overlap it accepts.
    report = model.last_step.contacts
    assert report is not None
    slack = report.max_overlap + ms.ContactDynamicsParameters().overlap_tolerance
    assert min(contact.signed_separation for contact in walls) >= -slack
    for cell in cells:
        reach = abs(cell.direction.x) * cell.length * 0.5 + cell.radius
        assert cell.position.x + reach <= _TRAP_BACK_X + slack
        assert abs(cell.position.z) + cell.radius <= _TRAP_HALF_Z + slack
        # Every cell still has fluid to exchange nutrient with.
        assert simulation.sample_signals(cell.position)[0] >= 0.0
    # Growth is slower the deeper a cell sits behind the others.
    positions = model.positions()
    rates = model.growth_rates()
    deep = positions[:, 0] > 0.75 * _TRAP_BACK_X
    shallow = positions[:, 0] < 0.25 * _TRAP_BACK_X
    assert deep.any() and shallow.any()
    assert float(rates[deep].mean()) < float(rates[shallow].mean())


@pytest.mark.parametrize("backend", [ms.BackendKind.METAL, ms.BackendKind.CUDA])
def test_trap_example_builds_its_initial_flow_on_the_selected_backend(
    backend: ms.BackendKind,
) -> None:
    if not ms.backend_available(backend):
        pytest.skip(f"{backend.name} backend is unavailable")
    model = _example("microfluidic_trap.py", 13, backend)
    assert model.backend.kind == backend
    reference = _example("microfluidic_trap.py", 13)
    assert np.allclose(_velocity(model), _velocity(reference), rtol=1e-3, atol=1e-3)
    model.run(steps=10, dt=0.02)
    assert model.last_step.flow_resolved


@pytest.mark.parametrize("hindrance", [0.0, 10.0])
def test_cuda_contact_environment_tracks_replaced_flow(tmp_path: Path, hindrance: float) -> None:
    cuda = ms.BackendKind.CUDA
    if not ms.backend_available(cuda):
        pytest.skip("CUDA is unavailable")
    model = _example("microfluidic_trap.py", 42, cuda)
    definition = model.run_definition
    definition["spec"]["model"]["spec"]["flowFeedback"]["hindrance"] = hindrance
    backend = ms.Backend(cuda, 0)
    model = ms.Model.from_definition(definition, backend)
    # Refresh the flow, then let contact and transport consume the new field.
    for _ in range(5):
        model.step(0.01)
    assert model.last_step.flow_resolved
    model.step(0.01)

    # Replace a field at the same dimensions. A restored model sees the new
    # faces without any cached data from the preceding steps.
    field = _grid(model).velocity_field
    assert field is not None
    field.y_faces = [value * 0.5 for value in field.y_faces]
    model.simulation.set_velocity_field(field)
    archive = tmp_path / "replaced-flow.json"
    model.save(archive)
    fresh = ms.Model.load(archive, backend)
    for _ in range(6):
        model.step(0.01)
        fresh.step(0.01)
        a, b = model.last_step.fluid_force, fresh.last_step.fluid_force
        assert (a.x, a.y, a.z) == (b.x, b.y, b.z)
        assert np.array_equal(model.positions(), fresh.positions())
        assert model.simulation.signal_levels == fresh.simulation.signal_levels
    assert _velocity(model) == _velocity(fresh)


def test_cuda_flow_deposit_matches_host_assembly_and_survives_field_replacement(
    tmp_path: Path,
) -> None:
    cuda = ms.BackendKind.CUDA
    if not ms.backend_available(cuda):
        pytest.skip("CUDA is unavailable")
    definition = _example("microfluidic_trap.py", 42, cuda).run_definition
    spec = definition["spec"]["model"]["spec"]
    spec["numerics"]["flow"]["resolveInterval"] = 1
    backend = ms.Backend(cuda, 0)
    resident = ms.Model.from_definition(definition, backend)
    # With a solve due on every step, enabling the host deposit comparison
    # changes the implementation but never the refresh schedule.
    spec["flowFeedback"]["couplingTolerance"] = 1.0e-5
    reference = ms.Model.from_definition(definition, backend)
    for _ in range(6):
        resident.step(0.001)
        reference.step(0.001)
        assert resident.last_step.flow_resolved and reference.last_step.flow_resolved
        assert (
            resident.last_step.flow_coupling_residual == reference.last_step.flow_coupling_residual
        )
        assert resident.simulation.signal_levels == reference.simulation.signal_levels
        assert np.array_equal(resident.positions(), reference.positions())
    assert _velocity(resident) == _velocity(reference)

    # The saved deposit belongs to the last solve, independent of which
    # velocity field is currently installed.
    for model, name in ((resident, "device"), (reference, "host")):
        model.simulation.set_velocity_field(None)
        model.save(tmp_path / f"{name}.json")

    def exerted(name: str) -> list[float]:
        archive = json.loads((tmp_path / f"{name}.json").read_text())
        return archive["controller"]["flow"]["exerted"]

    assert any(exerted("host"))
    assert exerted("device") == exerted("host")


def test_cuda_deferred_flow_matches_host_field_across_refreshes(tmp_path: Path) -> None:
    cuda = ms.BackendKind.CUDA
    if not ms.backend_available(cuda):
        pytest.skip("CUDA is unavailable")
    lazy = _example("microfluidic_trap.py", 42, cuda)
    eager = ms.Model.from_definition(lazy.run_definition, ms.Backend(cuda, 0))
    for step in range(1, 17):
        lazy.step(0.001)
        eager.step(0.001)
        if eager.last_step.flow_resolved:
            # Force host transport setup on the reference model only.
            field = _grid(eager).velocity_field
            assert field is not None
            eager.simulation.set_velocity_field(field)
        assert lazy.last_step.flow_coupling_residual == eager.last_step.flow_coupling_residual
        a, b = lazy.last_step.signals, eager.last_step.signals
        assert a is not None and b is not None
        assert a.boundary_amounts == b.boundary_amounts
        assert a.iterations == b.iterations
        assert lazy.simulation.signal_levels == eager.simulation.signal_levels
        assert np.array_equal(lazy.positions(), eager.positions())
        if step == 10:
            # A refused replacement must leave the pending field usable.
            with pytest.raises(ValueError, match="every lattice face"):
                lazy.simulation.set_velocity_field(ms.SignalGridVelocityField())
        if step == 15:
            archive = tmp_path / "deferred-flow.json"
            lazy.save(archive)
            lazy = ms.Model.load(archive, ms.Backend(cuda, 0))
    assert _velocity(lazy) == _velocity(eager)


def test_cuda_contact_environment_error_rolls_back_and_allows_retry() -> None:
    cuda = ms.BackendKind.CUDA
    if not ms.backend_available(cuda):
        pytest.skip("CUDA is unavailable")
    definition = _example("microfluidic_trap.py", 42, cuda).run_definition
    feedback = definition["spec"]["model"]["spec"]["flowFeedback"]
    # A finite hindrance overflows only at sufficiently high local density.
    feedback["hindrance"] = 3.0e38
    feedback["averagingRadius"] = 0.5
    model = ms.Model.from_definition(definition, ms.Backend(cuda, 0))
    simulation = model.simulation
    cell = simulation.cells()[0]
    site = ms.Vec3(35.0, 1.0, 0.375)
    simulation.set_cell_geometry(cell.id, site, cell.direction, cell.length)
    positions = model.positions().copy()
    levels = simulation.signal_levels
    with pytest.raises(ValueError, match="crowding of a cell must be finite"):
        model.step(0.01)
    assert simulation.time == 0.0
    assert simulation.cells()[0].length == cell.length
    assert np.array_equal(model.positions(), positions)
    assert simulation.signal_levels == levels

    simulation.set_cell_geometry(cell.id, site, cell.direction, 0.5)
    model.step(0.01)
    assert simulation.time == pytest.approx(0.01)


def test_biopixel_example_confines_a_monolayer_under_flow() -> None:
    model = _example("tutorials/biopixel_trap.py", 5)
    # 110 steps crosses the model's flow re-solve cadence at step 100, so the
    # run exercises the colony-drag solve and the runtime field swap.
    resolved = 0
    for _ in range(110):
        model.step(0.02)
        resolved += model.last_step.flow_resolved
    assert resolved == 1

    cells = model.simulation.cells()
    assert len(cells) >= 2
    for cell in cells:
        assert 0.0 < cell.position.z < 1.65
        assert -50.0 < cell.position.y < 50.0
        assert cell.position.x < 95.0
    assert _grid(model).velocity_field is not None


def test_inlet_schedule_switches_ramps_and_pulses() -> None:
    switching = ms.InletSchedule(10.0, [5.0, 8.0], [2.0, 0.0])
    assert [switching.at(time) for time in (0.0, 4.999, 5.0, 7.0, 100.0)] == [
        10.0,
        10.0,
        2.0,
        2.0,
        0.0,
    ]

    ramp = ms.InletSchedule(1.0, [2.0, 4.0], [1.0, 5.0], ramp=True)
    assert [ramp.at(time) for time in (1.0, 3.0, 4.0, 9.0)] == [1.0, 3.0, 5.0, 5.0]

    pulse = ms.pulse(0.0, 3.0, 2.0, 6.0)
    assert [pulse.at(time) for time in (1.9, 2.0, 5.9, 6.0)] == [0.0, 3.0, 3.0, 0.0]
    assert ms.InletSchedule(7.0).at(123.0) == 7.0


@pytest.mark.parametrize(
    ("build", "message"),
    [
        (lambda: ms.InletSchedule(1.0, [1.0], []), "one concentration per time"),
        (lambda: ms.InletSchedule(1.0, [2.0, 2.0], [1.0, 1.0]), "strictly increasing"),
        (lambda: ms.InletSchedule(1.0, [math.inf], [1.0]), "strictly increasing"),
        (lambda: ms.InletSchedule(1.0, [1.0], [-1.0]), "finite and non-negative"),
        (lambda: ms.pulse(0.0, 1.0, 3.0, 2.0), "strictly increasing"),
    ],
)
def test_inlet_schedule_rejects_invalid_definitions(
    build: Callable[[], ms.InletSchedule], message: str
) -> None:
    with pytest.raises(ms.ModelError, match=message):
        build()


def test_a_scheduled_inlet_changes_the_media_entering_the_channel() -> None:
    def channel(inlet: ms.InletSchedule | float) -> tuple[ms.Model, ms.Signal]:
        dye = ms.Signal("dye")
        chip = (
            ms.TrapChannel()
            .flowing(20.0)
            .carrying(dye, ms.Medium(diffusion=40.0, inlet=inlet))
            .resolved_at((4.0, 4.0, 0.75))
        )
        return ms.Model.builder("inlet").inside(chip).build(), dye

    still, dye = channel(0.0)
    still.step(0.01)
    assert float(still.field(dye).max()) == 0.0

    pulsed, dye = channel(ms.pulse(0.0, 10.0, 0.0, 0.05))
    pulsed.run(steps=5, dt=0.01)
    spec = _grid(pulsed)
    assert spec.y_lower.values == [10.0]
    fluid = _fluid(spec)
    levels = pulsed.field(dye)
    inlet_row = levels[:, 0, :][fluid[:, 0, :]]
    assert inlet_row.size > 0 and float(inlet_row.min()) > 0.0
    # Solid voxels never store signal, whatever the inlet carries.
    assert 0 < int(fluid.sum()) < fluid.size
    assert np.all(levels[~fluid] == 0.0)

    # The pulse has ended, and the boundary holds the baseline again.
    pulsed.run(steps=2, dt=0.01)
    assert _grid(pulsed).y_lower.values == [0.0]


def _trap_chamber_window() -> DesignWindow:
    scene = load_design_scene(_TRAP_CHAMBER)
    trap = scene.instance("trap")
    assert trap.low is not None and trap.high is not None
    return scene.window(trap.low, trap.high)


def _trap_chamber_layout() -> ms.Layout:
    window = _trap_chamber_window()
    return ms.Layout(boxes=list(window.boxes), size=window.size)


def test_a_design_window_projects_as_the_device_stated_by_hand() -> None:
    # The design draws the biopixel cavity and channel that the hand-stated
    # device has: each must resolve the same walls, and the same walls the same
    # flow. The two lattices differ only in how far the channel runs past the
    # cavity before its inlet and outlet.
    nutrient = ms.Signal("nutrient")

    def projected(device: ms.BiopixelTrap | ms.Layout) -> ms.SignalGridSpec:
        chip = (
            device.flowing(20.0)
            .carrying(nutrient, ms.Medium(diffusion=40.0, inlet=10.0))
            .resolved_at((5.0, 5.0, 0.825))
        )
        return _grid(ms.Model.builder("projection").inside(chip).build())

    stated = projected(ms.BiopixelTrap())
    drawn = projected(_trap_chamber_layout())
    drawn.validate()

    assert (drawn.shape.x, drawn.shape.y, drawn.shape.z) == (39, 60, 14)
    assert (drawn.origin.x, drawn.origin.y) == (-2.5, 2.5)
    assert math.isclose(drawn.origin.z, -0.4125, abs_tol=1e-6)
    assert (drawn.y_lower.values, drawn.y_upper.values) == ([10.0], [0.0])
    assert (stated.y_lower.values, stated.y_upper.values) == ([10.0], [0.0])

    # Fluid sites in each row across the flow: the channel alone, or the
    # channel and the cavity beside it, over the same length of cavity.
    drawn_rows = _fluid(drawn).sum(axis=(0, 2))
    stated_rows = _fluid(stated).sum(axis=(0, 2))
    assert set(drawn_rows.tolist()) == set(stated_rows.tolist())
    assert len(set(drawn_rows.tolist())) == 2
    assert int((drawn_rows == drawn_rows.max()).sum()) == int(
        (stated_rows == stated_rows.max()).sum()
    )

    assert drawn.velocity_field is not None and stated.velocity_field is not None
    fastest = max(drawn.velocity_field.y_faces)
    assert fastest > 20.0
    assert math.isclose(fastest, max(stated.velocity_field.y_faces), rel_tol=1e-4)
    assert math.isclose(
        max(abs(speed) for speed in drawn.velocity_field.x_faces),
        max(abs(speed) for speed in stated.velocity_field.x_faces),
        rel_tol=1e-2,
    )


def _deepest_wall_contact(device: ms.Layout, position: tuple[float, float, float]) -> float:
    """How far a short cell stands clear of a device's walls; negative when inside one."""

    founder = ms.Founder(position=position, direction=(0.0, 1.0, 0.0), length=1.0, radius=0.5)
    model = ms.Model.builder("walls").inside(device).inoculate(ms.Strain("cell"), [founder]).build()
    contacts = model.simulation.find_external_contacts().contacts
    return min((contact.signed_separation for contact in contacts), default=math.inf)


def test_layout_device_walls_confine_cells_to_the_fluid() -> None:
    device = _trap_chamber_layout()

    # Clear in the channel and in the middle of the shallow cavity.
    assert _deepest_wall_contact(device, (50.0, 150.0, 5.0)) > 0.0
    assert _deepest_wall_contact(device, (140.0, 150.0, 0.825)) > 0.0
    # Above the cavity's roof, in the wall beside it, behind its back, and outside the channel.
    assert _deepest_wall_contact(device, (140.0, 150.0, 5.0)) < -1.0
    assert _deepest_wall_contact(device, (140.0, 50.0, 0.825)) < -1.0
    assert _deepest_wall_contact(device, (190.0, 150.0, 0.825)) < -1.0
    assert _deepest_wall_contact(device, (-3.0, 150.0, 5.0)) < -1.0
    # Pressed against the cavity's roof and the channel's floor by less than its radius.
    assert -0.5 < _deepest_wall_contact(device, (140.0, 150.0, 1.4)) < 0.0
    assert -0.5 < _deepest_wall_contact(device, (50.0, 150.0, 0.3)) < 0.0


def test_layout_device_walls_stand_between_the_trenches_of_a_comb() -> None:
    # A channel along y with three dead-end trenches off its right side, 2 wide at a pitch of 6.
    channel = ((0.0, 0.0, 0.0), (20.0, 40.0, 8.0))
    trenches = [((20.0, y, 0.0), (45.0, y + 2.0, 1.2)) for y in (10.0, 16.0, 22.0)]
    device = ms.Layout(boxes=[channel, *trenches], size=(45.0, 40.0), wall_thickness=4.0)

    for y in (11.0, 17.0, 23.0):
        assert _deepest_wall_contact(device, (30.0, y, 0.6)) > -0.5
    for y in (5.0, 14.0, 20.0, 30.0):
        assert _deepest_wall_contact(device, (30.0, y, 0.6)) < -0.5


def test_a_mixer_junction_delivers_the_shares_its_design_states() -> None:
    # The junction of the design tool's mixer, where three metered liquids
    # meet: the window on the design's ``meet`` region, with a port at each of
    # the four channels the window cuts. Each inlet carries the speed the
    # design's flow solution gives its feed channel, in micrometers per second,
    # and the outlet holds a pressure.
    scene = load_design_scene(_MIXER)
    meet = scene.instance("meet")
    assert meet.low is not None and meet.high is not None
    window = scene.window(meet.low, meet.high)
    inlets = sorted(
        (crossing for crossing in window.crossings if crossing.side == ms.GridFace.Y_LOWER),
        key=lambda crossing: crossing.low,
    )
    (outlet,) = (crossing for crossing in window.crossings if crossing.side == ms.GridFace.X_UPPER)
    assert len(inlets) == 3 and len(window.crossings) == 4
    # The junction's inputs run from the collector's far end toward its outlet,
    # and the design feeds its third, second and first liquids into them.
    liquids = {name: ms.Signal(name) for name in ("third", "second", "first")}
    ports: list[ms.LayoutPort] = []
    for crossing, (name, liquid) in zip(inlets, liquids.items(), strict=True):
        (flow,) = scene.flows_of(f"{name}_feed")
        ports.append(
            ms.LayoutPort(
                crossing.side,
                crossing.low,
                crossing.high,
                speed=flow.velocity_mm_s * 1000.0,
                media={liquid: 1.0},
            )
        )
    ports.append(ms.LayoutPort(outlet.side, outlet.low, outlet.high))
    solver = ms.SignalSolveParameters()
    solver.absolute_tolerance = 1.0e-6
    junction = ms.Environment(
        ms.Layout(boxes=list(window.boxes), size=window.size, ports=ports, wall_thickness=50.0)
    )
    for liquid in liquids.values():
        # A small molecule in water, in square micrometers per second.
        junction.carrying(liquid, ms.Medium(diffusion=500.0))
    junction.resolved_at((50.0, 50.0, 50.0)).solving(solver)
    model = ms.Model.builder("mixer junction").inside(junction).build()

    spec = _grid(model)
    shape = (spec.shape.x, spec.shape.y, spec.shape.z)
    assert shape == (204, 10, 3)
    assert (spec.origin.x, spec.origin.y, spec.origin.z) == (-25.0, -25.0, -25.0)
    # Each inlet's media enters through its own patch of the lower side.
    assert [patch.values for patch in spec.y_lower.patches] == [
        [1.0, 0.0, 0.0],
        [0.0, 1.0, 0.0],
        [0.0, 0.0, 1.0],
    ]
    assert spec.x_lower.kind == ms.GridBoundaryKind.NO_FLUX
    assert spec.velocity_field is not None
    leaving = np.asarray(spec.velocity_field.x_faces).reshape(shape[0] + 1, shape[1], shape[2])[
        shape[0] - 1
    ]
    # The outlet carries the sum of the three feeds.
    (through,) = scene.flows_of("mixer")
    assert math.isclose(
        float(leaving[leaving != 0.0].mean()), through.velocity_mm_s * 1000.0, rel_tol=5.0e-3
    )

    # Carried to a steady state, the stream leaving the junction holds the
    # three liquids in the shares the design's flow solution states for it.
    model.run(steps=120, dt=0.5)
    for name, liquid in liquids.items():
        carried = float((leaving * model.field(liquid)[shape[0] - 2]).sum() / leaving.sum())
        stated = scene.fraction(name, "meet.outlet")
        assert math.isclose(carried, stated, abs_tol=0.01), name
