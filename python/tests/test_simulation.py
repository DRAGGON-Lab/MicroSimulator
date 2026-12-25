from __future__ import annotations

import math

import pytest
from engine import (
    CellInit,
    ContactDynamicsParameters,
    GridBoundaryKind,
    GridShape,
    RateInstruction,
    RateOp,
    RatePlan,
    SignalGridSpec,
    SignalGridVelocityField,
    Simulation,
)
from microsimulator import (
    BackendKind,
    BoxConstraintInit,
    ConstraintContactParameters,
    ConstraintRegion,
    ContactParameters,
    ExternalConstraintKind,
    PlaneConstraintInit,
    RodContactLocation,
    Vec3,
    backend_available,
    backend_device_count,
)


def rate_instruction(
    operation: RateOp,
    *,
    first: int = 0,
    second: int = 0,
    third: int = 0,
    value: float = 0.0,
) -> RateInstruction:
    instruction = RateInstruction()
    instruction.operation = operation
    instruction.first = first
    instruction.second = second
    instruction.third = third
    instruction.value = value
    return instruction


@pytest.mark.parametrize("backend", list(BackendKind))
@pytest.mark.parametrize(("growth_rate", "dt"), [(-2.0, 1.0), (1.0e30, 1.0e30)])
def test_invalid_growth_result_is_rejected_and_rolled_back(
    backend: BackendKind, growth_rate: float, dt: float
) -> None:
    if not backend_available(backend):
        pytest.skip("native backend is not built")

    simulation = Simulation(backend)
    initial = CellInit()
    initial.length = 4.0
    initial.growth_rate = growth_rate
    cell = simulation.add_cell(initial)

    with pytest.raises(RuntimeError, match="non-finite or negative cell length"):
        simulation.step(dt)

    assert simulation.cell(cell).length == 4.0
    assert simulation.time == 0.0
    simulation.validate()


@pytest.mark.parametrize("backend", list(BackendKind))
def test_growth_and_division_preserve_declared_semantics(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("native backend is not built")

    simulation = Simulation(backend)
    initial = CellInit()
    initial.position = Vec3(2.0, 3.0, 0.0)
    initial.direction = Vec3(2.0, 0.0, 0.0)
    initial.length = 4.0
    initial.radius = 0.5
    initial.growth_rate = 0.25
    initial.cell_type = 7

    parent = simulation.add_cell(initial)
    simulation.step(0.5)
    assert math.isclose(simulation.cell(parent).length, 4.625)

    first, second = simulation.divide(parent)
    assert simulation.cell_count == 2
    assert simulation.lineage_parent(first) == parent
    assert simulation.lineage_parent(second) == parent
    assert [cell.slot for cell in simulation.cells()] == [0, 1]
    assert all(math.isclose(cell.direction.x, 1.0) for cell in simulation.cells())
    simulation.validate()


@pytest.mark.parametrize("backend", list(BackendKind))
def test_division_preserves_capsule_extent(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("native backend is not built")

    simulation = Simulation(backend)
    initial = CellInit()
    initial.position = Vec3(2.0, 3.0, 0.0)
    initial.direction = Vec3(2.0, 0.0, 0.0)
    initial.length = 6.0
    initial.radius = 0.5
    parent = simulation.add_cell(initial)

    first, second = simulation.divide(parent)
    first_cell = simulation.cell(first)
    second_cell = simulation.cell(second)
    assert math.isclose(first_cell.length, 2.5)
    assert math.isclose(second_cell.length, 2.5)
    assert math.isclose(first_cell.position.x, 0.25)
    assert math.isclose(second_cell.position.x, 3.75)
    assert math.isclose(
        (second_cell.position.x - second_cell.length * 0.5)
        - (first_cell.position.x + first_cell.length * 0.5),
        2.0 * initial.radius,
    )
    simulation.validate()


def test_fixed_attribute_is_mutable_and_inherited() -> None:
    simulation = Simulation()
    initial = CellInit()
    initial.length = 4.0
    initial.fixed = True
    parent = simulation.add_cell(initial)
    assert simulation.cell(parent).fixed

    simulation.set_cell_fixed(parent, False)
    assert not simulation.cell(parent).fixed
    simulation.set_cell_fixed(parent, True)
    first, second = simulation.divide(parent)
    assert simulation.cell(first).fixed
    assert simulation.cell(second).fixed


@pytest.mark.parametrize("backend", list(BackendKind))
def test_unavailable_backend_fails_instead_of_falling_back(backend: BackendKind) -> None:
    if backend_available(backend):
        Simulation(backend)
        return
    with pytest.raises(RuntimeError, match=r"not implemented|unavailable"):
        Simulation(backend)


def test_backend_device_selection_is_explicit() -> None:
    assert backend_device_count(BackendKind.CPU) == 1
    assert backend_available(BackendKind.CPU, 0)
    assert not backend_available(BackendKind.CPU, 1)
    assert Simulation(device_index=0).backend_info.device_index == 0
    with pytest.raises(IndexError, match="device index 0"):
        Simulation(device_index=1)

    for backend in BackendKind:
        count = backend_device_count(backend)
        assert backend_available(backend) == (count > 0)
        assert not backend_available(backend, count)
        if count > 0:
            assert Simulation(backend, device_index=0).backend_info.device_index == 0


def test_invalid_time_step_is_rejected() -> None:
    simulation = Simulation()
    with pytest.raises(ValueError, match="time step"):
        simulation.step(-0.1)


@pytest.mark.parametrize("backend", list(BackendKind))
@pytest.mark.parametrize("coupled", [False, True])
def test_zero_growth_preserves_inert_concentrations(backend: BackendKind, coupled: bool) -> None:
    if not backend_available(backend):
        pytest.skip("native backend is not built")
    sim = Simulation(backend, species_count=1)
    if coupled:
        spec = SignalGridSpec()
        shape = GridShape()
        shape.x = shape.y = shape.z = 1
        spec.shape, spec.origin, spec.spacing = shape, Vec3(-2, -2, -2), Vec3(4, 4, 4)
        spec.signal_count, spec.diffusion = 1, [0.0]
        sim.configure_signal_grid(spec, [10.0])
        zero = rate_instruction(RateOp.CONSTANT)
        sim.set_rate_plan(RatePlan(1, 1, [zero], [0], [0]))

    # Non-binary radii expose rounding differences when the device and host
    # independently calculate the two volumes of an unchanged cell.
    for length, radius in ((3.0, 0.65), (2.0, 0.35), (1.5, 0.4), (2.2, 0.45)):
        cell = CellInit()
        cell.length, cell.radius, cell.growth_rate = length, radius, 0.0
        cell.species = [1.0]
        sim.add_cell(cell)
    sim.step(0.0)
    assert all(cell.species == [1.0] for cell in sim.cells())
    for _ in range(64):
        sim.step(0.01)
    assert all(cell.species == [1.0] for cell in sim.cells())
    if coupled:
        assert sim.signal_levels == [10.0]


@pytest.mark.parametrize("backend", list(BackendKind))
def test_species_step_dilutes_then_evaluates_typed_rates(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("native backend is not built")
    simulation = Simulation(backend, species_count=2)
    cell = CellInit()
    cell.length = 2.0
    cell.radius = 0.5
    cell.growth_rate = 0.5
    cell.species = [4.0, 2.0]
    cell_id = simulation.add_cell(cell)

    plan = RatePlan(
        2,
        0,
        [
            rate_instruction(RateOp.CONSTANT, value=2.0),
            rate_instruction(RateOp.SPECIES, first=0),
            rate_instruction(RateOp.CONSTANT, value=-0.5),
            rate_instruction(RateOp.MULTIPLY, first=1, second=2),
        ],
        [0, 3],
    )
    simulation.set_rate_plan(plan)
    simulation.step(0.25)

    result = simulation.cell(cell_id)
    dilution = 3.0 / 3.375
    assert simulation.species_count == 2
    assert math.isclose(result.species[0], 4.0 * dilution + 0.5, rel_tol=1.0e-6)
    assert math.isclose(
        result.species[1],
        2.0 * dilution - 0.5 * (4.0 * dilution) * 0.25,
        rel_tol=1.0e-6,
    )

    first, second = simulation.divide(cell_id)
    assert simulation.cell(first).species == result.species
    assert simulation.cell(second).species == result.species
    simulation.set_species(first, [3.0, 4.0])
    assert simulation.cell(first).species == [3.0, 4.0]
    assert simulation.cell(second).species == result.species


def test_species_plan_rejects_forward_references() -> None:
    with pytest.raises(ValueError, match="earlier instruction"):
        RatePlan(
            1,
            0,
            [rate_instruction(RateOp.NEGATE, first=0)],
            [0],
        )


@pytest.mark.parametrize("backend", list(BackendKind))
def test_contact_graph_is_available_through_the_public_api(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("native backend is not built")
    simulation = Simulation(backend)
    first = CellInit()
    first.length = 4.0
    first.radius = 0.5
    second = CellInit()
    second.position = Vec3(0.0, 0.8, 0.0)
    second.length = 4.0
    second.radius = 0.5
    simulation.add_cell(first)
    simulation.add_cell(second)

    parameters = ContactParameters()
    graph = simulation.find_cell_contacts(parameters)
    assert graph.cell_count == 2
    assert not graph.empty
    assert len(graph) == 2
    assert graph.incident_contact_indices(0) == [0, 1]
    assert graph.neighbor_ids(0) == [2]
    assert graph.neighbor_ids(1) == [1]
    assert [contact.ordinal for contact in graph.contacts] == [0, 1]
    assert all(
        math.isclose(contact.signed_separation, -0.2, abs_tol=1.0e-6) for contact in graph.contacts
    )


def test_contact_step_pushes_overlapping_cells_apart() -> None:
    simulation = Simulation()
    first = CellInit()
    first.length = 4.0
    first.growth_rate = 0.0
    second = CellInit()
    second.position = Vec3(0.0, 0.8, 0.0)
    second.length = 4.0
    second.growth_rate = 0.0
    first_id = simulation.add_cell(first)
    second_id = simulation.add_cell(second)

    parameters = ContactDynamicsParameters()
    result = simulation.step(0.05, parameters)

    # One step recovers the overlap limit, shared equally by cells of equal drag.
    assert result.report.max_rows >= 1
    below, above = simulation.cell(first_id), simulation.cell(second_id)
    assert math.isclose(below.position.y, -0.025, abs_tol=2.0e-3)
    assert math.isclose(above.position.y, 0.825, abs_tol=2.0e-3)
    assert math.isclose(below.length, 4.0)
    for _ in range(8):
        result = simulation.step(0.05, parameters)
    assert result.report.max_overlap <= 2.0e-3
    assert simulation.cell(second_id).position.y - simulation.cell(first_id).position.y >= 0.998


@pytest.mark.parametrize("backend", list(BackendKind))
def test_plane_constraint_graph_is_typed_and_incident(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("native backend is not built")
    simulation = Simulation(backend)
    cell = CellInit()
    cell.position = Vec3(0.0, 0.25, 0.0)
    cell.length = 2.0
    cell.radius = 0.5
    cell_id = simulation.add_cell(cell)

    plane = PlaneConstraintInit()
    plane.point = Vec3(0.0, 0.0, 0.0)
    plane.inward_normal = Vec3(0.0, 2.0, 0.0)
    constraint_id = simulation.add_plane_constraint(plane)

    parameters = ConstraintContactParameters()
    graph = simulation.find_external_contacts(parameters)

    assert graph.cell_count == 1
    assert len(graph) == 2
    assert graph.incident_contact_indices(0) == [0, 1]
    assert all(contact.cell_id == cell_id for contact in graph.contacts)
    assert all(contact.constraint_id == constraint_id for contact in graph.contacts)
    assert all(
        contact.constraint_kind == ExternalConstraintKind.PLANE for contact in graph.contacts
    )
    assert [contact.location for contact in graph.contacts] == [
        RodContactLocation.NEGATIVE,
        RodContactLocation.POSITIVE,
    ]
    assert all(math.isclose(contact.signed_separation, -0.25) for contact in graph.contacts)
    assert all(math.isclose(contact.normal.y, -1.0) for contact in graph.contacts)
    assert all(math.isclose(contact.point_on_cell.y, -0.25) for contact in graph.contacts)


@pytest.mark.parametrize("backend", list(BackendKind))
def test_constraints_participate_in_the_contact_solve(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("native backend is not built")
    simulation = Simulation(backend)
    cell = CellInit()
    cell.position = Vec3(0.0, 0.4, 0.0)
    cell.length = 2.0
    cell.radius = 0.5
    cell_id = simulation.add_cell(cell)

    plane = PlaneConstraintInit()
    plane.inward_normal = Vec3(0.0, 1.0, 0.0)
    simulation.add_plane_constraint(plane)

    simulation.step(0.05, ContactDynamicsParameters())

    assert simulation.cell(cell_id).position.y > 0.4


@pytest.mark.parametrize("backend", list(BackendKind))
def test_box_constraints_participate_in_the_contact_solve(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("native backend is not built")
    simulation = Simulation(backend)
    cell = CellInit()
    cell.position = Vec3(1.4, 0.0, 0.0)
    cell.direction = Vec3(0.0, 1.0, 0.0)
    cell.length = 2.0
    cell.radius = 0.5
    cell_id = simulation.add_cell(cell)

    box = BoxConstraintInit()
    box.half_extents = Vec3(1.0, 2.0, 1.0)
    box.allowed_region = ConstraintRegion.OUTSIDE
    constraint_id = simulation.add_box_constraint(box)

    graph = simulation.find_external_contacts()
    assert len(graph) == 2
    assert all(contact.constraint_id == constraint_id for contact in graph.contacts)
    assert all(contact.constraint_kind == ExternalConstraintKind.BOX for contact in graph.contacts)
    assert all(
        math.isclose(contact.signed_separation, -0.1, abs_tol=1.0e-6) for contact in graph.contacts
    )

    simulation.step(0.05, ContactDynamicsParameters())

    assert simulation.cell(cell_id).position.x > 1.4


@pytest.mark.parametrize("backend", list(BackendKind))
def test_finite_wall_detects_midspan_capsule_contact(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("native backend is not built")
    simulation = Simulation(backend)
    cell = CellInit()
    cell.position = Vec3(0.0, 1.25, 0.0)
    cell.direction = Vec3(1.0, 0.0, 0.0)
    cell.length = 3.5
    cell.radius = 0.5
    cell_id = simulation.add_cell(cell)

    wall = BoxConstraintInit()
    wall.half_extents = Vec3(1.0, 1.0, 5.0)
    constraint_id = simulation.add_box_constraint(wall)

    graph = simulation.find_external_contacts()
    assert len(graph) == 1
    contact = graph.contacts[0]
    assert contact.constraint_id == constraint_id
    assert contact.constraint_kind == ExternalConstraintKind.BOX
    assert contact.location == RodContactLocation.INTERIOR
    assert math.isclose(contact.point_on_cell.x, 0.0, abs_tol=2.0e-5)
    assert math.isclose(contact.point_on_cell.y, 0.75, abs_tol=2.0e-5)
    assert math.isclose(contact.normal.y, -1.0, abs_tol=2.0e-5)
    assert math.isclose(contact.signed_separation, -0.25, abs_tol=2.0e-5)

    simulation.step(0.05, ContactDynamicsParameters())
    assert simulation.cell(cell_id).position.y > 1.25


@pytest.mark.parametrize("backend", [BackendKind.METAL, BackendKind.CUDA])
def test_native_growth_matches_cpu(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("native backend is not built")

    cpu = Simulation(BackendKind.CPU)
    native = Simulation(backend)
    for index in range(33):
        cell = CellInit()
        cell.length = 1.0 + index * 0.1
        cell.growth_rate = (index % 7) * 0.025
        assert cpu.add_cell(cell) == native.add_cell(cell)

    for dt in (0.01, 0.025, 0.1):
        cpu.step(dt)
        native.step(dt)

    for cpu_cell, native_cell in zip(cpu.cells(), native.cells(), strict=True):
        assert math.isclose(cpu_cell.length, native_cell.length, abs_tol=1.0e-6)


def uniform_flow_grid(*, origin: float, spacing: float, sites: int, speed: float) -> SignalGridSpec:
    """A collapsed y/z lattice carrying a uniform x flow between fixed ends."""

    shape = GridShape()
    shape.x, shape.y, shape.z = sites, 1, 1
    grid = SignalGridSpec()
    grid.signal_count = 1
    grid.shape = shape
    grid.origin = Vec3(origin, 0.0, 0.0)
    grid.spacing = Vec3(spacing, 1.0, 1.0)
    grid.diffusion = [0.0]
    grid.x_lower.kind = GridBoundaryKind.FIXED
    grid.x_lower.values = [0.0]
    grid.x_upper.kind = GridBoundaryKind.FIXED
    grid.x_upper.values = [0.0]
    field = SignalGridVelocityField()
    field.x_faces = [speed] * (sites + 1)
    field.y_faces = [0.0] * (2 * sites)
    field.z_faces = [0.0] * (2 * sites)
    grid.velocity_field = field
    return grid


@pytest.mark.parametrize(("origin", "spacing"), [(0.0, 1.0), (0.1, 0.3), (-97.5, 1.65), (0.7, 5.0)])
def test_flow_drift_clamps_endpoints_on_any_lattice(origin: float, spacing: float) -> None:
    sites = 33
    simulation = Simulation()
    simulation.configure_signal_grid(
        uniform_flow_grid(origin=origin, spacing=spacing, sites=sites, speed=2.0)
    )
    cell = CellInit()
    cell.position = Vec3(origin + spacing * (sites - 1), 0.0, 0.0)
    cell.direction = Vec3(1.0, 0.0, 0.0)
    cell.length = 2.0 * spacing
    cell.radius = 0.3
    cell.growth_rate = 0.0
    cell_id = simulation.add_cell(cell)

    simulation.step(0.1, ContactDynamicsParameters())

    assert math.isclose(
        simulation.cell(cell_id).position.x,
        origin + spacing * (sites - 1) + 0.2,
        rel_tol=1.0e-5,
        abs_tol=1.0e-5,
    )


def flow_beside_a_wall(backend: BackendKind) -> Simulation:
    """Fluid that slides along x at speed two, past a wall that fills y below 1.5."""

    if not backend_available(backend):
        pytest.skip(f"{backend} backend is unavailable")
    sites = 7
    grid = uniform_flow_grid(origin=0.0, spacing=1.0, sites=sites, speed=2.0)
    shape = GridShape()
    shape.x, shape.y, shape.z = sites, sites, 1
    grid.shape = shape
    solid = [y < 2 for _ in range(sites) for y in range(sites)]
    grid.obstacles = [int(wall) for wall in solid]
    field = SignalGridVelocityField()
    field.x_faces = [0.0 if y < 2 else 2.0 for _ in range(sites + 1) for y in range(sites)]
    field.y_faces = [0.0] * (sites * (sites + 1))
    field.z_faces = [0.0] * (2 * sites * sites)
    grid.velocity_field = field
    simulation = Simulation(backend)
    simulation.configure_signal_grid(grid, [0.0 if wall else 1.0 for wall in solid])
    wall = BoxConstraintInit()
    wall.center = Vec3(3.0, -8.5, 0.0)
    wall.half_extents = Vec3(50.0, 10.0, 50.0)
    simulation.add_box_constraint(wall)
    return simulation


@pytest.mark.parametrize("backend", [BackendKind.CPU, BackendKind.METAL, BackendKind.CUDA])
@pytest.mark.parametrize(
    ("depth", "share"),
    [(-0.4, 1.0), (0.0, 1.0), (0.1, 0.75), (0.2, 0.5), (0.3, 0.25), (0.5, 0.0)],
)
def test_a_cell_pushed_into_a_wall_loses_touch_with_the_flow(
    backend: BackendKind, depth: float, share: float
) -> None:
    """The flow carries a cell less the deeper its center lies in a wall.

    One radius deep it has no touch with the fluid left. Beside the wall the
    mean leaves the wall out, so the cell feels the whole speed there.
    """

    simulation = flow_beside_a_wall(backend)
    cell = CellInit()
    cell.position = Vec3(3.0, 1.5 - depth, 0.0)
    cell.direction = Vec3(1.0, 0.0, 0.0)
    cell.length = 0.0
    cell.radius = 0.4
    cell.growth_rate = 0.0
    cell_id = simulation.add_cell(cell)

    simulation.step(0.01, ContactDynamicsParameters())

    moved = simulation.cell(cell_id).position.x - 3.0
    assert math.isclose(moved, 0.02 * share, abs_tol=1.0e-3)


def test_a_signal_inside_a_wall_has_no_level() -> None:
    simulation = flow_beside_a_wall(BackendKind.CPU)
    with pytest.raises(ValueError, match="inside a grid obstacle"):
        simulation.sample_signals(Vec3(3.0, 0.0, 0.0))
