"""Exercise CUDA workspace reuse, captured arguments and reduction boundaries."""

from pathlib import Path

import microsimulator as ms
import pytest
from flow_reference import duct_grid

CUDA = ms.BackendKind.CUDA
pytestmark = pytest.mark.skipif(not ms.backend_available(CUDA), reason="CUDA unavailable")


def test_signal_replay_after_boundary_change_and_failed_batch() -> None:
    for n in (1, 255, 256, 257, 1791, 1792, 1793, 2048, 2049, 4097):
        grid = duct_grid(1, n, 1, (1, 1, 1))
        grid.integration = ms.SignalIntegrationKind.BACKWARD_EULER
        initial = [float(i % 5) for i in range(n)]
        reused = ms.Simulation(CUDA)
        reused.configure_signal_grid(grid, initial)
        for dt, value in ((0.01, 0.0), (0.01, 0.0), (0.025, 2.0)):
            fresh = ms.Simulation(CUDA)
            fresh.configure_signal_grid(grid, reused.signal_levels)
            for sim in (reused, fresh):
                if value:
                    sim.set_signal_boundary_values(ms.GridFace.Y_LOWER, [value])
                sim.step(dt)
            assert reused.signal_levels == fresh.signal_levels
        assert (
            reused.last_signal_solve_report.iterations == fresh.last_signal_solve_report.iterations
        )
        assert (
            reused.last_signal_solve_report.residual_rms
            == fresh.last_signal_solve_report.residual_rms
        )

    reused = ms.Simulation(CUDA)
    grid = duct_grid(4099, 1, 1, (1, 1, 1))
    grid.integration = ms.SignalIntegrationKind.CRANK_NICOLSON
    grid.solver = ms.SignalSolveParameters(max_iterations=1)
    initial = [float(i % 3) for i in range(grid.site_count)]
    reused.configure_signal_grid(grid, initial)
    before = reused.time
    with pytest.raises(RuntimeError):
        reused.step(0.5)
    assert reused.time == before
    assert reused.signal_levels == initial
    reused.step(1e-5)
    fresh = ms.Simulation(CUDA)
    fresh.configure_signal_grid(grid, initial)
    fresh.step(1e-5)
    assert reused.signal_levels == fresh.signal_levels


@pytest.mark.parametrize("n", [3, 257, 2048, 2049, 4097])
def test_signal_zero_iterations_after_active_batch(n: int) -> None:
    grid = duct_grid(1, n, 1, (1, 1, 1))
    grid.integration = ms.SignalIntegrationKind.BACKWARD_EULER
    sim = ms.Simulation(CUDA)
    zeros = [0.0] * n
    sim.configure_signal_grid(grid, zeros)
    for value in (0.0, 1.0, 0.0, 1.0):
        sim.set_signal_levels(zeros)
        sim.set_signal_boundary_values(ms.GridFace.Y_LOWER, [value])
        sim.step(0.01)
        report = sim.last_signal_solve_report
        if value:
            assert report.iterations > 0
            assert sim.signal_levels[0] > 0.0
        else:
            assert report.iterations == 0
            assert report.residual_rms == 0.0
            assert sim.signal_levels == zeros


def test_depth_graph_matches_fresh_system_after_rebinding() -> None:
    sim = ms.Simulation(CUDA)
    for n in (511, 512, 513, 4095, 4096, 4097, 8191, 8192, 8193, 4097):
        spec = duct_grid((n + 63) // 64, 64, 1, (1, 1, 1))
        spec.obstacles = [0] * n + [1] * (spec.site_count - n)
        first = sim.solve_depth_averaged_flow(spec)
        mobility = [1.0 + i % 3 for i in range(spec.site_count)]
        changed = sim.solve_depth_averaged_flow(spec, mobility)
        fresh = ms.Simulation(CUDA).solve_depth_averaged_flow(spec, mobility)
        assert changed.pressure == fresh.pressure
        assert changed.field.y_faces == fresh.field.y_faces
        assert changed.report.relative_residual == fresh.report.relative_residual
        assert sim.solve_depth_averaged_flow(spec).pressure == first.pressure


def test_depth_correction_reuses_only_the_current_pressure_operator() -> None:
    spec = duct_grid(5, 13, 4, (1, 1, 1))
    spec.obstacles = [int(i % 4 == 0) for i in range(spec.site_count)]
    sim = ms.Simulation(CUDA)
    params = ms.DepthAveragedFlowParameters()
    cells = ms.FlowDrag()
    cells.drag = [1.0] * spec.site_count
    # Uniform forcing in a straight duct gives a zero correction RHS.
    # Alternate with a localized force while retaining the same workspace.
    for localized in (False, True, False):
        cells.source = [
            (0.0, 2.0 if localized and i == 25 else 1.0, 0.0) if not solid else (0.0, 0.0, 0.0)
            for i, solid in enumerate(spec.obstacles)
        ]
        params.cells = cells
        params.relative_tolerance = 1e-6 if localized else 1e-5
        actual = sim.solve_depth_averaged_flow(spec, [], params)
        fresh = ms.Simulation(CUDA).solve_depth_averaged_flow(spec, [], params)
        assert actual.pressure == fresh.pressure
        assert actual.field.x_faces == fresh.field.x_faces
        assert actual.field.y_faces == fresh.field.y_faces
        assert actual.field.z_faces == fresh.field.z_faces
        assert actual.report.iterations == fresh.report.iterations
        assert actual.report.relative_residual == fresh.report.relative_residual
        if not localized:
            for i, speed in enumerate(actual.field.y_faces):
                expected = 0.0 if i % 4 == 0 else params.mean_inlet_speed
                assert speed == pytest.approx(expected, abs=1e-4)


def test_depth_device_lift_matches_host_lift_over_uneven_roof() -> None:
    spec = duct_grid(7, 11, 6, (1.0, 0.9, 0.7))
    spec.obstacles = [
        int(z == 0 or z >= 3 + (x + y) % 4) for x in range(7) for y in range(11) for z in range(6)
    ]
    sim = ms.Simulation(CUDA)
    params = ms.DepthAveragedFlowParameters()
    cells = ms.FlowDrag()
    cells.drag = [0.5] * spec.site_count
    params.cells = cells
    reference = sim.solve_depth_averaged_flow(spec, [], params)
    # An explicit zero source selects the two-solve reconstruction without
    # changing the physical problem or the requested inlet velocity.
    cells.source = [(0.0, 0.0, 0.0)] * spec.site_count
    params.cells = cells
    result = sim.solve_depth_averaged_flow(spec, [], params)
    assert any(reference.field.z_faces)
    assert result.field.x_faces == reference.field.x_faces
    assert result.field.y_faces == reference.field.y_faces
    assert result.field.z_faces == reference.field.z_faces
    assert result.pressure == reference.pressure
    assert result.report.max_speed == reference.report.max_speed


def test_crowded_deposition_reuses_sorted_runs() -> None:
    sim = ms.Simulation(CUDA)
    spec = duct_grid(1, 1, 1, (1, 1, 1))
    for n in (0, 256, 257, 1025, 513, 2):
        cells = ms.DepositCells()
        cells.positions = [ms.Vec3()] * n
        cells.radii = [0.4] * n
        cells.lengths = [1 + (i % 7) / 8 for i in range(n)]
        cells.channel_count = 1
        cells.channels = [float(i % 17) for i in range(n)]
        result = sim.deposit_biomass(spec, cells)
        assert result.channels == sim.deposit_biomass(spec, cells).channels
        cpu = ms.Simulation().deposit_biomass(spec, cells)
        assert result.density == pytest.approx(cpu.density, rel=1e-5)
        assert result.channels == pytest.approx(cpu.channels, rel=1e-5)


def test_interleaved_device_ownership() -> None:
    simulations = [
        ms.Simulation(CUDA, device_index=i) for i in range(ms.backend_device_count(CUDA))
    ]
    simulations.append(ms.Simulation(CUDA))
    grid = duct_grid(2051, 1, 1, (1, 1, 1))
    grid.integration = ms.SignalIntegrationKind.BACKWARD_EULER
    for sim in simulations:
        sim.configure_signal_grid(grid, [1.0] * grid.site_count)
    for _ in range(3):
        for sim in simulations:
            sim.step(0.01)
    for sim in simulations:
        assert sim.signal_levels == simulations[0].signal_levels


def test_contact_replay_survives_resize_and_changed_parameters() -> None:
    sim = ms.Simulation(CUDA)
    wall = ms.PlaneConstraintInit()
    wall.point = ms.Vec3(0, 0, -0.395)
    wall.inward_normal = ms.Vec3(0, 0, 1)
    sim.add_plane_constraint(wall)
    params = ms.ContactDynamicsParameters()
    for n in (1, 33, 129, 1025):
        for i in range(sim.cell_count, n):
            cell = ms.CellInit()
            cell.length, cell.radius = 1.0, 0.4
            cell.position = ms.Vec3(3 * i, 0, 0)
            cell.growth_rate = 0.01
            sim.add_cell(cell)
        for dt in (0.001, 0.001, 0.001, 0.002):
            fresh = ms.Simulation(CUDA)
            fresh.add_plane_constraint(wall)
            for state in sim.cells():
                cell = ms.CellInit()
                cell.position = state.position
                cell.direction = state.direction
                cell.radius = state.radius
                cell.length = state.length
                cell.growth_rate = state.growth_rate
                cell.compression = state.compression
                fresh.add_cell(cell)
            result = sim.step(dt, params)
            expected = fresh.step(dt, params)
            assert result.report.iterations == expected.report.iterations
            assert result.axial_loads == expected.axial_loads
            assert [(c.length, c.position.z) for c in sim.cells()] == [
                (c.length, c.position.z) for c in fresh.cells()
            ]


def test_contact_geometry_reuse_after_edits_and_slot_changes(tmp_path: Path) -> None:
    sim = ms.Simulation(CUDA)
    ids = []
    for i in range(3):
        cell = ms.CellInit()
        cell.position = ms.Vec3(10 * i, 0, 0)
        cell.direction = ms.Vec3(1, 0, 0)
        cell.radius, cell.length = 0.4, 4.0
        cell.growth_rate = 0.1
        ids.append(sim.add_cell(cell))

    params = ms.ContactDynamicsParameters()
    archive = tmp_path / "geometry.json"

    def compare_step() -> None:
        ms.save_checkpoint(sim, archive)
        fresh = ms.load_checkpoint(archive, backend=CUDA)
        actual = sim.step(0.01, params)
        expected = fresh.step(0.01, params)
        assert actual.length_increments == expected.length_increments
        assert actual.axial_loads == expected.axial_loads
        for a, b in zip(sim.cells(), fresh.cells(), strict=True):
            assert (a.id, a.length, a.compression) == (b.id, b.length, b.compression)
            assert (a.position.x, a.position.y, a.position.z) == (
                b.position.x,
                b.position.y,
                b.position.z,
            )
            assert (a.direction.x, a.direction.y, a.direction.z) == (
                b.direction.x,
                b.direction.y,
                b.direction.z,
            )

    sim.step(0.01, params)
    compare_step()
    sim.set_cell_geometry(ids[0], ms.Vec3(1, 0, 0), ms.Vec3(0, 1, 0), 3.0)
    sim.set_cell_fixed(ids[1], True)
    compare_step()
    # The slot count is unchanged but neither IDs nor geometry are reusable.
    sim.divide_equal(ids[2])
    sim.remove_cell(ids[0])
    compare_step()
    sim.remove_cell(ids[1])
    compare_step()


@pytest.mark.parametrize("boundary", ["checkpoint", "edit", "reject"])
def test_deferred_pose_after_consecutive_moves(tmp_path: Path, boundary: str) -> None:
    sim, observed = ms.Simulation(CUDA), ms.Simulation(CUDA)
    for target in (sim, observed):
        for i in range(8):
            cell = ms.CellInit()
            cell.position = ms.Vec3(1.795 * i, 0, 0)
            cell.direction = ms.Vec3(1, 0, 0)
            cell.length, cell.radius, cell.growth_rate = 1.0, 0.4, 0.2
            target.add_cell(cell)

    def snapshot(target: ms.Simulation) -> list[tuple[float, ...]]:
        return [
            (
                c.id,
                c.position.x,
                c.position.y,
                c.position.z,
                c.direction.x,
                c.direction.y,
                c.direction.z,
                c.length,
                c.compression,
            )
            for c in target.cells()
        ]

    params = ms.ContactDynamicsParameters()
    for _ in range(5):
        sim.step(0.01, params)
        observed.step(0.01, params)
        snapshot(observed)
    assert observed.cells()[0].position.x < 0

    if boundary == "checkpoint":
        path = tmp_path / "moving.json"
        ms.save_checkpoint(sim, path)
        assert snapshot(ms.load_checkpoint(path, backend=CUDA)) == snapshot(observed)
    elif boundary == "edit":
        identifier = observed.cells()[-1].id
        for target in (sim, observed):
            target.set_cell_geometry(identifier, ms.Vec3(20, 0, 0), ms.Vec3(0, 1, 0), 1.0)
    else:
        limited = ms.ContactDynamicsParameters()
        limited.max_iterations = 1
        limited.max_step_halvings = 0
        limited.overlap_tolerance = 1e-7
        with pytest.raises(RuntimeError, match="did not resolve the contacts"):
            sim.step(0.1, limited)
    assert sim.time == observed.time
    assert snapshot(sim) == snapshot(observed)
    for target in (sim, observed):
        target.step(0.01, params)
    assert snapshot(sim) == snapshot(observed)


def test_multiblock_contact_rechecks_convergence_on_replay() -> None:
    # Keep the same launch dimensions and solve parameters while changing
    # the first converged iteration. The small solve supplies a reference.
    small, large = ms.Simulation(CUDA), ms.Simulation(CUDA)
    cell = ms.CellInit()
    cell.length, cell.radius, cell.growth_rate = 1.0, 0.4, 0.2
    cell.direction = ms.Vec3(1, 0, 0)
    ids = []
    for sim, count in ((small, 3), (large, 1025)):
        active = []
        for i in range(count):
            cell.position = ms.Vec3(4 * (i % 32), 4 + 4 * (i // 32), 0)
            identifier = sim.add_cell(cell)
            if i < 3:
                active.append(identifier)
        ids.append(active)

    params = ms.ContactDynamicsParameters()
    params.max_iterations = 8
    for expected in (0, 1, 2, 0, 2, 1):
        states = []
        for sim, active in zip((small, large), ids, strict=True):
            for i, identifier in enumerate(active):
                x = 1.795 * i if i <= expected else 4.0 * i
                sim.set_cell_geometry(identifier, ms.Vec3(x, 0, 0), cell.direction, 1.0)
            result = sim.step(0.01, params)
            assert result.report.iterations == expected
            states.append([(c.position.x, c.length, c.compression) for c in sim.cells()[:3]])
        assert states[0] == states[1]


def test_multiblock_contact_replay_after_timestep_change(tmp_path: Path) -> None:
    # Above 1024 cells the first row estimate selects the multi-block solver.
    # Walls, neighbours and links produce more rows than that estimate.
    sim = ms.Simulation(CUDA)
    for z in (-1, 1):
        wall = ms.PlaneConstraintInit()
        wall.point = ms.Vec3(0, 0, 0.4 * z)
        wall.inward_normal = ms.Vec3(0, 0, -z)
        sim.add_plane_constraint(wall)
    links = []
    for i in range(1025):
        cell = ms.CellInit()
        cell.length, cell.radius = 1.0, 0.4
        cell.direction = ms.Vec3(1, 0, 0)
        cell.position = ms.Vec3(1.795 * (i % 33), 0.795 * (i // 33), 0)
        link = ms.Link()
        link.cell, link.pole, link.count = sim.add_cell(cell), -1, 1
        link.point = ms.Vec3(cell.position.x - 0.5, cell.position.y, 0)
        links.append(link)
    sim.set_links(links)
    params = ms.ContactDynamicsParameters()
    params.adhesion = ms.Adhesion(strength=1.0, seed=42)
    # Force a failure one iteration into the first replay, then retry with
    # the normal budget on the same buffers.
    limited = ms.ContactDynamicsParameters()
    limited.adhesion = params.adhesion
    limited.max_iterations = 33
    limited.max_step_halvings = 0
    with pytest.raises(RuntimeError, match="did not resolve the contacts"):
        sim.step(0.001, limited)
    assert sim.time == 0.0

    first = sim.step(0.001, params)
    assert first.report.max_rows > 4 * sim.cell_count
    assert first.report.iterations > 32

    archive = tmp_path / "contacts.json"
    for dt in (0.001, 0.002):
        ms.save_checkpoint(sim, archive)
        fresh = ms.load_checkpoint(archive, backend=CUDA)
        result = sim.step(dt, params)
        expected = fresh.step(dt, params)
        assert result.report.iterations == expected.report.iterations
        assert result.report.max_overlap == expected.report.max_overlap
        assert result.axial_loads == expected.axial_loads
        assert result.link_tensions == expected.link_tensions


def test_contact_transaction_rejects_late_species_error() -> None:
    params = ms.ContactDynamicsParameters()
    params.max_growth_fraction = 0.01
    zero = ms.RateInstruction()
    zero.operation, zero.value = ms.RateOp.CONSTANT, 0.0
    invalid = ms.RateInstruction()
    invalid.operation, invalid.first, invalid.second = ms.RateOp.DIVIDE, 0, 0
    length = ms.RateInstruction()
    length.operation = ms.RateOp.CELL_LENGTH
    valid = ms.SpeciesRatePlan(1, [length], [0])

    def initial() -> ms.Simulation:
        sim = ms.Simulation(CUDA, species_count=1)
        cell = ms.CellInit()
        cell.length, cell.radius, cell.growth_rate = 2.0, 0.4, 0.5
        cell.direction = ms.Vec3(1, 2, 3)
        cell.compression = 0.125
        cell.species = [1.0]
        sim.add_cell(cell)
        return sim

    def snapshot(sim: ms.Simulation) -> tuple[float, ...]:
        cell = sim.cells()[0]
        p, d = cell.position, cell.direction
        return (
            sim.time,
            p.x,
            p.y,
            p.z,
            d.x,
            d.y,
            d.z,
            cell.length,
            cell.compression,
            *cell.species,
        )

    sim, reference = initial(), initial()
    for _ in range(2):
        before = snapshot(sim)
        sim.set_species_rate_plan(ms.SpeciesRatePlan(1, [zero, invalid], [1]))
        with pytest.raises(ValueError, match="non-finite"):
            sim.step(0.1, params)
        assert snapshot(sim) == before
        # The retry must use the original lengths for dilution and must not
        # consume the rejected device geometry, even on a warm replay.
        for current in (sim, reference):
            current.set_species_rate_plan(valid)
            report = current.step(0.1, params).report
            assert report.substeps > 1
        assert snapshot(sim) == snapshot(reference)


def test_contact_transaction_rejects_coupled_solve() -> None:
    grid = duct_grid(1, 257, 1, (1, 1, 1))
    grid.integration = ms.SignalIntegrationKind.CRANK_NICOLSON
    grid.solver = ms.SignalSolveParameters(max_iterations=1)
    levels = [float(i % 3) for i in range(grid.site_count)]
    length = ms.RateInstruction()
    length.operation = ms.RateOp.CELL_LENGTH
    plan = ms.CoupledRatePlan(1, 1, [length], [0], [0])
    params = ms.ContactDynamicsParameters()

    def initial() -> ms.Simulation:
        sim = ms.Simulation(CUDA, species_count=1)
        sim.configure_signal_grid(grid, levels)
        sim.set_coupled_rate_plan(plan)
        cell = ms.CellInit()
        cell.species = [1.0]
        cell.position = ms.Vec3(0.5, 4.5, 0.5)
        cell.length, cell.compression = 2.0, 0.125
        sim.add_cell(cell)
        return sim

    sim, reference = initial(), initial()
    with pytest.raises(RuntimeError, match="signal solve"):
        sim.step(0.5, params)
    assert sim.time == 0.0
    assert sim.signal_levels == levels
    cell = sim.cells()[0]
    assert (cell.length, cell.compression, cell.species) == (2.0, 0.125, [1.0])
    for current in (sim, reference):
        current.step(1e-5, params)
    assert sim.signal_levels == reference.signal_levels
    assert sim.cells()[0].species == reference.cells()[0].species
    assert sim.cells()[0].length == reference.cells()[0].length


def test_growth_species_preserves_volume_change_rounding() -> None:
    sim = ms.Simulation(CUDA, species_count=1)
    cell = ms.CellInit()
    cell.length, cell.radius, cell.growth_rate = 2.0, 0.5, 0.5
    cell.species = [0.0]
    identifier = sim.add_cell(cell)
    change = ms.RateInstruction()
    change.operation = ms.RateOp.CELL_VOLUME_CHANGE_RATE
    sim.set_species_rate_plan(ms.SpeciesRatePlan(1, [change], [0]))
    sim.step(0.01)
    # Exact binary32 result from the separate CUDA growth and species kernels.
    # Subtracting two already rounded volumes loses the low bits here.
    assert sim.cell(identifier).species == [0.007854034192860126]


def test_growth_species_reuse_after_edits_and_rejected_updates(tmp_path: Path) -> None:
    sim = ms.Simulation(CUDA, species_count=2)
    length = ms.RateInstruction()
    length.operation = ms.RateOp.CELL_LENGTH
    change = ms.RateInstruction()
    change.operation = ms.RateOp.CELL_VOLUME_CHANGE_RATE
    rates = ms.SpeciesRatePlan(2, [length, change], [0, 1])
    sim.set_species_rate_plan(rates)
    cell = ms.CellInit()
    cell.length, cell.radius, cell.growth_rate = 2.0, 0.5, 0.5
    cell.species = [4.0, 2.0]
    first = sim.add_cell(cell)
    sim.step(0.25)
    assert sim.cell(first).length == 2.25
    assert sim.cell(first).species[0] == pytest.approx(4 * 3 / 3.25 + 0.25 * 2.25)

    # The kernel has already written lengths and diluted levels when a rate fails.
    zero = ms.RateInstruction()
    zero.operation, zero.value = ms.RateOp.CONSTANT, 0.0
    invalid = ms.RateInstruction()
    invalid.operation, invalid.first, invalid.second = ms.RateOp.DIVIDE, 0, 0
    sim.set_species_rate_plan(ms.SpeciesRatePlan(2, [zero, invalid], [0, 1]))
    before = sim.cell(first)
    with pytest.raises(ValueError, match="non-finite"):
        sim.step(0.1)
    assert sim.time == 0.25
    assert sim.cell(first).length == before.length
    assert sim.cell(first).species == before.species
    # Growth errors still take precedence over a bad rate in the same step.
    sim.set_cell_attributes(first, -2.0, 0)
    with pytest.raises(RuntimeError, match="growth produced"):
        sim.step(1.0)
    assert sim.cell(first).length == before.length
    assert sim.cell(first).species == before.species
    sim.set_cell_attributes(first, cell.growth_rate, 0)
    sim.set_species_rate_plan(rates)

    def compare_step(dt: float) -> None:
        path = tmp_path / "species.json"
        ms.save_checkpoint(sim, path)
        fresh = ms.load_checkpoint(path, backend=CUDA)
        sim.step(dt)
        fresh.step(dt)
        for actual, expected in zip(sim.cells(), fresh.cells(), strict=True):
            assert actual.length == expected.length
            assert actual.species == expected.species

    compare_step(0.1)
    sim.set_species(first, [7.0, 3.0])
    sim.set_cell_attributes(first, 0.25, 2)
    sim.set_cell_geometry(first, ms.Vec3(2, 0, 0), cell.direction, 4.0)
    compare_step(0.0)
    compare_step(0.125)
    sim.divide_equal(first)
    compare_step(0.125)


def test_contact_geometry_in_coupled_rates_after_host_edit() -> None:
    sim = ms.Simulation(CUDA, species_count=3)
    grid = duct_grid(1, 1, 1, (8.0, 8.0, 8.0))
    grid.diffusion = [0.0]
    sim.configure_signal_grid(grid, [0.0])
    instructions = []
    for op in (ms.RateOp.POSITION_X, ms.RateOp.CELL_LENGTH, ms.RateOp.CELL_RADIUS):
        instruction = ms.RateInstruction()
        instruction.operation = op
        instructions.append(instruction)
    sim.set_coupled_rate_plan(ms.CoupledRatePlan(3, 1, instructions, [0, 1, 2], [2]))
    cell = ms.CellInit()
    cell.position = ms.Vec3(1, 1, 1)
    cell.length, cell.radius, cell.growth_rate = 2.0, 0.25, 0.0
    cell.species = [0.0] * 3
    identifier = sim.add_cell(cell)
    for x, length in ((1.0, 2.0), (3.0, 4.0)):
        sim.set_cell_geometry(identifier, ms.Vec3(x, 1, 1), cell.direction, length)
        sim.set_species(identifier, [0.0] * 3)
        # The first update must see the edit even though the slot is unchanged.
        sim.step(0.125)
        assert sim.cell(identifier).species == [x / 8, length / 8, 0.03125]
        # Contact now publishes the same geometry in the device layout.
        result = sim.step(0.125, ms.ContactDynamicsParameters())
        assert sim.cell(identifier).species == [x / 4, length / 4, 0.0625]
        assert len(result.fluid_drags) == len(result.center_velocities) == 1
        assert result.length_increments == [0.0]


def test_coupled_sorted_runs_with_partial_tail() -> None:
    def run(backend: ms.BackendKind) -> list[float]:
        sim = ms.Simulation(backend)
        grid = duct_grid(1, 1, 1, (1.0, 1.0, 1.0))
        grid.diffusion = [0.0]
        sim.configure_signal_grid(grid, [0.0])
        rate = ms.RateInstruction()
        rate.operation = ms.RateOp.CONSTANT
        rate.value = 0.01
        sim.set_coupled_rate_plan(ms.CoupledRatePlan(0, 1, [rate], [], [0]))
        for i in range(1031):
            cell = ms.CellInit()
            cell.length = 1 + (i % 13) / 16
            sim.add_cell(cell)
        sim.step(0.001)
        return sim.signal_levels

    result = run(CUDA)
    assert result == run(CUDA)
    assert result == pytest.approx(run(ms.BackendKind.CPU), rel=1e-5)
