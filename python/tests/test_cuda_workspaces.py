"""Exercise CUDA workspace reuse, captured arguments and reduction boundaries."""

from math import isfinite

import microsimulator as ms
import numpy as np
import pytest
from engine import (
    CellInit,
    ContactDynamicsParameters,
    DepositCells,
    FlowDrag,
    FlowParameters,
    RateInstruction,
    RateOp,
    RatePlan,
    Simulation,
)
from flow_reference import duct_grid
from native_flow import axis_ports
from numpy.typing import ArrayLike

CUDA = ms.BackendKind.CUDA
pytestmark = pytest.mark.skipif(not ms.backend_available(CUDA), reason="CUDA unavailable")


def _assert_close(actual: ArrayLike, expected: ArrayLike) -> None:
    values = np.asarray(actual, dtype=np.float64)
    references = np.asarray(expected, dtype=np.float64)
    assert values.shape == references.shape
    for value, reference in zip(values.flat, references.flat, strict=True):
        if value == reference:
            continue
        assert isfinite(reference)
        assert abs(value - reference) <= max(1e-12, 1e-5 * abs(reference))


def test_signal_replay_after_boundary_change_and_failed_batch() -> None:
    for n in (1, 255, 256, 257, 1791, 1792, 1793, 2048, 2049, 4097):
        grid = duct_grid(1, n, 1, (1, 1, 1))
        initial = [float(i % 5) for i in range(n)]
        reused = Simulation(CUDA)
        reused.configure_signal_grid(grid, initial)
        for dt, value in ((0.01, 0.0), (0.01, 0.0), (0.025, 2.0)):
            fresh = Simulation(CUDA)
            fresh.configure_signal_grid(grid, reused.signal_levels)
            for sim in (reused, fresh):
                if value:
                    sim.set_signal_boundary_values(ms.GridFace.Y_LOWER, [value])
                sim.step(dt)
            assert reused.signal_levels == fresh.signal_levels
        reused_report = reused.last_signal_solve_report
        fresh_report = fresh.last_signal_solve_report
        assert reused_report is not None
        assert fresh_report is not None
        assert reused_report.iterations == fresh_report.iterations
        assert reused_report.residual_rms == fresh_report.residual_rms

    reused = Simulation(CUDA)
    grid = duct_grid(4099, 1, 1, (1, 1, 1))
    grid.solver = ms.SignalSolveParameters(max_iterations=1)
    initial = [float(i % 3) for i in range(grid.site_count)]
    reused.configure_signal_grid(grid, initial)
    before = reused.time
    with pytest.raises(RuntimeError):
        reused.step(0.5)
    assert reused.time == before
    assert reused.signal_levels == initial
    reused.step(1e-5)
    fresh = Simulation(CUDA)
    fresh.configure_signal_grid(grid, initial)
    fresh.step(1e-5)
    assert reused.signal_levels == fresh.signal_levels


def test_depth_graph_matches_fresh_system_after_rebinding() -> None:
    sim = Simulation(CUDA)
    for n in (511, 512, 513, 4095, 4096, 4097, 8191, 8192, 8193, 4097):
        spec = duct_grid((n + 63) // 64, 64, 1, (1, 1, 1))
        spec.obstacles = [0] * n + [1] * (spec.site_count - n)
        ports = axis_ports(spec, "y", 1.0)
        first = sim.solve_flow(spec, ports)
        dragged = FlowParameters()
        forcing = FlowDrag()
        forcing.drag = [12.0 * (i % 3) for i in range(spec.site_count)]
        dragged.forcing = forcing
        changed = sim.solve_flow(spec, ports, dragged)
        fresh = Simulation(CUDA).solve_flow(spec, ports, dragged)
        assert changed.pressure == fresh.pressure
        assert changed.field.y_faces == fresh.field.y_faces
        assert changed.report.relative_residual == fresh.report.relative_residual
        assert sim.solve_flow(spec, ports).pressure == first.pressure


def test_crowded_deposition_reuses_sorted_runs() -> None:
    sim = Simulation(CUDA)
    spec = duct_grid(1, 1, 1, (1, 1, 1))
    for n in (0, 256, 257, 1025, 513, 2):
        cells = DepositCells()
        cells.positions = [ms.Vec3()] * n
        cells.radii = [0.4] * n
        cells.lengths = [1 + (i % 7) / 8 for i in range(n)]
        cells.channel_count = 1
        cells.channels = [float(i % 17) for i in range(n)]
        result = sim.deposit_biomass(spec, cells)
        assert result.channels == sim.deposit_biomass(spec, cells).channels
        cpu = Simulation().deposit_biomass(spec, cells)
        _assert_close(result.density, cpu.density)
        _assert_close(result.channels, cpu.channels)


def test_interleaved_device_ownership() -> None:
    simulations = [Simulation(CUDA, device_index=i) for i in range(ms.backend_device_count(CUDA))]
    simulations.append(Simulation(CUDA))
    grid = duct_grid(2051, 1, 1, (1, 1, 1))
    for sim in simulations:
        sim.configure_signal_grid(grid, [1.0] * grid.site_count)
    for _ in range(3):
        for sim in simulations:
            sim.step(0.01)
    for sim in simulations:
        assert sim.signal_levels == simulations[0].signal_levels


def test_contact_replay_survives_resize_and_changed_parameters() -> None:
    sim = Simulation(CUDA)
    wall = ms.PlaneConstraintInit()
    wall.point = ms.Vec3(0, 0, -0.395)
    wall.inward_normal = ms.Vec3(0, 0, 1)
    sim.add_plane_constraint(wall)
    params = ContactDynamicsParameters()
    for n in (1, 33, 129):
        for i in range(sim.cell_count, n):
            cell = CellInit()
            cell.length, cell.radius = 1.0, 0.4
            cell.position = ms.Vec3(3 * i, 0, 0)
            cell.growth_rate = 0.01
            sim.add_cell(cell)
        for dt in (0.001, 0.001, 0.001, 0.002):
            fresh = Simulation(CUDA)
            fresh.add_plane_constraint(wall)
            for state in sim.cells():
                cell = CellInit()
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


def test_coupled_sorted_runs_with_partial_tail() -> None:
    def run(backend: ms.BackendKind) -> list[float]:
        sim = Simulation(backend)
        grid = duct_grid(1, 1, 1, (1.0, 1.0, 1.0))
        grid.diffusion = [0.0]
        sim.configure_signal_grid(grid, [0.0])
        rate = RateInstruction()
        rate.operation = RateOp.CONSTANT
        rate.value = 0.01
        sim.set_rate_plan(RatePlan(0, 1, [rate], [], [0]))
        for i in range(1031):
            cell = CellInit()
            cell.length = 1 + (i % 13) / 16
            sim.add_cell(cell)
        sim.step(0.001)
        return sim.signal_levels

    result = run(CUDA)
    assert result == run(CUDA)
    _assert_close(result, run(ms.BackendKind.CPU))
