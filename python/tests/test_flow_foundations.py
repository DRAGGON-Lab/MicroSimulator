from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np
import pytest
from engine import Simulation
from flow_reference import duct_grid
from microsimulator import BackendKind, Vec3, backend_available
from native_flow import (
    biomass_volume,
    colony_volume_fraction,
    solve_flow_field,
)
from numpy.typing import NDArray


@dataclass
class Rod:
    position: Vec3
    length: float = 2.0
    radius: float = 0.5


@pytest.mark.parametrize("backend", list(BackendKind))
def test_parallel_depths_have_cubic_conductance(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")
    spec = duct_grid(2, 6, 4, (1, 1, 1))
    solid = np.zeros((2, 6, 4), dtype=np.uint8)
    solid[1, :, 1:] = 1
    spec.obstacles = solid.ravel().tolist()
    field, _ = solve_flow_field(spec, mean_inlet_speed=1, backend=backend)
    faces = np.asarray(field.y_faces, dtype=np.float64).reshape(2, 7, 4)
    assert math.isclose(float(faces[0, 3].sum() / faces[1, 3].sum()), 64, rel_tol=3e-5)
    # The pressure's tolerance leaves this much between the layers of the deeper half.
    assert float(faces[0, 3].max() - faces[0, 3].min()) < 2e-5


@pytest.mark.parametrize("backend", list(BackendKind))
def test_flow_over_a_step_conserves_uniform_tracer(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")
    spec = duct_grid(2, 8, 4, (1, 1, 1))
    solid = np.zeros((2, 8, 4), dtype=np.uint8)
    solid[:, 4:, 2:] = 1
    spec.obstacles = solid.ravel().tolist()
    field, _ = solve_flow_field(spec, mean_inlet_speed=1, backend=backend)
    fluxes = np.asarray(field.y_faces, dtype=np.float64).reshape(2, 9, 4).sum(axis=(0, 2))
    # Binary32 pressure differencing amplifies the pressure tolerance in fluxes.
    assert np.max(np.abs(fluxes / fluxes[0] - 1)) < 2e-5
    spec.velocity_field, spec.diffusion = field, [0]
    spec.y_lower.values = spec.y_upper.values = [1]
    simulation = Simulation(backend)
    initial = (solid == 0).astype(float).ravel().tolist()
    simulation.configure_signal_grid(spec, initial)
    simulation.step(0.01)
    assert max(abs(a - b) for a, b in zip(initial, simulation.signal_levels, strict=True)) < 2e-6


@pytest.mark.parametrize("backend", list(BackendKind))
def test_flow_over_a_step_settles_as_the_lattice_is_refined(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")

    def vertical_energy(refinement: int) -> float:
        """The integral of the square of the vertical velocity, where the depth goes from 4 to 2."""
        shape = (2, 16 * refinement, 4 * refinement)
        step = 1 / refinement
        spec = duct_grid(*shape, (step, step, step))
        solid = np.zeros(shape, dtype=np.uint8)
        solid[:, 8 * refinement :, 2 * refinement :] = 1
        spec.obstacles = solid.ravel().tolist()
        field, _ = solve_flow_field(spec, mean_inlet_speed=1, backend=backend)
        vertical = np.asarray(field.z_faces, dtype=np.float64).reshape(*shape[:2], shape[2] + 1)
        assert not vertical[:, :, 0].any() and not vertical[:, :, -1].any()
        return float((vertical**2).sum()) * step**2 / shape[0]

    coarse, medium, fine = (vertical_energy(refinement) for refinement in (2, 4, 8))
    assert fine > 0
    assert abs(fine - medium) < 0.6 * abs(medium - coarse)
    assert abs(fine - medium) < 0.1 * fine


@pytest.mark.parametrize("backend", list(BackendKind))
def test_flow_in_a_gap_of_one_height_stays_level(backend: BackendKind) -> None:
    if not backend_available(backend):
        pytest.skip("backend unavailable")
    spec = duct_grid(6, 8, 3, (1, 1, 1))
    solid = np.zeros((6, 8, 3), dtype=np.uint8)
    solid[2:4, 3:5, :] = 1
    spec.obstacles = solid.ravel().tolist()
    field, _ = solve_flow_field(spec, mean_inlet_speed=1, backend=backend)
    along = np.asarray(field.y_faces).reshape(6, 9, 3)
    assert not np.any(field.z_faces)
    assert np.array_equal(along[:, :, 0], along[:, :, 2])


def test_shallow_model_rejects_overhangs() -> None:
    spec = duct_grid(2, 6, 3, (1, 1, 1))
    solid = [0] * 36
    solid[1] = 1
    spec.obstacles = solid
    with pytest.raises(ValueError, match="contiguous"):
        solve_flow_field(spec, mean_inlet_speed=1)


def test_biomass_deposition_conserves_amount_across_refinement() -> None:
    densities: list[NDArray[np.float64]] = []
    rod = Rod(Vec3(0.3, 0.1, -0.2))
    expected = 100 * biomass_volume(rod.length, rod.radius)
    for n in (4, 8, 16):
        h = 16 / n
        spec = duct_grid(n, n, n, (h, h, h))
        spec.origin = Vec3(*([-8 + h / 2] * 3))
        density = colony_volume_fraction(spec, [rod] * 100, averaging_radius=4)
        assert math.isclose(float(density.sum()) * spec.voxel_volume, expected, rel_tol=1e-6)
        densities.append(density)
    # Exact cell integrals agree to binary32 rounding after aggregating fine
    # voxels, even above density 0.9.
    fine_to_coarse = densities[2].reshape(4, 4, 4, 4, 4, 4).mean(axis=(1, 3, 5))
    assert float(np.max(np.abs(fine_to_coarse - densities[0]))) < 2e-6
    assert float(densities[2].max()) > 0.9
