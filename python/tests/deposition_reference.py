"""Float64 reference for the native biomass deposition.

The package deposits natively in binary32. This module evaluates the same
tent kernel and connected-fluid restriction in binary64 with NumPy, so the
tests can bound the native results against an independent implementation.
"""

from __future__ import annotations

import math
from collections.abc import Iterable
from typing import Protocol

import numpy as np
from engine import (
    SignalGridSpec,
)
from microsimulator import (
    Vec3,
)
from native_flow import biomass_volume
from numpy.typing import NDArray

_FloatGrid = NDArray[np.float64]
_BoolGrid = NDArray[np.bool_]


class _RodLike(Protocol):
    @property
    def position(self) -> Vec3: ...
    @property
    def length(self) -> float: ...
    @property
    def radius(self) -> float: ...


def _solid_mask(spec: SignalGridSpec) -> _BoolGrid | None:
    obstacles = spec.obstacles
    if not obstacles:
        return None
    return np.asarray(obstacles, dtype=bool).reshape(spec.shape.x, spec.shape.y, spec.shape.z)


def _deposition_weights(
    spec: SignalGridSpec, position: Vec3, averaging_radius: float, solid: _BoolGrid | None
) -> tuple[tuple[slice, ...], _FloatGrid] | None:
    """Voxel integrals of the normalized tent kernel on one connected fluid region."""
    dims = (spec.shape.x, spec.shape.y, spec.shape.z)
    origin = (spec.origin.x, spec.origin.y, spec.origin.z)
    spacing = (spec.spacing.x, spec.spacing.y, spec.spacing.z)
    centers = (position.x, position.y, position.z)
    if any(not math.isfinite(v) for v in centers):
        raise ValueError("deposited positions must be finite")
    if any(
        p < o - h / 2 or p >= o + (n - 0.5) * h
        for p, o, h, n in zip(centers, origin, spacing, dims, strict=True)
    ):
        return None  # Outside the modeled volume: removal/washout is the caller's responsibility.
    slices: list[slice] = []
    weights: list[_FloatGrid] = []
    for p, o, h, n in zip(centers, origin, spacing, dims, strict=True):
        lo = max(0, math.floor((p - averaging_radius - o) / h + 0.5))
        hi = min(n, math.ceil((p + averaging_radius - o) / h + 0.5))
        edges = (o + (np.arange(lo, hi + 1) - 0.5) * h - p) / averaging_radius
        cdf = np.where(
            edges <= -1,
            0,
            np.where(
                edges < 0,
                0.5 * (edges + 1) ** 2,
                np.where(edges < 1, 1 - 0.5 * (1 - edges) ** 2, 1),
            ),
        )
        slices.append(slice(lo, hi))
        weights.append(np.diff(cdf))
    kernel = weights[0][:, None, None] * weights[1][None, :, None] * weights[2][None, None, :]
    region = tuple(slices)
    if solid is not None:
        kernel[solid[region]] = 0
        # Restrict to one face-connected fluid component of the kernel support.
        connected = np.zeros(kernel.shape, dtype=bool)
        seed = tuple(int(i) for i in np.unravel_index(int(np.argmax(kernel)), kernel.shape))
        pending = [seed]
        while pending:
            index = pending.pop()
            if connected[index] or kernel[index] <= 0:
                continue
            connected[index] = True
            for axis in range(3):
                for offset in (-1, 1):
                    adjacent = list(index)
                    adjacent[axis] += offset
                    if 0 <= adjacent[axis] < kernel.shape[axis]:
                        pending.append(tuple(adjacent))
        kernel[~connected] = 0
    total = float(kernel.sum())
    if total <= 0:
        raise ValueError("biomass deposition has no connected fluid support")
    return region, kernel / total


def colony_volume_fraction(
    spec: SignalGridSpec,
    cells: Iterable[_RodLike],
    *,
    averaging_radius: float = 4.0,
) -> _FloatGrid:
    """Conservative biomass density B/voxel_volume, without density clipping.

    B is the effective biochemical volume, not geometric capsule volume.
    The tent kernel radius is in physical length units and remains fixed under
    mesh refinement. Boundary-truncated kernels are renormalized within one
    connected fluid region. Cells outside the grid's physical extent are omitted.
    """
    if not math.isfinite(averaging_radius) or averaging_radius <= 0:
        raise ValueError("averaging radius must be finite and positive")
    dims = (spec.shape.x, spec.shape.y, spec.shape.z)
    volume = np.zeros(dims, dtype=np.float64)
    solid = _solid_mask(spec)
    for cell in cells:
        stencil = _deposition_weights(spec, cell.position, averaging_radius, solid)
        if stencil is not None:
            region, weights = stencil
            volume[region] += biomass_volume(cell.length, cell.radius) * weights
    return volume / spec.voxel_volume


class _SpeciesRodLike(_RodLike, Protocol):
    @property
    def position(self) -> Vec3: ...
    @property
    def species(self) -> list[float]: ...


def colony_species_density(
    spec: SignalGridSpec,
    cells: Iterable[_SpeciesRodLike],
    *,
    species: int,
    averaging_radius: float = 4.0,
) -> list[float]:
    """Conservatively deposit intracellular amount concentration * biomass volume."""
    if species < 0:
        raise ValueError("species index must be non-negative")
    if not math.isfinite(averaging_radius) or averaging_radius <= 0:
        raise ValueError("averaging radius must be finite and positive")
    totals = np.zeros((spec.shape.x, spec.shape.y, spec.shape.z), dtype=np.float64)
    solid = _solid_mask(spec)
    for cell in cells:
        if species >= len(cell.species):
            raise ValueError("species index is outside the cell's species")
        amount = cell.species[species] * biomass_volume(cell.length, cell.radius)
        if not math.isfinite(amount) or amount < 0:
            raise ValueError("deposited amounts must be finite and nonnegative")
        stencil = _deposition_weights(spec, cell.position, averaging_radius, solid)
        if stencil is not None:
            region, weights = stencil
            totals[region] += amount * weights
    return [float(value) for value in (totals / spec.voxel_volume).ravel()]
