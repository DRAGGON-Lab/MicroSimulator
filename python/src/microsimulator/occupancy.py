"""Native Metal/CUDA primitives for ADR 0025's coarse geometric porosity model.

Arrays and device arithmetic are float32; ledgers are accumulated in host
float64. The solver runs on an explicit GPU device with a reproducible cutoff
and has no CPU fallback: pass ``"metal"`` or ``"cuda"``, or the corresponding
``BackendKind``. Each method returns a candidate without changing its inputs.
This standalone API does not enable occupancy in Simulation or checkpoints.
"""

from __future__ import annotations

from ._core import (  # pyright: ignore[reportMissingModuleSource]
    OccupancyBalance as Balance,
)
from ._core import (  # pyright: ignore[reportMissingModuleSource]
    OccupancyCapsule as Capsule,
)
from ._core import (  # pyright: ignore[reportMissingModuleSource]
    OccupancyFace as Face,
)
from ._core import (  # pyright: ignore[reportMissingModuleSource]
    OccupancyReport as SolverReport,
)
from ._core import (  # pyright: ignore[reportMissingModuleSource]
    OccupancyReservoir as ReservoirFace,
)
from ._core import OccupancySolver  # pyright: ignore[reportMissingModuleSource]

__all__ = ["Balance", "Capsule", "Face", "OccupancySolver", "ReservoirFace", "SolverReport"]
