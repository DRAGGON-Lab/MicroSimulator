"""Versioned, non-executable MicroSimulator checkpoints.

The native core encodes, validates, and atomically writes checkpoint files,
and continues a simulation from one on any backend.
"""

from __future__ import annotations

from ._core import (  # pyright: ignore[reportMissingModuleSource]
    CHECKPOINT_FORMAT,
    CHECKPOINT_VERSION,
    MAX_CHECKPOINT_BYTES,
    CheckpointBundle,
    CheckpointError,
    load_checkpoint,
    load_checkpoint_bundle,
    save_checkpoint,
)
from ._core import (  # pyright: ignore[reportMissingModuleSource]
    SceneBackend as CheckpointSourceBackend,
)

type JSONScalar = str | int | float | bool | None
type JSONValue = JSONScalar | list[JSONValue] | dict[str, JSONValue]

__all__ = [
    "CHECKPOINT_FORMAT",
    "CHECKPOINT_VERSION",
    "MAX_CHECKPOINT_BYTES",
    "CheckpointBundle",
    "CheckpointError",
    "CheckpointSourceBackend",
    "JSONScalar",
    "JSONValue",
    "load_checkpoint",
    "load_checkpoint_bundle",
    "save_checkpoint",
]
