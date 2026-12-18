"""Versioned, non-executable MicroSimulator checkpoints.

The native core encodes, validates, and atomically writes checkpoint files.
`Model.save` writes one, and `Model.load` continues it on any backend.
"""

from __future__ import annotations

from ._core import (  # pyright: ignore[reportMissingModuleSource]
    CHECKPOINT_FORMAT,
    CHECKPOINT_VERSION,
    MAX_CHECKPOINT_BYTES,
    CheckpointError,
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
    "CheckpointError",
    "CheckpointSourceBackend",
    "JSONScalar",
    "JSONValue",
]
