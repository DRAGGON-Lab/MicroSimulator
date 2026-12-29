"""Build a model from an explicitly selected Python source file.

A model file defines ``build(context)`` and returns a `Model`. The model is
then data: its checkpoints record everything needed to resume it, so resuming
loads a checkpoint and never executes a model file.
"""

from __future__ import annotations

import hashlib
import sys
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from pathlib import Path
from types import MappingProxyType, ModuleType
from typing import cast

from ._core import (  # pyright: ignore[reportMissingModuleSource]
    Backend,
    BackendKind,
    Model,
    backend_available,
    cpu,
)
from .checkpoint import JSONValue

_UINT64_MAX = (1 << 64) - 1


class BatchError(RuntimeError):
    """Raised when a model cannot be built or a run cannot be configured."""


def _empty_parameters() -> dict[str, JSONValue]:
    return {}


@dataclass(slots=True)
class ModelContext:
    """Inputs supplied to a model file's ``build(context)`` function."""

    backend: BackendKind
    device_index: int
    seed: int
    parameters: Mapping[str, JSONValue] = field(default_factory=_empty_parameters)
    experimental_cell_adhesion: bool = False
    experimental_eps: bool = False

    def __post_init__(self) -> None:
        if self.device_index < 0:
            raise BatchError("device index must be non-negative")
        if self.seed < 0 or self.seed > _UINT64_MAX:
            raise BatchError("seed must be an unsigned 64-bit integer")
        if not backend_available(self.backend, self.device_index):
            raise BatchError(
                f"backend {self.backend.name.lower()} device {self.device_index} is unavailable"
            )
        self.parameters = MappingProxyType(dict(self.parameters))

    @property
    def on(self) -> Backend:
        """The backend and device the runner selected, for ``ModelBuilder.on``."""

        if self.experimental_eps or self.experimental_cell_adhesion:
            if self.backend != BackendKind.CPU or self.device_index != 0:
                raise BatchError("experimental features require the CPU backend")
            return cpu(
                experimental_cell_adhesion=self.experimental_cell_adhesion,
                experimental_eps=self.experimental_eps,
            )
        return Backend(self.backend, self.device_index)


def build_model(
    path: str | Path,
    context: ModelContext,
    *,
    expected_sha256: str | None = None,
) -> tuple[Model, dict[str, JSONValue]]:
    """Run a model file's ``build(context)`` and return its model and provenance."""

    source_path = Path(path).resolve()
    try:
        source = source_path.read_bytes()
    except OSError as error:
        raise BatchError(f"could not read model {source_path}") from error
    digest = hashlib.sha256(source).hexdigest()
    if expected_sha256 is not None and digest != expected_sha256:
        raise BatchError(f"model digest does not match manifest: {source_path}")
    module_name = f"_microsimulator_model_{digest[:16]}"
    module = ModuleType(module_name)
    module.__file__ = str(source_path)
    module.__package__ = ""

    previous_module = sys.modules.get(module_name)
    sys.modules[module_name] = module
    sys.path.insert(0, str(source_path.parent))
    try:
        exec(compile(source, str(source_path), "exec"), module.__dict__)
        build_value = module.__dict__.get("build")
        if not callable(build_value):
            raise BatchError(f"model {source_path} must define build(context)")
        model = cast(Callable[[ModelContext], object], build_value)(context)
    except BatchError:
        raise
    except Exception as error:
        raise BatchError(f"model {source_path} failed: {error}") from error
    finally:
        sys.path.pop(0)
        if previous_module is None:
            del sys.modules[module_name]
        else:
            sys.modules[module_name] = previous_module

    if not isinstance(model, Model):
        raise BatchError(f"model {source_path} build(context) did not return a Model")
    info = model.backend
    if info.kind != context.backend or info.device_index != context.device_index:
        raise BatchError("model was built on a different backend or device; use context.on")
    provenance: dict[str, JSONValue] = {
        "model": {
            "path": str(source_path),
            "sha256": digest,
            "seed": context.seed,
            "parameters": dict(context.parameters),
        }
    }
    return model, provenance
