"""The simulation beneath a model, for tests that drive the engine directly.

The package's interface is the model. These names reach the engine
underneath it: a simulation built and stepped by hand, the simulation of a
model, and checkpoints and scene frames of a simulation alone.
"""

from microsimulator._core import (  # pyright: ignore[reportMissingModuleSource]
    CheckpointBundle,
    Simulation,
    capture_simulation_scene,
    load_checkpoint,
    load_checkpoint_bundle,
    save_checkpoint,
    simulation_of,
)

__all__ = [
    "CheckpointBundle",
    "Simulation",
    "capture_simulation_scene",
    "load_checkpoint",
    "load_checkpoint_bundle",
    "save_checkpoint",
    "simulation_of",
]
