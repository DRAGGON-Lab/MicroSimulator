"""Reusable deterministic division policies for native controllers."""

from __future__ import annotations

import math
import random
import re
from dataclasses import dataclass
from typing import cast

import numpy as np

from ._core import CellInit, Simulation, Vec3  # pyright: ignore[reportMissingModuleSource]
from .checkpoint import JSONValue
from .controller import ControllerStateError, ControllerStep, DivisionEvent, DivisionRequest

_STATE_KEY = re.compile(r"[A-Za-z][A-Za-z0-9._-]{0,127}\Z")


def _valid_cell_id(value: object) -> bool:
    return isinstance(value, int) and not isinstance(value, bool) and value > 0


def capped_founder_length(requested: float, target: float) -> float:
    """Return a native-representable centerline length no greater than target.

    This is an opt-in model initialization policy. It never changes the sampled
    target, and must not be applied when restoring existing cells.
    """
    if any(not math.isfinite(value) or value < 0.0 for value in (requested, target)):
        raise ValueError("founder length and target must be finite and non-negative")
    bounded = min(requested, target)
    if bounded > float(np.finfo(np.float32).max):
        raise ValueError("founder length exceeds native single precision range")
    result = np.float32(bounded)
    if float(result) > bounded:
        result = np.nextafter(result, np.float32(0.0))
    return float(result)


class _DivisionTargets:
    __slots__ = ()
    jitter_z: bool | None
    state_key: str

    def _validate_options(self) -> None:
        if self.jitter_z is not None and not isinstance(cast(object, self.jitter_z), bool):
            raise ValueError("division jitter_z must be Boolean or None")
        if _STATE_KEY.fullmatch(self.state_key) is None:
            raise ValueError("division state key is invalid")

    def _sample_target(self, rng: random.Random, length: float, radius: float) -> float:
        raise NotImplementedError

    def initialize_founders(
        self,
        simulation: Simulation,
        state: dict[str, JSONValue],
        rng: random.Random,
        founders: tuple[CellInit, ...],
    ) -> tuple[int, ...]:
        """Assign one target per founder and insert its native geometry.

        An absolute target may cap the founder length. Birth-conditioned targets
        preserve the measured geometry. Restoration reuses stored targets.
        """
        if self.state_key in state:
            raise ControllerStateError(f"controller state already contains {self.state_key!r}")
        targets: dict[str, JSONValue] = {}
        ids: list[int] = []
        for founder in founders:
            target = self._sample_target(rng, founder.length, founder.radius)
            founder.length = capped_founder_length(founder.length, target)
            cell_id = simulation.add_cell(founder)
            ids.append(cell_id)
            targets[str(cell_id)] = target
        state[self.state_key] = {"targets": targets}
        return tuple(ids)

    def _targets(self, step: ControllerStep) -> dict[str, JSONValue]:
        policy = step.state.get(self.state_key)
        if not isinstance(policy, dict) or set(policy) != {"targets"}:
            raise ControllerStateError(f"controller state {self.state_key!r} is invalid")
        targets = policy["targets"]
        if not isinstance(targets, dict):
            raise ControllerStateError(f"controller state {self.state_key!r} targets are invalid")
        return targets

    def _validated_targets(self, step: ControllerStep) -> dict[str, JSONValue]:
        targets = self._targets(step)
        for target in targets.values():
            if (
                not isinstance(target, int | float)
                or isinstance(target, bool)
                or not math.isfinite(target)
                or target < 0.0
            ):
                raise ControllerStateError("division target is invalid")
        return targets

    def requests(self, step: ControllerStep) -> tuple[DivisionRequest, ...]:
        """Return stable-ID-ordered division requests for cells above target length."""

        targets = self._validated_targets(step)
        if set(targets) != {str(cell.id) for cell in step.cells}:
            raise ControllerStateError("division targets do not match active cell identities")
        return tuple(
            DivisionRequest(cell.id)
            for cell in step.cells
            if cell.length > float(cast(int | float, targets[str(cell.id)]))
        )

    def forget(self, step: ControllerStep, cell_ids: tuple[int, ...]) -> None:
        """Drop division targets for cells the returned plan removes."""

        targets = self._targets(step)
        for cell_id in cell_ids:
            targets.pop(str(cell_id), None)

    def on_division(self, step: ControllerStep, event: DivisionEvent) -> None:
        """Transfer policy state, apply optional jitter, and sample daughter targets."""

        # `requests` checks the targets against every active cell once a step;
        # an event checks only the three cells it concerns, so a step's events
        # together cost time linear in the population.
        targets = self._targets(step)
        parent_key = str(event.parent.id)
        first_key = str(event.first.id)
        second_key = str(event.second.id)
        if parent_key not in targets or first_key in targets or second_key in targets:
            raise ControllerStateError("division targets do not match pre-division identities")
        del targets[parent_key]
        if self.jitter_z is not None:
            for daughter in (event.first, event.second):
                jitter = [step.rng.uniform(-1.0e-3, 1.0e-3) for _ in range(3)]
                if not self.jitter_z:
                    jitter[2] = 0.0
                direction = Vec3(
                    daughter.direction.x + jitter[0],
                    daughter.direction.y + jitter[1],
                    daughter.direction.z + jitter[2],
                )
                step.simulation.set_cell_geometry(
                    daughter.id,
                    daughter.position,
                    direction,
                    daughter.length,
                )
        targets[first_key] = self._sample_target(step.rng, event.first.length, event.first.radius)
        targets[second_key] = self._sample_target(
            step.rng, event.second.length, event.second.radius
        )


@dataclass(frozen=True, slots=True)
class UniformLengthDivision(_DivisionTargets):
    """Divide above per-cell thresholds sampled from one uniform distribution.

    ``jitter_z=None`` disables orientation jitter; ``False`` adds XY-only
    perturbations; ``True`` adds XYZ perturbations. XY-only jitter leaves the
    inherited Z component unchanged before native direction normalization,
    which can change its normalized value. Neither option constrains daughter
    positions, contact mechanics, or flow drift to a plane.
    """

    minimum: float
    maximum: float
    jitter_z: bool | None = None
    state_key: str = "length_division"

    def __post_init__(self) -> None:
        if (
            not math.isfinite(self.minimum)
            or not math.isfinite(self.maximum)
            or self.minimum < 0.0
            or self.maximum < self.minimum
        ):
            raise ValueError("division target range must be finite, ordered, and non-negative")
        self._validate_options()

    def _sample_target(self, rng: random.Random, length: float, radius: float) -> float:
        return rng.uniform(self.minimum, self.maximum)

    def initialize(
        self,
        state: dict[str, JSONValue],
        rng: random.Random,
        cell_ids: tuple[int, ...],
    ) -> None:
        """Create targets for founder cells before constructing a controller."""

        if self.state_key in state:
            raise ControllerStateError(f"controller state already contains {self.state_key!r}")
        if len(cell_ids) != len(set(cell_ids)) or any(
            not _valid_cell_id(cell_id) for cell_id in cell_ids
        ):
            raise ControllerStateError("founder cell IDs are invalid")
        state[self.state_key] = {
            "targets": {
                str(cell_id): rng.uniform(self.minimum, self.maximum) for cell_id in cell_ids
            }
        }


@dataclass(frozen=True, slots=True)
class BirthConditionedDivision(_DivisionTargets):
    """Draw a daughter-specific added pole-to-pole length at birth.

    At reference_birth the mean increment is mean_added. Away from that size
    the conditional mean changes by slope times the birth-length difference.
    A positive, mean-preserving lognormal multiplier supplies residual variation.
    At fixed radius the increment in pole length also equals the increment in
    centerline length. Targets use centerline units for native geometry checks.
    """

    mean_added: float
    reference_birth: float
    slope: float = 0.0
    residual_cv: float = 0.0
    jitter_z: bool | None = None
    state_key: str = "birth_conditioned_division"

    def __post_init__(self) -> None:
        if not math.isfinite(self.mean_added) or self.mean_added <= 0:
            raise ValueError("mean added length must be finite and positive")
        if not math.isfinite(self.reference_birth) or self.reference_birth <= 0:
            raise ValueError("reference birth length must be finite and positive")
        if not math.isfinite(self.slope):
            raise ValueError("division slope must be finite")
        if not math.isfinite(self.residual_cv) or self.residual_cv < 0:
            raise ValueError("residual coefficient of variation must be finite and non-negative")
        self._validate_options()

    def initialize(
        self,
        simulation: Simulation,
        state: dict[str, JSONValue],
        rng: random.Random,
        cell_ids: tuple[int, ...],
    ) -> None:
        """Treat existing native cells as newborns and sample their first targets."""
        if self.state_key in state:
            raise ControllerStateError(f"controller state already contains {self.state_key!r}")
        if len(cell_ids) != len(set(cell_ids)) or any(not _valid_cell_id(i) for i in cell_ids):
            raise ControllerStateError("founder cell IDs are invalid")
        cells = [simulation.cell(i) for i in cell_ids]
        state[self.state_key] = {
            "targets": {str(c.id): self._sample_target(rng, c.length, c.radius) for c in cells}
        }

    def _sample_target(self, rng: random.Random, length: float, radius: float) -> float:
        birth = length + 2.0 * radius
        mean = self.mean_added + self.slope * (birth - self.reference_birth)
        if mean <= 0.0 or not math.isfinite(mean):
            raise ValueError("conditional mean added length is outside the model domain")
        if self.residual_cv:
            # hypot avoids overflow when squaring a large finite CV.
            variance = 2.0 * math.log(math.hypot(1.0, self.residual_cv))
            mean *= rng.lognormvariate(-0.5 * variance, math.sqrt(variance))
        target = max(length + mean, 2.0 * radius)
        if not math.isfinite(target) or target > float(np.finfo(np.float32).max):
            raise ValueError("division target exceeds native length range")
        return target
