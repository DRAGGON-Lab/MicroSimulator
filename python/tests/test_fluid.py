"""The fluid a device carries, and the pressures its viscosity gives a flow."""

from __future__ import annotations

import math
from typing import Any, cast

import microsimulator as ms
import numpy as np
import pytest

_LENGTH = 60.0
_HEIGHT = 4.0
_SPEED = 30.0
_SPACING = (2.0, 2.0, 2.0)
# A layout with ports has one site beyond each end of its window, where the
# ports open, so its fluid is two spacings longer than the window.
_DROP = 12.0 * 1.0e-3 * _SPEED * (_LENGTH + 2.0 * _SPACING[1]) / _HEIGHT**2


def _channel(
    *,
    fluid: ms.Fluid | None = None,
    time_unit: str | None = None,
    resolved: bool = False,
    pressure: float | None = None,
    spacing: tuple[float, float, float] | None = None,
) -> ms.Model:
    """A straight channel between two ports that span its whole width."""
    inlet = (
        ms.LayoutPort(ms.GridFace.Y_LOWER, 0.0, 20.0, speed=_SPEED)
        if pressure is None
        else ms.LayoutPort(ms.GridFace.Y_LOWER, 0.0, 20.0, pressure=pressure)
    )
    environment = ms.Environment(
        ms.Layout(
            boxes=[((0.0, 0.0, 0.0), (20.0, _LENGTH, _HEIGHT))],
            size=(20.0, _LENGTH),
            ports=[inlet, ms.LayoutPort(ms.GridFace.Y_UPPER, 0.0, 20.0)],
            resolved_flow=resolved,
        )
    ).carrying(ms.Signal("dye"))
    if fluid is not None:
        environment = environment.with_fluid(fluid)
    if spacing is not None:
        environment = environment.resolved_at(spacing)
    builder = ms.Model.builder("channel").inside(environment).without_mechanics()
    if time_unit is not None:
        builder = builder.time_unit(time_unit)
    return builder.build()


def _inlet_pressure(model: ms.Model) -> float:
    model.step(0.01)
    inlet, outlet = model.last_step.ports
    assert outlet.pressure == 0.0
    assert math.isclose(inlet.mean_speed, _SPEED, rel_tol=1.0e-4)
    return float(inlet.pressure)


def test_a_model_states_its_fluid_and_its_time_unit() -> None:
    spec = cast(dict[str, Any], _channel().definition)["spec"]
    # Water at 20 °C without inertia, and time in minutes.
    assert spec["environment"]["fluid"] == {
        "viscosity": float(np.float32(1.0e-3)),
        "density": 0.0,
    }
    assert spec["units"] == {"length": "um", "time": "min"}

    glycerol = ms.Fluid(viscosity=1.4, density=1260.0)
    assert math.isclose(glycerol.viscosity, 1.4, rel_tol=1.0e-6)
    assert glycerol.density == 1260.0
    spec = cast(dict[str, Any], _channel(fluid=glycerol, time_unit="s").definition)["spec"]
    assert spec["environment"]["fluid"] == {
        "viscosity": float(np.float32(1.4)),
        "density": 1260.0,
    }
    assert spec["units"]["time"] == "s"


@pytest.mark.parametrize(
    ("viscosity", "density"), [(0.0, 0.0), (-1.0e-3, 0.0), (float("inf"), 0.0), (1.0e-3, -1.0)]
)
def test_a_fluid_needs_a_positive_viscosity_and_a_density_that_is_not_negative(
    viscosity: float, density: float
) -> None:
    with pytest.raises(ms.ModelError, match="fluid"):
        ms.Environment().with_fluid(ms.Fluid(viscosity=viscosity, density=density))


def test_a_shallow_channel_holds_the_pressure_of_flow_between_parallel_plates() -> None:
    # A gap of height H carrying the mean speed u over a length L drops
    # 12 viscosity u L / H^2. With time in seconds, the speed is in µm/s.
    pressure = _inlet_pressure(_channel(time_unit="s", spacing=_SPACING))
    assert math.isclose(pressure, _DROP, rel_tol=1.0e-4)


def test_pressure_scales_with_viscosity_and_with_the_time_a_speed_is_per() -> None:
    water = _inlet_pressure(_channel(time_unit="s"))
    thick = _inlet_pressure(_channel(fluid=ms.Fluid(viscosity=5.0e-3), time_unit="s"))
    assert math.isclose(thick, 5.0 * water, rel_tol=1.0e-5)
    # The same number of micrometers per minute is a sixtieth of the speed.
    assert math.isclose(_inlet_pressure(_channel(time_unit="min")), water / 60.0, rel_tol=1.0e-5)
    assert math.isclose(_inlet_pressure(_channel(time_unit="h")), water / 3600.0, rel_tol=1.0e-5)


def test_a_pressure_port_draws_the_speed_its_pascals_drive() -> None:
    model = _channel(time_unit="s", pressure=_DROP, spacing=_SPACING)
    model.step(0.01)
    inlet, outlet = model.last_step.ports
    assert math.isclose(inlet.pressure, _DROP, rel_tol=1.0e-6)
    assert math.isclose(inlet.mean_speed, _SPEED, rel_tol=1.0e-4)
    assert math.isclose(outlet.mean_speed, -_SPEED, rel_tol=1.0e-4)


def test_the_resolved_solver_adds_the_resistance_of_the_side_walls() -> None:
    spacing = (1.0, 2.0, 0.5)
    shallow = _inlet_pressure(_channel(time_unit="s", spacing=spacing))
    resolved = _inlet_pressure(_channel(time_unit="s", resolved=True, spacing=spacing))
    # The channel is five times as wide as it is high. Its side walls raise
    # the resistance of a rectangular duct by 1 / (1 - 0.63 H / W), about a
    # seventh, over that of its floor and roof alone.
    assert 1.08 * shallow < resolved < 1.2 * shallow
