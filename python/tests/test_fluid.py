"""The fluid a device carries, and the pressures its viscosity gives a flow."""

from __future__ import annotations

import math
from itertools import pairwise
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
    model = _channel(fluid=glycerol, time_unit="s", resolved=True)
    spec = cast(dict[str, Any], model.definition)["spec"]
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


_WATER = ms.Fluid(viscosity=1.0e-3, density=1000.0)
# The time momentum takes to cross a gap of four micrometers of water.
_STEP = 2.0e-7


def _started(fluid: ms.Fluid) -> ms.Model:
    """The channel at rest, with a pressure of ten pascals put across it after the first step."""
    inlet = ms.LayoutPort(
        ms.GridFace.Y_LOWER, 0.0, 20.0, pressure=0.0, schedule=ms.PortSchedule([_STEP], [10.0])
    )
    environment = (
        ms.Environment(
            ms.Layout(
                boxes=[((0.0, 0.0, 0.0), (20.0, _LENGTH, _HEIGHT))],
                size=(20.0, _LENGTH),
                ports=[inlet, ms.LayoutPort(ms.GridFace.Y_UPPER, 0.0, 20.0)],
                resolved_flow=True,
            )
        )
        .carrying(ms.Signal("dye"))
        .with_fluid(fluid)
        .resolved_at((2.0, 2.0, 1.0))
    )
    builder = ms.Model.builder("started").inside(environment).without_mechanics()
    return builder.time_unit("s").build()


def _speeds(model: ms.Model, steps: int) -> list[float]:
    speeds: list[float] = []
    for _ in range(steps):
        model.step(_STEP)
        ports = model.last_step.ports
        speeds.append(float(ports[0].mean_speed) if ports else 0.0)
    return speeds


def test_a_fluid_with_density_takes_time_to_follow_its_ports() -> None:
    light = _speeds(_started(ms.Fluid(viscosity=1.0e-3)), 3)
    # Without density the flow is that of the pressure the moment it is held.
    assert light[0] == 0.0
    assert light[1] > 0.0
    assert math.isclose(light[2], light[1], rel_tol=1.0e-5)
    dense = _speeds(_started(_WATER), 60)
    assert dense[0] == 0.0
    assert 0.0 < dense[1] < 0.5 * light[1]
    assert all(later >= earlier for earlier, later in pairwise(dense[1:]))
    assert math.isclose(dense[-1], light[1], rel_tol=2.0e-3)


def test_a_fluid_with_density_resumes_where_it_was(tmp_path: Any) -> None:
    whole = _started(_WATER)
    _speeds(whole, 12)
    parted = _started(_WATER)
    _speeds(parted, 5)
    archive = tmp_path / "started.json"
    parted.save(archive)
    resumed = ms.Model.load(archive)
    assert [port.mean_speed for port in resumed.last_step.ports] == []
    _speeds(resumed, 7)
    left = whole.simulation._checkpoint().signal_grid  # pyright: ignore[reportPrivateUsage]
    right = resumed.simulation._checkpoint().signal_grid  # pyright: ignore[reportPrivateUsage]
    assert left is not None and right is not None
    assert left.spec.velocity_field is not None and right.spec.velocity_field is not None
    assert left.spec.velocity_field.y_faces == right.spec.velocity_field.y_faces
    assert [port.pressure for port in whole.last_step.ports] == [
        port.pressure for port in resumed.last_step.ports
    ]


def test_a_fluid_with_density_needs_ports_and_resolved_flow() -> None:
    with pytest.raises(ms.ModelError, match="needs a layout with ports and resolved flow"):
        _channel(fluid=_WATER, time_unit="s")
    assert _channel(fluid=_WATER, time_unit="s", resolved=True).last_step.ports == []


def _water_channel(inlet: ms.LayoutPort, *reservoirs: ms.Reservoir) -> ms.Model:
    """A resolved channel of water, which has inertia, between an inlet and an open outlet."""
    dye = ms.Signal("dye")
    environment = (
        ms.Environment(
            ms.Layout(
                boxes=[((0.0, 0.0, 0.0), (20.0, _LENGTH, _HEIGHT))],
                size=(20.0, _LENGTH),
                ports=[inlet, ms.LayoutPort(ms.GridFace.Y_UPPER, 0.0, 20.0)],
                resolved_flow=True,
            )
        )
        .carrying(dye)
        .with_fluid(ms.Fluid(viscosity=1.0e-3, density=1000.0))
        .resolved_at(_SPACING)
    )
    for reservoir in reservoirs:
        environment = environment.with_reservoir(reservoir)
    return (
        ms.Model.builder("water").inside(environment).time_unit("s").without_mechanics().build()
    )


def _peak_speed(model: ms.Model) -> float:
    checkpoint = model.simulation._checkpoint()
    assert checkpoint.signal_grid is not None
    field = checkpoint.signal_grid.spec.velocity_field
    return 0.0 if field is None else float(np.max(np.abs(field.y_faces)))


def test_a_fluid_with_inertia_starts_in_the_flow_its_ports_hold() -> None:
    model = _water_channel(ms.LayoutPort(ms.GridFace.Y_LOWER, 0.0, 20.0, pressure=10.0))
    started = _peak_speed(model)
    assert started > 100.0
    # Steps far shorter than the time the fluid takes to change its motion
    # leave it in the flow it started with.
    for _ in range(4):
        model.step(2.0e-7)
        assert math.isclose(_peak_speed(model), started, rel_tol=1.0e-4)


def test_a_step_its_reservoir_refuses_leaves_a_fluid_with_inertia_as_it_was() -> None:
    step = 2.0e-7
    # A reservoir that feeds the inlet and takes nothing back cannot make up
    # what the inlet draws once its pressure rises.
    inlet = ms.LayoutPort(
        ms.GridFace.Y_LOWER,
        0.0,
        20.0,
        pressure=0.0,
        schedule=ms.PortSchedule([step], [10.0]),
        reservoir="tank",
    )
    model = _water_channel(inlet, ms.Reservoir("tank", 1.0e9))
    model.step(step)
    for _ in range(3):
        with pytest.raises(ValueError, match="draw more liquid"):
            model.step(step)
        assert (model.completed_steps, _peak_speed(model)) == (1, 0.0)
