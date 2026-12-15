"""Adhesive links between the poles of cells and the surfaces they touch."""

from __future__ import annotations

import math
from pathlib import Path
from typing import Any, cast

import microsimulator as ms
import numpy as np
import pytest
from flow_reference import spheroid_drag
from microsimulator import (
    Adhesion,
    BackendFeature,
    BackendKind,
    CellInit,
    ContactDynamicsParameters,
    GridBoundaryKind,
    GridShape,
    Link,
    PlaneConstraintInit,
    SignalGridSpec,
    SignalGridVelocityField,
    Simulation,
    Vec3,
    backend_available,
)

BACKENDS = [pytest.param(backend, id=backend.name.lower()) for backend in BackendKind]


def _simulation(backend: BackendKind) -> Simulation:
    if not backend_available(backend):
        pytest.skip("native backend is not built")
    simulation = Simulation(backend)
    if not simulation.supports(BackendFeature.CONTACT_DYNAMICS):
        pytest.skip("backend does not implement contact dynamics")
    return simulation


def _uniform_flow(backend: BackendKind, speed: float) -> Simulation:
    """Fluid that moves along x at `speed` everywhere."""
    simulation = _simulation(backend)
    sites = 9
    shape = GridShape()
    shape.x, shape.y, shape.z = sites, 1, 1
    grid = SignalGridSpec()
    grid.signal_count = 1
    grid.shape = shape
    grid.spacing = Vec3(1.0, 1.0, 1.0)
    grid.diffusion = [0.0]
    grid.advection = [Vec3()]
    grid.x_lower.kind = GridBoundaryKind.FIXED
    grid.x_lower.values = [0.0]
    grid.x_upper.kind = GridBoundaryKind.FIXED
    grid.x_upper.values = [0.0]
    velocity = SignalGridVelocityField()
    velocity.x_faces = [speed] * (sites + 1)
    velocity.y_faces = [0.0] * (2 * sites)
    velocity.z_faces = [0.0] * (2 * sites)
    grid.velocity_field = velocity
    simulation.configure_signal_grid(grid)
    return simulation


def _rod(direction: Vec3 | None = None) -> CellInit:
    cell = CellInit()
    cell.position = Vec3(2.0, 0.0, 0.0)
    cell.direction = direction if direction is not None else Vec3(1.0, 0.0, 0.0)
    cell.length, cell.radius, cell.growth_rate = 1.0, 0.25, 0.0
    return cell


def _tether(cell: int, pole: int, point: Vec3, count: int = 1) -> Link:
    link = Link()
    link.cell, link.pole, link.point, link.count = cell, pole, point, count
    return link


def _parameters(**adhesion: float) -> ContactDynamicsParameters:
    parameters = ContactDynamicsParameters()
    held = Adhesion()
    for name, value in adhesion.items():
        setattr(held, name, value)
    parameters.adhesion = held
    return parameters


@pytest.mark.parametrize("backend", BACKENDS)
def test_link_strength_is_independent_of_direction(backend: BackendKind) -> None:
    for degrees in (0, 17, 30, 45, 90, 130):
        sim = _simulation(backend)
        angle = math.radians(degrees)
        x, y = math.cos(angle), math.sin(angle)
        rod = _rod(Vec3(x, y, 0))
        rod.position, rod.length, rod.radius, rod.fixed = Vec3(), 2.0, 0.5, True
        cid = sim.add_cell(rod)
        sim.set_links([_tether(cid, 1, Vec3(2 * x, 2 * y, 0))])
        result = sim.step(0.1, _parameters(stiffness=2, strength=1))
        assert math.isclose(result.link_tensions[0], 1.0, abs_tol=2e-6)
        assert not sim.links()


@pytest.mark.parametrize("backend", BACKENDS)
@pytest.mark.parametrize(("stiffness", "strength"), [(100.0, 0.01), (1e4, 1.0)])
def test_short_breaking_extension_still_resolves_link_force(
    backend: BackendKind, stiffness: float, strength: float
) -> None:
    # Even the full breaking extension is below the default solver tolerance.
    # Pull transversely so the load cannot change the fixed rod's length.
    for fraction in (0.5, 0.99, 1.01, 1e4):
        sim = _simulation(backend)
        rod = _rod()
        rod.position, rod.length, rod.radius, rod.fixed = Vec3(), 2.0, 0.5, True
        cid = sim.add_cell(rod)
        stretch = fraction * strength / stiffness
        sim.set_links([_tether(cid, 1, Vec3(1.0, 0.6 * stretch, 0.8 * stretch))])
        result = sim.step(0.1, _parameters(stiffness=stiffness, strength=strength))
        expected = min(fraction, 1.0) * strength
        assert math.isclose(result.link_tensions[0], expected, rel_tol=2e-5)
        assert bool(sim.links()) == (fraction < 1.0)


@pytest.mark.parametrize("backend", BACKENDS)
@pytest.mark.parametrize(("stretch", "speed"), [(0.12, 0.0), (0.0, 0.1)])
def test_stiff_link_on_moving_rod_resolves_in_one_step(
    backend: BackendKind, stretch: float, speed: float
) -> None:
    sim = _uniform_flow(backend, speed)
    cid = sim.add_cell(_rod())
    sim.set_links([_tether(cid, -1, Vec3(1.5 - stretch, 0, 0))])
    dt, stiffness = 0.1, 1e6
    params = _parameters(stiffness=stiffness, strength=0.01)
    drag = spheroid_drag(0.75, 0.25, params.viscosity)[0]
    # The extension and drift are shared by spring stretch and motion against drag.
    expected = (stretch + dt * speed) / (1.0 / stiffness + dt / drag)
    result = sim.step(dt, params)
    assert result.report.substeps == 1
    assert math.isclose(result.link_tensions[0], expected, rel_tol=1e-4)
    assert len(sim.links()) == 1


@pytest.mark.parametrize("backend", BACKENDS)
def test_equal_pulls_in_one_direction_cancel_in_the_axial_load(backend: BackendKind) -> None:
    sim = _simulation(backend)
    rod = _rod()
    rod.position, rod.length, rod.radius, rod.fixed = Vec3(), 2.0, 0.5, True
    cid = sim.add_cell(rod)
    # The same rightward force compresses one end and stretches the other.
    sim.set_links([_tether(cid, pole, Vec3(pole + 0.25, 0, 0)) for pole in (-1, 1)])
    result = sim.step(0.1, _parameters(stiffness=2, strength=10))
    assert len(result.link_tensions) == 2
    assert all(math.isclose(force, 0.5, abs_tol=1e-6) for force in result.link_tensions)
    assert math.isclose(result.axial_loads[0], 0.0, abs_tol=1e-6)


@pytest.mark.parametrize("backend", BACKENDS)
def test_both_poles_resist_elongation(backend: BackendKind) -> None:
    for dt in (0.1, 0.05, 0.025):
        sim = _simulation(backend)
        rod = _rod()
        rod.position, rod.length, rod.radius, rod.growth_rate = Vec3(), 2.0, 0.5, 0.1
        cid = sim.add_cell(rod)
        sim.set_links([_tether(cid, pole, Vec3(pole, 0, 0)) for pole in (-1, 1)])
        params = _parameters(stiffness=100, strength=1000)
        params.axial_stiffness = 100
        response = params.growth
        response.law, response.stall_load = ms.GrowthLoadLaw.LINEAR, 5
        params.growth = response
        result = sim.step(dt, params)
        assert result.report.substeps == 1
        # Two spring extensions equal the growth under load minus compression.
        expected = 0.2 * dt / (2 / 100 + 0.2 * dt / 5 + 2 / 100)
        np.testing.assert_allclose(result.axial_loads, [expected], atol=5e-5)
        np.testing.assert_allclose(result.link_tensions, [expected, expected], atol=5e-5)
        sim.set_cell_attributes(cid, 0, 0)
        stopped = sim.step(dt, params)
        assert math.isclose(sum(stopped.link_tensions) / 2, stopped.axial_loads[0], abs_tol=1e-5)


@pytest.mark.parametrize("backend", BACKENDS)
def test_link_force_triples_across_solver_chunks(backend: BackendKind) -> None:
    sim = _simulation(backend)
    links: list[Link] = []
    for i in range(1025):
        rod = _rod(Vec3(0.6, 0.8, 0))
        rod.length, rod.radius, rod.growth_rate, rod.fixed = 2.0, 0.5, 1.0, True
        y, z = 5 * (i % 32), 5 * (i // 32)
        rod.position = Vec3(0, y, z)
        cid = sim.add_cell(rod)
        for pole in (-1, 1):
            links.append(_tether(cid, pole, Vec3(0.6 * pole, y + 0.8 * pole, z)))
    sim.set_links(links)
    result = sim.step(0.1, _parameters(stiffness=20, strength=1))
    np.testing.assert_allclose(result.link_tensions, np.ones(len(links)), atol=2e-6)
    assert not sim.links()


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_link_holds_a_cell_against_a_flow(backend: BackendKind) -> None:
    simulation = _uniform_flow(backend, 0.5)
    cell = simulation.add_cell(_rod())
    # The upstream pole is tied to where its end is.
    simulation.set_links([_tether(cell, -1, Vec3(1.5, 0.0, 0.0))])
    parameters = _parameters(strength=1.0, stiffness=0.01)
    drag = spheroid_drag(0.75, 0.25, parameters.viscosity)[0] * 0.5
    for _ in range(3):
        simulation.step(1.0, parameters)
    result = simulation.step(1.0, parameters)
    held = simulation.cell(cell)
    # The link carries the drag of the whole flow, stretched by that force
    # over its stiffness, and the cell stands still.
    assert math.isclose(result.link_tensions[0], drag, rel_tol=1e-3)
    assert math.isclose(held.position.x - 2.0, drag / 0.01, rel_tol=1e-2)
    assert abs(result.center_velocities[held.slot].x) < 1e-4
    assert math.isclose(result.hydrodynamic_forces[held.slot].x, drag, rel_tol=1e-3)
    assert [link.count for link in simulation.links()] == [1]
    assert math.isclose(simulation.links()[0].tension, drag, rel_tol=1e-3)


@pytest.mark.parametrize("backend", BACKENDS)
def test_links_share_a_load_and_give_way_at_their_strength(backend: BackendKind) -> None:
    drag = spheroid_drag(0.75, 0.25, ContactDynamicsParameters().viscosity)[0] * 0.5
    # Three links that each carry 0.4 of the drag hold it together. Two do not.
    for count, holds in ((3, True), (2, False)):
        simulation = _uniform_flow(backend, 0.5)
        cell = simulation.add_cell(_rod())
        simulation.set_links([_tether(cell, -1, Vec3(1.5, 0.0, 0.0), count)])
        parameters = _parameters(strength=0.4 * drag, stiffness=0.01)
        result = simulation.step(1.0, parameters)
        if holds:
            assert [link.count for link in simulation.links()] == [3]
            assert result.link_tensions[0] < 1.2 * drag
        else:
            # A group pulled as hard as it can carry pulls no harder, so the
            # cell moves at what is left of the flow's drag, and the group
            # lets go.
            slot = simulation.cell(cell).slot
            assert math.isclose(result.link_tensions[0], 0.8 * drag, rel_tol=1e-4)
            assert math.isclose(result.center_velocities[slot].x, 0.1, rel_tol=1e-3)
            assert simulation.links() == []


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_cell_tied_by_one_pole_swings_into_line_with_the_flow(backend: BackendKind) -> None:
    simulation = _uniform_flow(backend, 0.5)
    cell = simulation.add_cell(_rod(Vec3(0.0, 1.0, 0.0)))
    simulation.set_links([_tether(cell, -1, Vec3(2.0, -0.5, 0.0))])
    parameters = _parameters(strength=1.0, stiffness=1.0)
    for _ in range(40):
        simulation.step(1.0, parameters)
    held = simulation.cell(cell)
    # The links hold a point and carry no torque, so the cell trails
    # downstream of its pole.
    assert held.direction.x > 0.999
    assert math.isclose(held.position.x, 2.5, abs_tol=1e-2)
    assert abs(held.position.y + 0.5) < 1e-2


def _on_a_floor(backend: BackendKind, cells: int) -> Simulation:
    """Rods of radius 0.25 lying apart on a floor at z = -0.25."""
    simulation = _simulation(backend)
    floor = PlaneConstraintInit()
    floor.point = Vec3(0.0, 0.0, -0.25)
    floor.inward_normal = Vec3(0.0, 0.0, 1.0)
    simulation.add_plane_constraint(floor)
    for index in range(cells):
        rod = _rod()
        rod.position = Vec3(3.0 * (index % 16), 3.0 * (index // 16), 0.0)
        simulation.add_cell(rod)
    return simulation


@pytest.mark.parametrize("backend", BACKENDS)
def test_poles_within_reach_of_a_wall_bind_and_let_go_at_their_rates(
    backend: BackendKind,
) -> None:
    cells = 256
    simulation = _on_a_floor(backend, cells)
    # Every site of every pole binds within one step of a fast rate.
    binding = _parameters(strength=1.0, binding_rate=1.0e6, sites=4, seed=7)
    simulation.step(0.1, binding)
    links = simulation.links()
    assert len(links) == 2 * cells
    assert all(link.count == 4 for link in links)
    for link in links:
        # A group holds the end of its pole where it is, so binding exerts no
        # force.
        end = simulation.cell(link.cell).position.x + 0.5 * link.pole
        assert math.isclose(link.point.x, end, abs_tol=1e-5)
        assert math.isclose(link.point.z, 0.0, abs_tol=1e-5)

    # Links that carry no force let go at the unbinding rate.
    releasing = _parameters(strength=1.0, unbinding_rate=2.0, sites=4, seed=7)
    simulation.step(0.25, releasing)
    remaining = sum(link.count for link in simulation.links())
    expected = 8 * cells * math.exp(-2.0 * 0.25)
    assert abs(remaining - expected) < 4.0 * math.sqrt(expected)

    # The same steps from the same seed bind and release the same links.
    again = _on_a_floor(backend, cells)
    again.step(0.1, binding)
    again.step(0.25, releasing)
    assert [(link.cell, link.pole, link.count) for link in again.links()] == [
        (link.cell, link.pole, link.count) for link in simulation.links()
    ]
    other = _on_a_floor(backend, cells)
    other.step(0.1, binding)
    other.step(0.25, _parameters(strength=1.0, unbinding_rate=2.0, sites=4, seed=8))
    assert [link.count for link in other.links()] != [link.count for link in simulation.links()]


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_pole_out_of_reach_does_not_bind(backend: BackendKind) -> None:
    simulation = _on_a_floor(backend, 1)
    # One pole lifted off the floor by more than the reach.
    tilted = _rod(Vec3(math.cos(0.3), 0.0, math.sin(0.3)))
    tilted.position = Vec3(2.0, 6.0, 0.5 * math.sin(0.3))
    lifted = simulation.add_cell(tilted)
    simulation.step(0.1, _parameters(strength=1.0, binding_rate=1.0e6, reach=0.02))
    assert [(link.cell, link.pole) for link in simulation.links() if link.cell == lifted] == [
        (lifted, -1)
    ]


@pytest.mark.parametrize("backend", BACKENDS)
def test_force_on_a_link_hastens_its_release(backend: BackendKind) -> None:
    drag = spheroid_drag(0.75, 0.25, ContactDynamicsParameters().viscosity)[0] * 0.5
    remaining: list[int] = []
    for force_scale in (0.0, 0.1 * drag):
        simulation = _uniform_flow(backend, 0.5)
        cell = simulation.add_cell(_rod())
        simulation.set_links([_tether(cell, -1, Vec3(1.5, 0.0, 0.0))])
        # Without force the link lasts a thousand steps. By Bell's law the
        # drag, ten times the force scale, multiplies its rate of letting go
        # by exp(10), which leaves it less than one step.
        parameters = _parameters(
            strength=1.0, stiffness=0.01, unbinding_rate=1.0e-3, force_scale=force_scale, seed=3
        )
        for _ in range(3):
            simulation.step(1.0, parameters)
        remaining.append(len(simulation.links()))
    assert remaining == [1, 0]


def test_daughters_keep_the_links_of_the_poles_they_inherit() -> None:
    simulation = Simulation()
    rod = _rod()
    rod.length = 4.0
    parent = simulation.add_cell(rod)
    simulation.set_links(
        [_tether(parent, 1, Vec3(4.0, 0.0, 0.0), 3), _tether(parent, -1, Vec3(0.0, 0.0, 0.0), 2)]
    )
    first, second = simulation.divide_equal(parent)
    held = {(link.cell, link.pole): link.count for link in simulation.links()}
    # The poles the division made hold no links.
    assert held == {(first, -1): 2, (second, 1): 3}
    simulation.remove_cell(first)
    assert [(link.cell, link.pole) for link in simulation.links()] == [(second, 1)]

    with pytest.raises(ValueError, match="at most one link group"):
        simulation.set_links([_tether(second, 1, Vec3()), _tether(second, 1, Vec3())])
    with pytest.raises(ValueError, match="not in the world"):
        simulation.set_links([_tether(first, 1, Vec3())])


def _adhering_colony(backend: BackendKind) -> ms.Model:
    """A colony on a floor whose surface the poles of its cells stick to."""
    _simulation(backend)
    floor = PlaneConstraintInit()
    floor.point = Vec3(0.0, 0.0, -0.5)
    floor.inward_normal = Vec3(0.0, 0.0, 1.0)
    adhesion = Adhesion(
        strength=2.0e-3, stiffness=0.05, binding_rate=4.0, unbinding_rate=0.5, sites=3
    )
    strain = (
        ms.Strain("cell")
        .with_radius(0.5)
        .grows(1.0)
        .divides_when(ms.cell.length >= 4.0, ms.Jitter.XY)
    )
    return (
        ms.Model.builder("adhering-colony-test")
        .on(ms.Backend(backend))
        .seed(9)
        .inside(ms.Chamber(planes=[floor]).with_surface(ms.Surface(adhesion=adhesion)))
        .inoculate(strain, [ms.Founder(length=2.0)])
        .mechanics(ms.Mechanics())
        .build()
    )


def _held(model: ms.Model) -> list[tuple[int, int, int]]:
    return [(link.cell, link.pole, link.count) for link in model.simulation.links()]


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_model_binds_links_and_resumes_them_exactly(
    backend: BackendKind, tmp_path: Path
) -> None:
    uninterrupted = _adhering_colony(backend)
    uninterrupted.run(steps=80, dt=0.05)
    links = _held(uninterrupted)
    # Poles bound, and the poles that divisions made bind in their turn.
    assert uninterrupted.cell_count >= 8
    assert 0 < len(links) <= 2 * uninterrupted.cell_count
    assert max(count for _, _, count in links) <= 3

    spec = cast(dict[str, Any], uninterrupted.definition["spec"])
    recorded = spec["environment"]["surface"]["adhesion"]
    assert recorded["bindingRate"] == 4.0 and recorded["sites"] == 3

    split = _adhering_colony(backend)
    midpoint = tmp_path / "midpoint.json"
    split.run(steps=45, dt=0.05, output=midpoint)
    resumed = ms.Model.load(midpoint, ms.Backend(backend))
    assert _held(resumed) == _held(split)
    resumed.run(steps=35, dt=0.05)
    assert _held(resumed) == links
    assert np.array_equal(resumed.positions(), uninterrupted.positions())
    assert np.array_equal(resumed.directions(), uninterrupted.directions())


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_step_of_no_length_leaves_every_link_as_it_is(backend: BackendKind) -> None:
    simulation = _uniform_flow(backend, 0.5)
    cell = simulation.add_cell(_rod())
    simulation.set_links([_tether(cell, -1, Vec3(1.5, 0.0, 0.0))])
    parameters = _parameters(strength=1.0, stiffness=0.01)
    simulation.step(1.0, parameters)
    tension = simulation.links()[0].tension
    assert tension > 0.0
    simulation.step(0.0, parameters)
    assert [(link.count, link.tension) for link in simulation.links()] == [(1, tension)]


@pytest.mark.parametrize("backend", BACKENDS)
def test_links_of_no_strength_neither_hold_a_cell_nor_rub_it(backend: BackendKind) -> None:
    def pushed(linked: bool) -> float:
        simulation = _simulation(backend)
        cell = simulation.add_cell(_rod())
        # A neighbor that overlaps the rod pushes it along x.
        neighbor = _rod()
        neighbor.position = Vec3(3.2, 0.0, 0.0)
        simulation.add_cell(neighbor)
        if linked:
            simulation.set_links([_tether(cell, -1, Vec3(1.0, 0.0, 0.0))])
        parameters = ContactDynamicsParameters()
        parameters.surface_friction = 1.0e3
        for _ in range(3):
            simulation.step(0.01, parameters)
        return float(simulation.cell(cell).position.x)

    free = pushed(False)
    assert free < 2.0 - 1.0e-3
    assert pushed(True) == free


def _tethered_on_a_floor(
    backend: BackendKind, speed: float, strength: float
) -> tuple[ms.Model, float]:
    """A rod on the floor of a channel, its upstream pole tied to the floor by one link.

    Returns the model after the flow has pulled the link taut, and the wall
    shear the solved flow exerts on the floor far from the rod.
    """
    _simulation(backend)
    width, length, height = 12.0, 40.0, 4.0
    environment = (
        ms.Environment(
            ms.Layout(
                boxes=[((0.0, 0.0, 0.0), (width, length, height))],
                size=(width, length),
                ports=[
                    ms.LayoutPort(ms.GridFace.Y_LOWER, 0.0, width, speed=speed),
                    ms.LayoutPort(ms.GridFace.Y_UPPER, 0.0, width),
                ],
                resolved_flow=True,
            )
        )
        .carrying(ms.Signal("dye"))
        .resolved_at((1.0, 1.0, 1.0))
        .with_surface(ms.Surface(adhesion=Adhesion(strength=strength, stiffness=1.0)))
    )
    model = (
        ms.Model.builder("tethered")
        .on(ms.Backend(backend))
        .inside(environment)
        .inoculate(
            ms.Strain("cell").with_radius(0.4),
            [ms.Founder(position=(6.0, 10.0, 0.4), length=1.2, direction=(0.0, 1.0, 0.0))],
        )
        .mechanics(ms.Mechanics())
        .time_unit("s")
        .build()
    )
    model.simulation.set_links([_tether(int(model.ids()[0]), -1, Vec3(6.0, 9.4, 0.4))])
    model.run(steps=40, dt=0.02)
    checkpoint = model.simulation._checkpoint()
    assert checkpoint.signal_grid is not None
    spec = checkpoint.signal_grid.spec
    shear = np.asarray(model.simulation.wall_shear_stress(spec, 1.0e-3)).reshape(
        spec.shape.x, spec.shape.y, spec.shape.z
    )
    return model, float(shear[3, 30, 1])


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_cell_on_a_channel_floor_lets_go_once_the_wall_shear_overcomes_its_link(
    backend: BackendKind,
) -> None:
    # A link too strong to break carries what the solved flow pulls with,
    # which rises in proportion to the shear on the floor.
    unbreakable = 1.0e6
    slow, slow_shear = _tethered_on_a_floor(backend, 50.0, unbreakable)
    fast, fast_shear = _tethered_on_a_floor(backend, 100.0, unbreakable)
    slow_tension = slow.simulation.links()[0].tension
    fast_tension = fast.simulation.links()[0].tension
    assert slow_tension > 0.0
    # Between plates 4 apart the wall bears 6 viscosity u / H, in pascals.
    assert math.isclose(fast_shear, 6.0 * 1.0e-3 * 100.0 / 4.0, rel_tol=0.05)
    assert math.isclose(fast_shear, 2.0 * slow_shear, rel_tol=1.0e-3)
    assert math.isclose(fast_tension, 2.0 * slow_tension, rel_tol=1.0e-3)

    # A link that bears the pull of a shear between the two holds at the
    # lesser and gives way at the greater, and the flow then carries the cell
    # down the channel.
    strength = 1.5 * slow_tension
    held, _ = _tethered_on_a_floor(backend, 50.0, strength)
    assert len(held.simulation.links()) == 1
    assert np.allclose(held.positions()[0], slow.positions()[0], atol=1.0e-4)
    released, _ = _tethered_on_a_floor(backend, 100.0, strength)
    assert released.simulation.links() == []
    assert released.positions()[0][1] > fast.positions()[0][1] + 10.0


def test_a_pole_holds_a_bounded_number_of_links() -> None:
    simulation = Simulation()
    simulation.add_cell(_rod())
    with pytest.raises(ValueError, match="at most 65535"):
        simulation.step(0.1, _parameters(strength=1.0, sites=65536))


def test_adhesion_is_validated() -> None:
    with pytest.raises(ValueError, match="stiffness must be finite and positive"):
        ms.Chamber().with_surface(ms.Surface(adhesion=Adhesion(strength=1.0, stiffness=0.0)))
    with pytest.raises(ValueError, match="must be finite and not negative"):
        ms.Chamber().with_surface(ms.Surface(adhesion=Adhesion(strength=-1.0)))


@pytest.mark.parametrize("backend", BACKENDS)
def test_new_links_bind_at_rest_at_a_stretched_pole(backend: BackendKind) -> None:
    sim = _simulation(backend)
    sim.add_plane_constraint(PlaneConstraintInit(inward_normal=(0, 0, 1), point=(0, 0, -0.25)))
    rod = _rod()
    rod.fixed = True
    cell = sim.add_cell(rod)
    # The positive pole is at x = 2.5. Its first link is stretched by 0.25.
    sim.set_links([_tether(cell, 1, Vec3(2.75, 0, 0))])
    params = _parameters(sites=4, strength=10, stiffness=2, binding_rate=1000)
    first = sim.step(0.1, params)
    assert math.isclose(first.link_tensions[0], 0.5, abs_tol=1e-6)
    group = next(link for link in sim.links() if link.pole == 1)
    assert group.count == 4
    assert math.isclose(group.point.x, (2.75 + 3 * 2.5) / 4, abs_tol=1e-6)
    sim.step(0.1, params)
    held = next(link for link in sim.links() if link.pole == 1)
    assert math.isclose(held.tension, first.link_tensions[0], abs_tol=1e-6)
