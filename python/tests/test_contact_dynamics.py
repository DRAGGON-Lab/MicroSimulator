from __future__ import annotations

import json
import math
import random
from pathlib import Path
from typing import Any, cast

import microsimulator as ms
import numpy as np
import pytest
from engine import (
    CellInit,
    ContactDynamicsParameters,
    GridBoundaryKind,
    GridShape,
    RateInstruction,
    RateOp,
    RatePlan,
    SignalGridSpec,
    SignalGridVelocityField,
    Simulation,
    load_simulation,
    save_checkpoint,
    simulation_of,
)
from flow_reference import spheroid_drag
from microsimulator import (
    Backend,
    BackendKind,
    BoxConstraintInit,
    Chamber,
    ConstraintRegion,
    Founder,
    GrowthLoadLaw,
    GrowthLoadResponse,
    Jitter,
    Mechanics,
    Model,
    ModelBuilder,
    PlaneConstraintInit,
    Strain,
    Vec3,
    backend_available,
    exponential_load,
    linear_load,
)

BACKENDS = [pytest.param(backend, id=backend.name.lower()) for backend in BackendKind]


# What a floor and a roof that squeeze a cell by SQUEEZE each rub it with, per
# unit speed and per unit of its length, and the surface friction that gives
# it: each plate presses on each end of the cell with the default wall
# stiffness times the squeeze, and each end rubs half the cell's length.
SURFACE_FRICTION = 1.0
SQUEEZE = 0.005
PLATE_FRICTION = SURFACE_FRICTION / (2.0 * ContactDynamicsParameters().wall_stiffness * SQUEEZE)


def _surface_parameters() -> ContactDynamicsParameters:
    """Cells squeezed between plates, whose friction is what resists them."""
    parameters = ContactDynamicsParameters()
    parameters.surface_friction = PLATE_FRICTION
    return parameters


def _plates(radius: float) -> list[PlaneConstraintInit]:
    """A floor and a roof that squeeze cells of `radius` centered on z = 0."""
    plates: list[PlaneConstraintInit] = []
    for sign in (-1.0, 1.0):
        plate = PlaneConstraintInit()
        plate.point = Vec3(0.0, 0.0, sign * (radius - SQUEEZE))
        plate.inward_normal = Vec3(0.0, 0.0, -sign)
        plates.append(plate)
    return plates


def _squeeze(simulation: Simulation, radius: float = 0.5) -> None:
    for plate in _plates(radius):
        simulation.add_plane_constraint(plate)


def _simulation(backend: BackendKind, **arguments: int) -> Simulation:
    if not backend_available(backend):
        pytest.skip("native backend is not built")
    simulation = Simulation(backend, **arguments)
    return simulation


def _between_walls(simulation: Simulation, half_width: float) -> None:
    for sign in (-1.0, 1.0):
        wall = PlaneConstraintInit()
        wall.point = Vec3(sign * half_width, 0.0, 0.0)
        wall.inward_normal = Vec3(-sign, 0.0, 0.0)
        simulation.add_plane_constraint(wall)


def _stalling(stall_load: float) -> ContactDynamicsParameters:
    parameters = _surface_parameters()
    # Nothing softer than the walls holds a cell squeezed between two of them,
    # so the wall stiffness sets how finely its load is resolved. The plates
    # press half as hard at half the stiffness.
    parameters.wall_stiffness = parameters.contact_stiffness
    parameters.surface_friction = 2.0 * PLATE_FRICTION
    growth = parameters.growth
    growth.law = GrowthLoadLaw.LINEAR
    growth.stall_load = stall_load
    parameters.growth = growth
    return parameters


def _biomass_volume(length: float, radius: float) -> float:
    """The volume a cell's species are diluted in, which division conserves."""

    return math.pi * radius * radius * (length + 2.0 * radius)


def _uptake_plan(growth_yield: float) -> RatePlan:
    """One inert species, and one signal taken up as the cell's volume grows."""

    def instruction(
        operation: RateOp, first: int = 0, second: int = 0, value: float = 0.0
    ) -> RateInstruction:
        result = RateInstruction()
        result.operation, result.first, result.second, result.value = (
            operation,
            first,
            second,
            value,
        )
        return result

    return RatePlan(
        1,
        1,
        [
            instruction(RateOp.CONSTANT),
            instruction(RateOp.CELL_VOLUME_CHANGE_RATE),
            instruction(RateOp.CONSTANT, value=-growth_yield),
            instruction(RateOp.DIVIDE, 1, 2),
        ],
        [0],
        [3],
    )


def _colony_strain(division_length: float, radius: float) -> Strain:
    """Cells that divide at one length, each daughter turned a little in the plane."""

    return (
        Strain("cell")
        .with_radius(radius)
        .grows(1.0)
        .divides_when(ms.cell.length >= division_length, Jitter.XY)
    )


def _chamber(backend: BackendKind, friction: float = 1.0, squeeze: float = SQUEEZE) -> Model:
    """One founder in a closed 4 by 4 chamber, whose growth stalls under load.

    The floor and roof squeeze each cell by `squeeze` and rub it with
    `friction` per unit speed and per unit of its length.
    """

    _simulation(backend)
    chamber = BoxConstraintInit()
    chamber.half_extents = Vec3(2.0, 2.0, 0.4 - squeeze)
    chamber.allowed_region = ConstraintRegion.INSIDE
    surface = ms.Surface(friction=friction * PLATE_FRICTION * SQUEEZE / squeeze)
    return (
        Model.builder("contact-dynamics-chamber-test")
        .on(Backend(backend))
        .seed(3)
        .inside(Chamber(boxes=[chamber]).with_surface(surface))
        .inoculate(_colony_strain(2.0, 0.4), [Founder(length=1.0)])
        .mechanics(Mechanics(load=linear_load(2.0)))
        .build()
    )


def _footprint(simulation: Simulation) -> float:
    return sum(
        math.pi * cell.radius**2 + 2.0 * cell.radius * cell.length for cell in simulation.cells()
    )


def _deepest_overlap(simulation: Simulation) -> float:
    contacts = simulation.find_cell_contacts().contacts
    walls = simulation.find_external_contacts().contacts
    return max([0.0, *(-contact.signed_separation for contact in (*contacts, *walls))])


def test_growth_load_response_factor() -> None:
    response = GrowthLoadResponse()
    assert response.factor(50.0) == 1.0
    response.law = GrowthLoadLaw.EXPONENTIAL
    response.sensitivity = 0.5
    assert math.isclose(response.factor(2.0), math.exp(-1.0), rel_tol=1e-6)
    response.law = GrowthLoadLaw.LINEAR
    response.free_load, response.stall_load = 1.0, 3.0
    assert response.factor(1.0) == 1.0
    assert math.isclose(response.factor(2.0), 0.5, rel_tol=1e-6)
    assert response.factor(9.0) == 0.0
    response.stall_load = 0.5
    with pytest.raises(ValueError, match="stall load"):
        response.factor(1.0)


def test_model_mechanics_are_recorded_and_validated() -> None:
    def build(mechanics: Mechanics) -> Model:
        return Model.builder("mechanics").inoculate(Strain("cell")).mechanics(mechanics).build()

    def spec(model: Model) -> dict[str, Any]:
        return cast(dict[str, Any], model.definition["spec"])

    built = spec(
        build(
            Mechanics(
                contact_stiffness=2000.0,
                wall_stiffness=5.0e4,
                load=linear_load(8.0, 1.0),
                overlap_tolerance=0.002,
            )
        )
    )
    # The physical constants are the model's mechanics, and the contact
    # solve's settings are among its numerics.
    recorded = built["mechanics"]
    assert recorded["enabled"] is True
    assert recorded["contactStiffness"] == 2000.0
    assert recorded["wallStiffness"] == 5.0e4
    assert "overlapTolerance" not in recorded
    tolerance = built["numerics"]["contact"]["overlapTolerance"]
    assert isinstance(tolerance, float) and math.isclose(tolerance, 0.002, rel_tol=1e-6)
    assert recorded["load"] == {
        "type": "Linear",
        "sensitivity": 0.0,
        "freeLoad": 1.0,
        "stallLoad": 8.0,
    }
    exponential = spec(build(Mechanics(load=exponential_load(0.5))))["mechanics"]["load"]
    assert (exponential["type"], exponential["sensitivity"]) == ("Exponential", 0.5)
    without = Model.builder("free").inoculate(Strain("cell")).without_mechanics().build()
    assert spec(without)["mechanics"]["enabled"] is False

    with pytest.raises(ValueError, match="stall load"):
        linear_load(2.0, 2.0)
    with pytest.raises(ValueError, match="stiffness must be finite and positive"):
        build(Mechanics(contact_stiffness=0.0))
    with pytest.raises(ValueError, match="a surface needs a finite, non-negative friction"):
        Chamber().with_surface(ms.Surface(friction=-1.0))


@pytest.mark.parametrize("backend", BACKENDS)
def test_unloaded_cells_grow_exactly_as_without_contact(backend: BackendKind) -> None:
    simulation = _simulation(backend)
    reference = Simulation(backend)
    cell = CellInit()
    cell.length = 3.0
    cell.growth_rate = 0.8
    for target in (simulation, reference):
        target.add_cell(cell)
    for dt in (0.0, 0.05, 0.4, 1.0):
        result = simulation.step(dt, _surface_parameters())
        reference.step(dt)
        # Substeps add the same elongation in pieces, to rounding.
        assert math.isclose(simulation.cell(1).length, reference.cell(1).length, rel_tol=1e-6)
        assert simulation.time == reference.time
        assert result.report.max_rows == 0
        assert result.axial_loads == [0.0]


def _closed_voxel(sim: Simulation) -> SignalGridSpec:
    spec = SignalGridSpec()
    shape = GridShape()
    shape.x = shape.y = shape.z = 1
    spec.shape, spec.origin, spec.spacing = shape, Vec3(-2, -2, -2), Vec3(4, 4, 4)
    spec.signal_count, spec.diffusion = 1, [0]
    sim.configure_signal_grid(spec, [10.0])
    sim.set_rate_plan(_uptake_plan(1.0))
    return spec


@pytest.mark.parametrize("backend", BACKENDS)
@pytest.mark.parametrize("release", [False, True])
def test_elastic_deformation_does_not_exchange_or_dilute(
    backend: BackendKind, release: bool
) -> None:
    sim = _simulation(backend, species_count=1)
    _closed_voxel(sim)
    if not release:
        _between_walls(sim, 1.4)
    rod = CellInit()
    rod.length, rod.radius, rod.growth_rate = 2.0, 0.5, 0.0
    rod.species, rod.compression = [1.0], 0.2 if release else 0.0
    cid = sim.add_cell(rod)
    params = ContactDynamicsParameters()
    params.axial_stiffness = 100
    result = sim.step(0.1, params)
    if release:
        assert result.length_increments[0] > 0.1
    else:
        assert result.length_increments[0] < -0.05
    assert result.rest_length_increments == [0.0]
    assert sim.signal_levels[0] == 10.0
    assert sim.cell(cid).species == [1.0]


@pytest.mark.parametrize("backend", BACKENDS)
def test_only_growth_dilutes_during_elastic_release(backend: BackendKind) -> None:
    sim = _simulation(backend, species_count=1)
    rod = CellInit()
    # A thin rod elongates by more than a substep allows in one step.
    rod.length, rod.radius, rod.growth_rate = 2.0, 0.2, 1.0
    rod.species, rod.compression = [1.0], 0.2
    cid = sim.add_cell(rod)
    result = sim.step(0.1, ContactDynamicsParameters())
    assert result.report.substeps > 1
    assert math.isclose(result.length_increments[0], 0.46, abs_tol=1e-6)
    assert math.isclose(result.rest_length_increments[0], 0.26, abs_tol=1e-6)
    assert math.isclose(sim.cell(cid).species[0], 2.6 / 2.86, abs_tol=1e-6)


@pytest.mark.parametrize("backend", BACKENDS)
def test_cell_between_walls_stalls_and_stops_consuming(backend: BackendKind) -> None:
    simulation = _simulation(backend, species_count=1)
    spec = SignalGridSpec()
    shape = GridShape()
    shape.x = shape.y = shape.z = 1
    spec.shape = shape
    spec.origin = Vec3(-4.0, -4.0, -4.0)
    spec.spacing = Vec3(8.0, 8.0, 8.0)
    spec.signal_count, spec.diffusion = 1, [0]
    simulation.configure_signal_grid(spec, [10.0])
    simulation.set_rate_plan(_uptake_plan(0.4))
    _between_walls(simulation, 2.0)
    _squeeze(simulation)
    cell = CellInit()
    cell.length, cell.radius, cell.species = 2.0, 0.5, [1.0]
    cid = simulation.add_cell(cell)
    initial = _biomass_volume(cell.length, cell.radius)

    parameters = _stalling(4.0)
    result = simulation.step(0.0, parameters)
    for _ in range(200):
        result = simulation.step(0.05, parameters)
        current = simulation.cell(cid)
        consumed = (10.0 - simulation.signal_levels[0]) * spec.voxel_volume
        grown = _biomass_volume(current.length + current.compression, current.radius) - initial
        # Uptake is charged for the elongation that happened, not the nominal rate.
        assert math.isclose(0.4 * consumed, grown, abs_tol=2e-4)

    # The walls leave room for a cylinder of length 3.
    filled = simulation.cell(cid)
    assert 3.0 - 2e-3 <= filled.length <= 3.0 + 2e-3
    assert math.isclose(result.axial_loads[0], 4.0, rel_tol=0.05)
    assert result.length_increments[0] == 0.0
    level = simulation.signal_levels[0]
    for _ in range(20):
        simulation.step(0.05, parameters)
    assert simulation.signal_levels[0] == level
    assert math.isclose(simulation.cell(cid).length, filled.length, abs_tol=1e-5)


@pytest.mark.parametrize("backend", BACKENDS)
def test_closed_chamber_fills_and_holds(backend: BackendKind) -> None:
    model = _chamber(backend)
    model.run(steps=300, dt=0.05)
    simulation = simulation_of(model)
    count, footprint = model.cell_count, _footprint(simulation)
    model.run(steps=299, dt=0.05)
    lengths = model.lengths()
    model.step(0.05)

    assert model.cell_count == count
    assert math.isclose(_footprint(simulation), footprint, abs_tol=0.02)
    assert 0.6 < _footprint(simulation) / 16.0 < 1.0
    assert _deepest_overlap(simulation) < 0.01
    assert model.last_step.contacts is not None
    assert float(np.max(model.lengths() - lengths)) < 1e-5
    for held in simulation.cells():
        assert abs(held.position.x) <= 2.0 and abs(held.position.y) <= 2.0
        assert abs(held.position.z) < 1e-3


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_chamber_of_low_friction_fills_at_a_bounded_cost(
    backend: BackendKind,
) -> None:
    # The packing that cells jam into depends on what resists them, so the
    # chamber's fill is held to a range and its solve to a cost.
    # A light squeeze keeps the force the plates press with near the loads
    # that stall growth, which is what binary32 resolves them against.
    model = _chamber(backend, 0.01, squeeze=2.0e-4)
    iterations = halvings = 0
    settled = 0.0
    for _ in range(170):
        model.step(0.05)
        report = model.last_step.contacts
        assert report is not None
        iterations += report.iterations
        halvings += report.halvings
        if model.completed_steps == 150:
            settled = _footprint(simulation_of(model))
    assert _deepest_overlap(simulation_of(model)) < 0.01
    assert 0.7 < _footprint(simulation_of(model)) / 16.0 < 0.9
    assert math.isclose(_footprint(simulation_of(model)), settled, rel_tol=0.01)
    # Few of its 170 steps are shortened.
    assert halvings <= 10
    assert iterations < 1_000_000


@pytest.mark.parametrize("backend", BACKENDS)
def test_unconfined_colony_grows_in_full_without_overlap(backend: BackendKind) -> None:
    _simulation(backend)

    def colony(target: BackendKind) -> ModelBuilder:
        return (
            Model.builder("contact-dynamics-colony-test")
            .on(Backend(target))
            .seed(5)
            .inside(Chamber(planes=_plates(0.5)).with_surface(ms.Surface(friction=PLATE_FRICTION)))
            .inoculate(_colony_strain(4.0, 0.5), [Founder(length=2.0)])
            .mechanics(Mechanics())
            .reserving(512)
        )

    model = colony(backend).build()
    # The same lineage with growth and division alone.
    reference = colony(BackendKind.CPU).without_mechanics().build()
    worst = 0.0
    for _ in range(90):
        reference.step(0.05)
        model.step(0.05)
        report = model.last_step.contacts
        assert report is not None
        worst = max(worst, report.max_overlap)

    assert model.cell_count == reference.cell_count >= 64
    length = float(model.lengths().sum())
    assert math.isclose(length, float(reference.lengths().sum()), rel_tol=1e-4)
    assert worst < 0.01
    positions = model.positions()
    assert np.all(np.abs(positions[:, 2]) < 1e-3)
    # A colony that buckled is far wider than its cells are long, and no
    # longer a single line.
    assert np.ptp(positions[:, 1]) > 4.0
    assert np.ptp(positions[:, 0]) < 0.5 * length


@pytest.mark.parametrize("backend", BACKENDS)
def test_resume_reproduces_the_uninterrupted_trajectory(
    backend: BackendKind, tmp_path: Path
) -> None:
    uninterrupted = _chamber(backend)
    uninterrupted.run(steps=120, dt=0.05)

    split = _chamber(backend)
    midpoint = tmp_path / "midpoint.json"
    split.run(steps=70, dt=0.05, output=midpoint)
    resumed = Model.load(midpoint, Backend(backend))
    resumed.run(steps=50, dt=0.05)

    assert resumed.completed_steps == uninterrupted.completed_steps == 120
    assert resumed.cell_count == uninterrupted.cell_count > 4
    assert np.array_equal(resumed.ids(), uninterrupted.ids())
    assert np.array_equal(resumed.lengths(), uninterrupted.lengths())
    assert np.array_equal(resumed.positions(), uninterrupted.positions())
    assert np.array_equal(resumed.directions(), uninterrupted.directions())


@pytest.mark.parametrize("backend", BACKENDS)
def test_free_colony_matches_the_continuum_pressure_profile(backend: BackendKind) -> None:
    """A colony growing without load response against its drag on the substrate.

    Treating the colony as an incompressible fluid that grows at the areal
    rate g and is dragged at zeta per unit area gives the radial pressure
    p(r) = zeta * g * (R^2 - r^2) / 4. Drag per unit cell length becomes
    zeta = drag * packing / diameter per unit area, and the axial load on a
    cell is the pressure across its diameter.
    """

    simulation = _simulation(backend, reserved_capacity=2048)
    _squeeze(simulation)
    founder = CellInit()
    founder.length = 2.0
    simulation.add_cell(founder)
    rng = random.Random(1)
    thresholds: dict[int, float] = {}
    parameters = _surface_parameters()
    areas: list[float] = []
    step_length = 0.05
    result = simulation.step(0.0, parameters)
    for _ in range(140):
        for cell in simulation.cells():
            threshold = thresholds.setdefault(cell.id, 4.0 * (1.0 + 0.2 * (rng.random() - 0.5)))
            if cell.length < threshold:
                continue
            for daughter_id in simulation.divide(cell.id):
                daughter = simulation.cell(daughter_id)
                angle = rng.gauss(0.0, 0.02)
                x, y = daughter.direction.x, daughter.direction.y
                simulation.set_cell_geometry(
                    daughter_id,
                    daughter.position,
                    Vec3(
                        x * math.cos(angle) - y * math.sin(angle),
                        x * math.sin(angle) + y * math.cos(angle),
                        0.0,
                    ),
                    daughter.length,
                )
        result = simulation.step(step_length, parameters)
        areas.append(_footprint(simulation))

    cells = simulation.cells()
    assert len(cells) > 800
    center_x = sum(cell.position.x for cell in cells) / len(cells)
    center_y = sum(cell.position.y for cell in cells) / len(cells)
    radii = [math.hypot(cell.position.x - center_x, cell.position.y - center_y) for cell in cells]
    colony_radius = sorted(radii)[int(0.98 * len(radii))]
    packing = areas[-1] / (math.pi * colony_radius**2)
    areal_rate = math.log(areas[-1] / areas[-21]) / (20 * step_length)
    # Rigid cells pack to a little under a full layer. The seed moves the packing
    # by about 0.03 around 0.84.
    assert 0.75 < packing < 1.0

    bin_count = 6
    bins: list[list[float]] = [[] for _ in range(bin_count)]
    for radius, cell in zip(radii, cells, strict=True):
        bins[min(bin_count - 1, int(radius / colony_radius * bin_count))].append(
            result.axial_loads[cell.slot]
        )
    means = [sum(loads) / len(loads) for loads in bins]
    central = SURFACE_FRICTION * packing * areal_rate * colony_radius**2 / 4.0
    for index, mean in enumerate(means):
        position = (index + 0.5) / bin_count
        predicted = central * (1.0 - position**2)
        assert math.isclose(mean, predicted, rel_tol=0.35, abs_tol=0.05 * central)
    # The two innermost bins hold few cells, whose mean load varies by about as much
    # as the pressure falls from one bin to the next. The fall toward the edge is steeper.
    assert means[2:] == sorted(means[2:], reverse=True)
    assert means[0] > 3.0 * means[-1]


def _divide_and_tilt(
    simulation: Simulation, thresholds: dict[int, float], rng: random.Random
) -> None:
    """Divide cells at lengths spread around 4, turning daughters slightly in the plane."""

    for cell in simulation.cells():
        threshold = thresholds.setdefault(cell.id, 4.0 * (1.0 + 0.2 * (rng.random() - 0.5)))
        if cell.length < threshold:
            continue
        for daughter_id in simulation.divide(cell.id):
            daughter = simulation.cell(daughter_id)
            angle = rng.gauss(0.0, 0.02)
            x, y = daughter.direction.x, daughter.direction.y
            simulation.set_cell_geometry(
                daughter_id,
                daughter.position,
                Vec3(
                    x * math.cos(angle) - y * math.sin(angle),
                    x * math.sin(angle) + y * math.cos(angle),
                    0.0,
                ),
                daughter.length,
            )


@pytest.mark.parametrize("backend", BACKENDS)
def test_load_sensitive_colony_matches_the_continuum_solution(backend: BackendKind) -> None:
    """A colony whose growth falls exponentially with load.

    With areal growth g exp(-s p) and drag zeta per unit area, the radial
    pressure of a colony of radius R is
    p(r) = (2 zeta g / k) ln(1 / (8 c) - c k r^2), with k = s zeta g and
    c = (sqrt(1 + k R^2 / 2) - 1) / (2 k R^2), and its edge advances at
    4 g c R / (1 / (8 c) - c k R^2) (Weady et al. 2024). The axial load on a
    cell is the pressure across its diameter, so s is the load sensitivity
    times the diameter.
    """

    simulation = _simulation(backend, reserved_capacity=4096)
    _squeeze(simulation)
    founder = CellInit()
    founder.length = 2.0
    simulation.add_cell(founder)
    # The same division rule with nothing to slow it gives the unloaded rate.
    unloaded = Simulation(BackendKind.CPU, reserved_capacity=1 << 16)
    unloaded.add_cell(founder)

    parameters = _surface_parameters()
    growth = parameters.growth
    growth.law = GrowthLoadLaw.EXPONENTIAL
    growth.sensitivity = 0.03
    parameters.growth = growth
    rng, unloaded_rng = random.Random(1), random.Random(1)
    thresholds: dict[int, float] = {}
    unloaded_thresholds: dict[int, float] = {}
    step_length = 0.05
    edges: list[float] = []
    unloaded_areas: list[float] = []
    result = simulation.step(0.0, parameters)
    radii: list[float] = []
    for step in range(280):
        _divide_and_tilt(simulation, thresholds, rng)
        result = simulation.step(step_length, parameters)
        if step < 200:
            _divide_and_tilt(unloaded, unloaded_thresholds, unloaded_rng)
            unloaded.step(step_length)
            unloaded_areas.append(_footprint(unloaded))
        cells = simulation.cells()
        center_x = sum(cell.position.x for cell in cells) / len(cells)
        center_y = sum(cell.position.y for cell in cells) / len(cells)
        radii = [
            math.hypot(cell.position.x - center_x, cell.position.y - center_y) for cell in cells
        ]
        edges.append(sorted(radii)[int(0.98 * len(radii))])

    cells = simulation.cells()
    assert len(cells) > 800
    colony_radius = edges[-1]
    packing = _footprint(simulation) / (math.pi * colony_radius**2)
    rate = math.log(unloaded_areas[-1] / unloaded_areas[-21]) / (20 * step_length)
    # Per unit diameter, which the load carries.
    drag_per_area = SURFACE_FRICTION * packing
    k = growth.sensitivity * drag_per_area * rate
    c = (math.sqrt(1.0 + k * colony_radius**2 / 2.0) - 1.0) / (2.0 * k * colony_radius**2)
    # The response matters here: the colony is well past the unloaded regime.
    assert k * colony_radius**2 > 10.0

    bin_count = 6
    bins: list[list[float]] = [[] for _ in range(bin_count)]
    for radius, cell in zip(radii, cells, strict=True):
        bins[min(bin_count - 1, int(radius / colony_radius * bin_count))].append(
            result.axial_loads[cell.slot]
        )
    for index, loads in enumerate(bins):
        position = (index + 0.5) / bin_count * colony_radius
        predicted = (
            drag_per_area * rate * (2.0 / k) * math.log(1.0 / (8.0 * c) - c * k * position**2)
        )
        unloaded_prediction = drag_per_area * rate * (colony_radius**2 - position**2) / 4.0
        mean = sum(loads) / len(loads)
        assert math.isclose(mean, predicted, rel_tol=0.25)
        assert mean < 0.6 * unloaded_prediction

    speed = (edges[-1] - edges[-21]) / (20 * step_length)
    predicted_speed = rate * 4.0 * c * colony_radius / (1.0 / (8.0 * c) - c * k * colony_radius**2)
    assert math.isclose(speed, predicted_speed, rel_tol=0.25)
    assert speed < 0.6 * rate * colony_radius / 2.0


def _spanning_pair(backend: BackendKind, tilt: float) -> Simulation:
    """Two cells end to end that exactly span a closed 4 by 4 chamber."""

    simulation = _simulation(backend)
    chamber = BoxConstraintInit()
    chamber.half_extents = Vec3(2.0, 2.0, 0.4 - SQUEEZE)
    chamber.allowed_region = ConstraintRegion.INSIDE
    simulation.add_box_constraint(chamber)
    cell = CellInit()
    cell.length, cell.radius = 1.2, 0.4
    for sign in (-1.0, 1.0):
        cell.position = Vec3(sign * 1.0, 0.0, 0.0)
        cell.direction = Vec3(math.cos(sign * tilt), math.sin(sign * tilt), 0.0)
        simulation.add_cell(cell)
    return simulation


@pytest.mark.parametrize("backend", BACKENDS)
def test_collinear_cells_spanning_a_chamber_buckle(backend: BackendKind) -> None:
    # Growth that ignores load has to go somewhere: the pair turns out of line.
    simulation = _spanning_pair(backend, 0.01)
    parameters = _surface_parameters()
    result = simulation.step(0.0, parameters)
    for _ in range(12):
        result = simulation.step(0.05, parameters)
    cells = simulation.cells()
    assert all(abs(cell.direction.y) > 0.3 for cell in cells)
    assert all(cell.length > 1.2 * 1.6 for cell in cells)
    assert result.report.max_overlap < 0.01
    assert all(abs(cell.position.z) < 1e-3 for cell in cells)

    # A perfectly straight pair has no direction to turn in. With a load
    # response it stalls where it is.
    straight = _spanning_pair(backend, 0.0)
    stalling = _stalling(4.0)
    for _ in range(40):
        straight.step(0.05, stalling)
    for cell in straight.cells():
        assert cell.direction.y == 0.0
        assert math.isclose(cell.length, 1.2, abs_tol=5e-3)


def _uniform_flow(backend: BackendKind, speed: float) -> Simulation:
    simulation = _simulation(backend)
    sites = 9
    shape = GridShape()
    shape.x, shape.y, shape.z = sites, 1, 1
    grid = SignalGridSpec()
    grid.signal_count = 1
    grid.shape = shape
    grid.spacing = Vec3(1.0, 1.0, 1.0)
    grid.diffusion = [0.0]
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


@pytest.mark.parametrize("backend", BACKENDS)
def test_flow_carries_cells_inside_the_solve(backend: BackendKind) -> None:
    simulation = _uniform_flow(backend, 0.5)
    cell = CellInit()
    cell.position = Vec3(2.0, 0.0, 0.0)
    cell.length, cell.radius, cell.growth_rate = 1.0, 0.25, 0.0
    free = simulation.add_cell(cell)
    # A fixed cell downstream, 0.1 clear of the free cell's leading cap.
    cell.position = Vec3(3.6, 0.0, 0.0)
    cell.fixed = True
    simulation.add_cell(cell)

    # Only the fluid resists these cells, so it carries the free one.
    parameters = ContactDynamicsParameters()
    result = simulation.step(0.1, parameters)
    slot = simulation.cell(free).slot
    held = simulation.cell(2).slot
    # The flow carries the free cell at its own speed while nothing is in the
    # way, and exerts no force on a cell that moves with it.
    assert math.isclose(simulation.cell(free).position.x, 2.05, abs_tol=1e-5)
    assert math.isclose(result.center_velocities[slot].x, 0.5, rel_tol=1e-6)
    assert abs(result.hydrodynamic_forces[slot].x) < 1e-9
    assert result.center_velocities[held].x == 0.0
    # The fluid passes the fixed cell and drags on it as on a spheroid of the
    # cell's length and width moving along its axis.
    along = spheroid_drag(0.75, 0.25, parameters.viscosity)[0]
    assert math.isclose(result.hydrodynamic_forces[held].x, along * 0.5, rel_tol=1e-4)
    for _ in range(9):
        result = simulation.step(0.1, parameters)
    # The fixed cell stops it at contact, where the flow alone would have
    # carried it 0.4 further, and the stopped cell feels the whole drag.
    stopped = simulation.cell(free).position.x
    assert 2.1 - 2e-3 <= stopped <= 2.1 + 2e-3
    assert abs(result.center_velocities[slot].x) < 2e-3
    assert result.report.max_overlap < 2e-3
    assert math.isclose(simulation.cell(2).position.x, 3.6, abs_tol=1e-6)
    assert math.isclose(result.hydrodynamic_forces[slot].x, along * 0.5, rel_tol=5e-3)
    # The contact holds the cell against that drag: its one loaded end
    # carries half of it as axial load.
    assert math.isclose(result.axial_loads[slot], 0.5 * along * 0.5, rel_tol=5e-3)


@pytest.mark.parametrize("backend", BACKENDS)
@pytest.mark.parametrize("aspect", [1.0, 1.02, 1.03, 2.0, 5.0, 10.0])
def test_a_held_rod_feels_the_drag_of_its_spheroid(backend: BackendKind, aspect: float) -> None:
    radius, speed = 0.25, 0.5
    half = aspect * radius
    along, across, _, _ = spheroid_drag(half, radius, ContactDynamicsParameters().viscosity)
    # Along the flow, across it, and at 45 degrees, where the drag has a part
    # at right angles to the flow.
    for direction in ((1.0, 0.0), (0.0, 1.0), (math.sqrt(0.5), math.sqrt(0.5))):
        simulation = _uniform_flow(backend, speed)
        cell = CellInit()
        cell.position = Vec3(4.0, 0.0, 0.0)
        cell.direction = Vec3(direction[0], direction[1], 0.0)
        cell.length, cell.radius = 2.0 * (half - radius), radius
        cell.growth_rate, cell.fixed = 0.0, True
        simulation.add_cell(cell)
        result = simulation.step(0.1, ContactDynamicsParameters())
        force = result.hydrodynamic_forces[0]
        parallel = (along - across) * speed * direction[0]
        assert math.isclose(force.x, across * speed + parallel * direction[0], rel_tol=2e-4)
        assert math.isclose(
            force.y, parallel * direction[1], rel_tol=2e-3, abs_tol=2e-4 * across * speed
        )
        assert force.z == 0.0


@pytest.mark.parametrize("backend", BACKENDS)
@pytest.mark.parametrize("aspect", [1.0, 2.5, 4.0, 8.0])
def test_a_bed_adds_more_drag_across_a_rod_than_along_it(
    backend: BackendKind, aspect: float
) -> None:
    radius, speed, crowding = 0.25, 0.5, 6.0
    half = aspect * radius
    parameters = ContactDynamicsParameters()
    parameters.crowding = [crowding]
    along, across, _, _ = spheroid_drag(half, radius, parameters.viscosity)
    # A bed adds its drag on the sphere of the rod's volume, raised by 1.13
    # along a rod four widths long and by 1.72 across it (Sanjeevi and
    # Padding), and a shorter rod is raised in proportion from a sphere.
    shaft = 2.0 * (half - radius)
    equal = (radius * radius * (0.75 * shaft + radius)) ** (1.0 / 3.0)
    bed = 6.0 * math.pi * parameters.viscosity * equal * crowding
    slender = min(1.0, (aspect - 1.0) / 3.0)
    for direction, open_fluid, raised in (
        ((1.0, 0.0), along, 1.0 + 0.13 * slender),
        ((0.0, 1.0), across, 1.0 + 0.72 * slender),
    ):
        simulation = _uniform_flow(backend, speed)
        cell = CellInit()
        cell.position = Vec3(4.0, 0.0, 0.0)
        cell.direction = Vec3(direction[0], direction[1], 0.0)
        cell.length, cell.radius = shaft, radius
        cell.growth_rate, cell.fixed = 0.0, True
        simulation.add_cell(cell)
        force = simulation.step(0.1, parameters).hydrodynamic_forces[0]
        assert math.isclose(force.x, (open_fluid + raised * bed) * speed, rel_tol=2e-4)
    if aspect == 1.0:
        # A sphere among others has the drag of open fluid times one more
        # than its crowding.
        assert math.isclose(force.x, (1.0 + crowding) * across * speed, rel_tol=2e-4)


@pytest.mark.parametrize("backend", BACKENDS)
def test_surfaces_that_press_on_a_cell_hold_it_back_in_a_flow(backend: BackendKind) -> None:
    simulation = _uniform_flow(backend, 0.5)
    _squeeze(simulation, 0.25)
    cell = CellInit()
    cell.position = Vec3(2.0, 0.0, 0.0)
    cell.length, cell.radius, cell.growth_rate = 1.0, 0.25, 0.0
    free = simulation.add_cell(cell)
    parameters = ContactDynamicsParameters()
    along = spheroid_drag(0.75, 0.25, parameters.viscosity)[0]
    # A friction equal to the fluid's drag halves the speed the cell takes.
    # The plates press on each end of the cell, and each end rubs half its
    # length of 1.5.
    pressed = 4.0 * parameters.wall_stiffness * SQUEEZE
    parameters.surface_friction = along / (0.5 * 1.5 * pressed)
    result = simulation.step(0.1, parameters)
    slot = simulation.cell(free).slot
    assert math.isclose(result.center_velocities[slot].x, 0.25, rel_tol=1e-4)
    assert math.isclose(result.hydrodynamic_forces[slot].x, along * 0.25, rel_tol=1e-4)


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_surface_a_cell_only_rests_on_does_not_hold_it_back(backend: BackendKind) -> None:
    simulation = _uniform_flow(backend, 0.5)
    floor = PlaneConstraintInit()
    floor.point = Vec3(0.0, 0.0, -0.25)
    floor.inward_normal = Vec3(0.0, 0.0, 1.0)
    simulation.add_plane_constraint(floor)
    cell = CellInit()
    cell.position = Vec3(2.0, 0.0, 0.0)
    cell.length, cell.radius, cell.growth_rate = 1.0, 0.25, 0.0
    free = simulation.add_cell(cell)
    parameters = ContactDynamicsParameters()
    parameters.surface_friction = 1.0
    result = simulation.step(0.1, parameters)
    slot = simulation.cell(free).slot
    # The floor touches the cell without pressing on it, so the cell moves
    # with the fluid.
    assert math.isclose(result.center_velocities[slot].x, 0.5, rel_tol=1e-5)
    assert abs(result.hydrodynamic_forces[slot].x) < 1e-9


def test_cells_in_still_fluid_feel_its_drag_on_their_own_motion() -> None:
    simulation = Simulation()
    cell = CellInit()
    cell.length = 2.0
    for x in (-1.5, 1.5):
        cell.position = Vec3(x, 0.0, 0.0)
        simulation.add_cell(cell)
    result = simulation.step(0.1, ContactDynamicsParameters())
    # Two cells growing end to end push each other apart through the fluid,
    # which resists each with the force of their contact.
    first, second = result.hydrodynamic_forces
    assert first.x > 0.0 and math.isclose(first.x, -second.x, rel_tol=1e-5)
    assert math.isclose(first.x, 2.0 * result.axial_loads[0], rel_tol=1e-4)


def _loaded_model(backend: BackendKind, response: GrowthLoadResponse) -> Model:
    # End walls touch the rod. Both the rod and the contacts can yield.
    walls: list[PlaneConstraintInit] = []
    for sign in (-1, 1):
        wall = PlaneConstraintInit()
        wall.point = Vec3(sign * 1.5, 0, 0)
        wall.inward_normal = Vec3(-sign, 0, 0)
        walls.append(wall)
    return (
        Model.builder("loaded")
        .on(Backend(backend))
        .inside(Chamber(planes=walls))
        .mechanics(Mechanics(load=response, wall_stiffness=1e6, contact_stiffness=1e6))
        .inoculate(Strain("rod").grows(1), [Founder(length=2, radius=0.5)])
        .build()
    )


@pytest.mark.parametrize("backend", BACKENDS)
def test_growth_report_distinguishes_rest_growth_from_compression(backend: BackendKind) -> None:
    _simulation(backend)
    stall = 250_000.0
    for law in (linear_load(stall), exponential_load(1 / stall), GrowthLoadResponse()):
        model = _loaded_model(backend, law)
        assert not model.last_step.loaded_growth_rates
        model.step(0.01)
        report = model.last_step
        assert report.contacts is not None and report.contacts.substeps == 1
        (load,) = report.axial_loads
        (rate,) = report.loaded_growth_rates
        assert load > 0
        if law.law == GrowthLoadLaw.LINEAR:
            expected = 1 - load / stall
        elif law.law == GrowthLoadLaw.EXPONENTIAL:
            expected = math.exp(-load / stall)
        else:
            expected = 1.0
        assert math.isclose(rate, expected, abs_tol=1e-6)
        assert 0 < rate <= model.growth_rates()[0] == 1
        rod = model.cells()[0]
        # The rate predicts the increase in rest length, including the part
        # temporarily stored as compression in this substep.
        assert math.isclose(rod.length + rod.compression, 2 + 3 * 0.01 * rate, abs_tol=1e-6)
        assert rod.compression > 0
        model.run(steps=29, dt=0.01)
        assert model.last_step.axial_loads[0] > load
        if law.law != GrowthLoadLaw.NONE:
            assert model.last_step.loaded_growth_rates[0] < rate


def test_live_growth_arrays_follow_the_current_step() -> None:
    model = _loaded_model(BackendKind.CPU, linear_load(250_000))
    session = ms.Session(model.definition, backend=Backend(BackendKind.CPU), time_step=0.01)
    assert json.loads(session.frame()[0])["growth"] is None
    session.step(10)
    model.run(steps=10, dt=0.01)
    held = json.loads(session.frame()[0])
    rod = model.cells()[0]
    expected = math.pi * rod.radius**2 * (rod.length + rod.compression + 2 * rod.radius)
    assert math.isclose(held["biomass"], expected, rel_tol=1e-6)
    assert held["growth"] == {
        "axial_loads": model.last_step.axial_loads,
        "loaded_rates": model.last_step.loaded_growth_rates,
    }
    session.reset()
    assert json.loads(session.frame()[0])["growth"] is None


@pytest.mark.parametrize("backend", BACKENDS)
def test_load_limited_growth_responds_to_drag_without_a_density_rule(backend: BackendKind) -> None:
    _simulation(backend)
    # Eleven rods touch end to end. Each half must push the rods ahead of it
    # through the fluid. A twelfth, isolated rod is a control for viscosity.
    row = [Founder(position=(3 * i, 0, 0), length=2) for i in range(-5, 6)]
    isolated = Founder(position=(0, 10, 0), length=2)
    center_rates: list[float] = []
    for viscosity in (0.001, 0.1, 1.0):
        model = (
            Model.builder("drag")
            .on(Backend(backend))
            .inside(Chamber().with_fluid(ms.Fluid(viscosity=viscosity)))
            .inoculate(Strain("rod").with_radius(0.5).grows(1), [*row, isolated])
            .mechanics(Mechanics(load=linear_load(200)))
            .build()
        )
        model.step(0.02)
        loads = model.last_step.axial_loads
        rates = model.last_step.loaded_growth_rates
        assert len(rates) == len(loads) == model.cell_count
        assert loads[-1] == 0 and rates[-1] == 1
        assert loads[5] > max(loads[0], loads[10]) > 0
        assert 0 < rates[5] < min(rates[0], rates[10]) <= 1
        center_rates.append(rates[5])
    assert center_rates[0] > center_rates[1] > center_rates[2]


@pytest.mark.parametrize("backend", BACKENDS)
@pytest.mark.parametrize(("rate", "dt"), [(5e-6, 0.01), (0.1, 1e-7), (-5e-6, 0.01)])
def test_growth_rate_survives_rounding_of_resting_length(
    backend: BackendKind, rate: float, dt: float
) -> None:
    # Record the volume-change rate in a tracer. At this step size the
    # material increment is smaller than one float spacing at resting length.
    for mechanics in (False, True):
        sim = _simulation(backend, species_count=1)
        rod = CellInit()
        rod.length, rod.compression, rod.radius = 1.9, 0.3, 0.5
        rod.growth_rate, rod.species = rate, [0.0]
        cid = sim.add_cell(rod)
        change = RateInstruction()
        change.operation = RateOp.CELL_VOLUME_CHANGE_RATE
        sim.set_rate_plan(RatePlan(1, 0, [change], [0]))
        if mechanics:
            sim.step(dt, ContactDynamicsParameters())
        else:
            sim.step(dt)
        observed = sim.cell(cid).species[0] / dt
        assert math.isclose(observed, math.pi * 0.5**2 * 3.2 * rate, rel_tol=2e-6)


@pytest.mark.parametrize("backend", BACKENDS)
@pytest.mark.parametrize("rate", [0.0, 0.1])
def test_growth_only_releases_compression(backend: BackendKind, rate: float) -> None:
    sim = _simulation(backend, species_count=1)
    rod = CellInit()
    rod.length, rod.radius, rod.compression = 2.0, 0.5, 0.2
    rod.growth_rate, rod.species = rate, [1.0]
    cid = sim.add_cell(rod)
    sim.step(0.0)
    assert sim.cell(cid).length == rod.length
    assert sim.cell(cid).compression == rod.compression
    assert sim.cell(cid).species == [1.0]
    sim.step(1.0)
    seen = sim.cell(cid)
    assert seen.compression == 0.0
    assert math.isclose(seen.length, 2.2 + 3.2 * rate, abs_tol=1e-6)
    assert math.isclose(seen.species[0], 1 / (1 + rate), abs_tol=1e-6)


@pytest.mark.parametrize("backend", BACKENDS)
def test_growth_only_after_contact_and_restart(backend: BackendKind, tmp_path: Path) -> None:
    sim = _simulation(backend, species_count=1)
    _between_walls(sim, 1.4)
    spec = _closed_voxel(sim)
    rod = CellInit()
    rod.length, rod.radius, rod.growth_rate, rod.species = 2.0, 0.5, 0.0, [1.0]
    cid = sim.add_cell(rod)
    params = ContactDynamicsParameters()
    params.axial_stiffness = 100
    sim.step(0.1, params)
    assert sim.cell(cid).compression > 0.05
    sim.set_growth_rates([0.1])
    path = tmp_path / "compressed.json"
    save_checkpoint(sim, path)
    restored = load_simulation(path, backend=backend)
    restored.set_rate_plan(_uptake_plan(1.0))
    for run in (sim, restored):
        run.step(1.0)
        cell = run.cell(cid)
        assert cell.compression == 0.0
        assert math.isclose(cell.length, 2.3, abs_tol=1e-6)
        assert math.isclose(cell.species[0], 3.0 / 3.3, abs_tol=1e-6)
        uptake = (10 - run.signal_levels[0]) * spec.voxel_volume
        assert math.isclose(uptake, math.pi * 0.5**2 * 0.3, abs_tol=4e-5)


def _packed_layer(simulation: Simulation, count: int, first: int = 0) -> None:
    """Growing cells side by side in rows of 40, close enough that all of them touch."""
    for index in range(first, count):
        cell = CellInit()
        cell.length, cell.radius, cell.growth_rate = 2.0, 0.5, 0.5
        cell.position = Vec3(2.995 * (index % 40), 0.998 * (index // 40), 0.0)
        simulation.add_cell(cell)


def _places(simulation: Simulation) -> list[tuple[float, ...]]:
    return [
        (cell.position.x, cell.position.y, cell.direction.x, cell.direction.y, cell.length)
        for cell in simulation.cells()
    ]


@pytest.mark.parametrize("backend", BACKENDS)
def test_large_solves_do_not_depend_on_the_solves_before_them(
    backend: BackendKind, tmp_path: Path
) -> None:
    simulation = _simulation(backend)
    parameters = ContactDynamicsParameters()
    # Each cell has about three rows, and a threadgroup or block takes 4,096.
    for count in (1600, 1640, 3200):
        _packed_layer(simulation, count, simulation.cell_count)
        for dt in (0.002, 0.002, 0.01):
            save_checkpoint(simulation, tmp_path / "cells.ckpt")
            fresh = load_simulation(tmp_path / "cells.ckpt", backend=backend)
            result, expected = (each.step(dt, parameters) for each in (simulation, fresh))
            assert result.report.iterations > 0
            assert result.report.max_rows > 4096
            assert result.report.iterations == expected.report.iterations
            assert _places(simulation) == _places(fresh)


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_large_solve_that_runs_out_of_iterations_ends(backend: BackendKind) -> None:
    simulation = _simulation(backend)
    _packed_layer(simulation, 1600)
    parameters = ContactDynamicsParameters()
    parameters.max_iterations = 1
    before = _places(simulation)
    with pytest.raises(RuntimeError):
        simulation.step(0.01, parameters)
    assert _places(simulation) == before
    parameters.max_iterations = ContactDynamicsParameters().max_iterations
    simulation.step(0.01, parameters)
