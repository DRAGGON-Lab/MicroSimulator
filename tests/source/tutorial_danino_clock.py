import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    luxi = ms.Species("LuxI")
    ahl = ms.Signal("AHL")
    aiia = ms.Species("AiiA")
    gfp = ms.Species("GFP")
    clock = (
        ms.Strain("clock")
        .with_radius(0.5)
        .grows(ms.monod(nutrient, rate=1, half=5))
        .expresses(
            luxi,
            25 * (0.02 + 8 * (ms.max(ahl, 0) ** 3 / (64 + ms.max(ahl, 0) ** 3))) - 30 * ms.max(luxi, 0),
        )
        .expresses(
            aiia,
            25 * (0.02 + 8 * (ms.max(ahl, 0) ** 3 / (64 + ms.max(ahl, 0) ** 3))) - 7.5 * ms.max(aiia, 0),
        )
        .expresses(
            gfp,
            25 * (0.02 + 8 * (ms.max(ahl, 0) ** 3 / (64 + ms.max(ahl, 0) ** 3))) - 12.5 * ms.max(gfp, 0),
        )
        .consumes(nutrient, ms.growth_yield(0.5))
        .secretes(ahl, 200 * ms.max(luxi, 0) * ms.cell.volume)
        .degrades(ahl, 25 * ms.max(aiia, 0))
        .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
        .inheriting([luxi, aiia, gfp], ms.uniform(0.9, 1.1))
        .starting_with(luxi, ms.uniform(0, 0.2))
        .starting_with(aiia, ms.uniform(0, 0.2))
        .starting_with(gfp, 0)
    )
    device = (
        ms.TrapChannel(
            trap=(120, 30, 6),
            channel_width=40,
            channel_length=240,
            wall_thickness=2,
        )
        .with_fluid(ms.Fluid(viscosity=0.001, density=0))
        .with_surface(ms.Surface(friction=0, adhesion=ms.Adhesion(
            strength=0,
            stiffness=100,
            reach=0.05,
            binding_rate=0,
            unbinding_rate=0,
            force_scale=0,
            sites=1,
        )))
        .flowing(20)
        .carrying(ahl, ms.Medium(diffusion=10000, inlet=0, outlet=0, initial=0))
        .carrying(nutrient, ms.Medium(diffusion=20, inlet=10, outlet=0, initial=10))
        .washing_out_beyond(40)
        .resolved_at((4, 4, 3))
        .integrating(ms.SignalIntegrationKind.BACKWARD_EULER)
        .advecting(ms.SignalAdvectionKind.UPWIND)
        .solving(ms.SignalSolveParameters(
            max_iterations=10000,
            absolute_tolerance=1e-7,
            relative_tolerance=0.00001,
        ))
    )
    return (
        ms.Model.builder("danino clock")
        .on(context.on)
        .seed(context.seed)
        .time_unit("min")
        .inside(device)
        .inoculate(clock, [ms.Founder(
            position=(115, 0, 0),
            direction=(1, 0, 0),
            length=3.5,
            fixed=False,
            species={},
            properties={},
        )])
        .mechanics(ms.Mechanics(
            contact_stiffness=10000,
            wall_stiffness=20000,
            axial_stiffness=1000000,
            overlap_tolerance=0.001,
            candidate_margin=0.1,
            max_overlap_recovery=0.05,
            max_growth_fraction=0.25,
            max_iterations=20000,
            max_refinements=10,
            max_step_halvings=12,
            contact_parallel_sine_threshold=0.1,
            contact_degeneracy_epsilon=0.000001,
            constraint_degeneracy_epsilon=0.000001,
            pair_resistance=0,
            roof_modulus=0,
            roof_poisson_ratio=0.5,
            roof_footprint=0.25,
            roof_friction=0,
        ))
        .resolving_flow_every(400, ms.FlowFeedback(
            averaging_radius=4,
            hindrance=10,
            max_volume_fraction=0.9,
            coupling_tolerance=0,
            tolerance=0.000001,
            max_iterations=50000,
        ))
        .refreshing_degradation_every(10)
        .build()
    )
