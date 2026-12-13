import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    a_fraction = ms.Species("A fraction")
    a_copies = ms.Property("A copies")
    b_fraction = ms.Species("B fraction")
    b_copies = ms.Property("B copies")
    both_plasmids = (
        ms.Strain("both plasmids")
        .with_radius(0.5)
        .grows(1)
        .reports(a_fraction, a_copies / 10)
        .reports(b_fraction, b_copies / 10)
        .divides_at(ms.uniform(3.5, 4))
        .partitioning([a_copies, b_copies])
        .starting_with(a_copies, 5)
        .starting_with(b_copies, 5)
        .becomes(ms.Strain("A only"), ms.when(b_copies == 0))
        .becomes(ms.Strain("B only"), ms.when(a_copies == 0))
    )
    a_only = (
        ms.Strain("A only")
        .with_radius(0.5)
        .grows(1)
        .reports(a_fraction, a_copies / 10)
        .reports(b_fraction, b_copies / 10)
        .divides_at(ms.uniform(3.5, 4))
        .partitioning([a_copies, b_copies])
    )
    b_only = (
        ms.Strain("B only")
        .with_radius(0.5)
        .grows(1)
        .reports(a_fraction, a_copies / 10)
        .reports(b_fraction, b_copies / 10)
        .divides_at(ms.uniform(3.5, 4))
        .partitioning([a_copies, b_copies])
    )
    device = (
        ms.Substrate()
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
        .flowing(0)
        .integrating(ms.SignalIntegrationKind.BACKWARD_EULER)
        .advecting(ms.SignalAdvectionKind.UPWIND)
        .solving(ms.SignalSolveParameters(
            max_iterations=10000,
            absolute_tolerance=1e-7,
            relative_tolerance=0.00001,
        ))
    )
    return (
        ms.Model.builder("plasmid segregation")
        .on(context.on)
        .seed(context.seed)
        .time_unit("min")
        .division_orientation(ms.planar_turn(ms.uniform(-0.001, 0.001), (0, 0, 1)))
        .inside(device)
        .inoculate(both_plasmids, [ms.Founder(
            position=(0, 0, 0),
            direction=(1, 0, 0),
            length=3.5,
            fixed=False,
            species={},
            properties={},
        )])
        .inoculate(a_only)
        .inoculate(b_only)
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
        .refreshing_degradation_every(1)
        .build()
    )
