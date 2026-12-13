import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    recipient = (
        ms.Strain("recipient")
        .with_radius(0.4)
        .grows(1)
        .divides_after_adding(ms.normal(1.9, 0.45).at_least(0.1))
        .becomes(
            ms.Strain("transconjugant"),
            ms.on_contact_with([ms.Strain("donor"), ms.Strain("transconjugant")], 0.1),
        )
    )
    donor = (
        ms.Strain("donor")
        .with_radius(0.4)
        .grows(1)
        .divides_after_adding(ms.normal(1.9, 0.45).at_least(0.1))
    )
    transconjugant = (
        ms.Strain("transconjugant")
        .with_radius(0.4)
        .grows(1)
        .divides_after_adding(ms.normal(1.9, 0.45).at_least(0.1))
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
        ms.Model.builder("conjugation")
        .on(context.on)
        .seed(context.seed)
        .time_unit("min")
        .division_orientation(ms.planar_turn(ms.uniform(-0.001, 0.001), (0, 0, 1)))
        .inside(device)
        .inoculate(recipient, [ms.Founder(
            position=(-5, 0, 0),
            direction=(1, 0, 0),
            length=1.9,
            fixed=False,
            species={},
            properties={},
        )])
        .inoculate(donor, [ms.Founder(
            position=(5, 0, 0),
            direction=(1, 0, 0),
            length=1.9,
            fixed=False,
            species={},
            properties={},
        )])
        .inoculate(transconjugant)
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
