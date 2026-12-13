import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    biofilm = (
        ms.Strain("biofilm")
        .with_radius(0.5)
        .grows(ms.monod(nutrient, rate=1, half=5))
        .consumes(nutrient, ms.growth_yield(0.5))
        .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
        .anchoring()
    )
    device = (
        ms.Chamber(
            planes=[],
            spheres=[],
            boxes=[ms.BoxConstraintInit(
                center=(0, 0, 0),
                half_extents=(40, 120, 3),
                coefficient=1,
                allowed_region=ms.ConstraintRegion.INSIDE,
            )],
            cylinders=[
                ms.CylinderConstraintInit(
                    center=(-20, -60, 0),
                    radius=10,
                    half_height=4,
                    coefficient=1,
                    allowed_region=ms.ConstraintRegion.OUTSIDE,
                ),
                ms.CylinderConstraintInit(
                    center=(20, -60, 0),
                    radius=10,
                    half_height=4,
                    coefficient=1,
                    allowed_region=ms.ConstraintRegion.OUTSIDE,
                ),
                ms.CylinderConstraintInit(
                    center=(0, 0, 0),
                    radius=10,
                    half_height=4,
                    coefficient=1,
                    allowed_region=ms.ConstraintRegion.OUTSIDE,
                ),
                ms.CylinderConstraintInit(
                    center=(-20, 60, 0),
                    radius=10,
                    half_height=4,
                    coefficient=1,
                    allowed_region=ms.ConstraintRegion.OUTSIDE,
                ),
                ms.CylinderConstraintInit(
                    center=(20, 60, 0),
                    radius=10,
                    half_height=4,
                    coefficient=1,
                    allowed_region=ms.ConstraintRegion.OUTSIDE,
                ),
            ],
            lattice=ms.Lattice(origin=(-42, -118, -4.5), shape=(22, 60, 4), spacing=(4, 4, 3)),
            walls_block_signals=True,
            y_flow_faces=True,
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
        .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, outlet=0, initial=10))
        .washing_out_beyond(110)
        .integrating(ms.SignalIntegrationKind.BACKWARD_EULER)
        .advecting(ms.SignalAdvectionKind.UPWIND)
        .solving(ms.SignalSolveParameters(
            max_iterations=10000,
            absolute_tolerance=1e-7,
            relative_tolerance=0.00001,
        ))
    )
    return (
        ms.Model.builder("pillar channel")
        .on(context.on)
        .seed(context.seed)
        .time_unit("min")
        .inside(device)
        .inoculate(biofilm, [
            ms.Founder(
                position=(-20, -46, 0),
                direction=(0, 1, 0),
                length=3.5,
                fixed=True,
                species={},
                properties={},
            ),
            ms.Founder(
                position=(20, -46, 0),
                direction=(0, 1, 0),
                length=3.5,
                fixed=True,
                species={},
                properties={},
            ),
            ms.Founder(
                position=(0, 14, 0),
                direction=(0, 1, 0),
                length=3.5,
                fixed=True,
                species={},
                properties={},
            ),
        ])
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
        .resolving_flow_every(100, ms.FlowFeedback(
            averaging_radius=4,
            hindrance=10,
            max_volume_fraction=0.9,
            coupling_tolerance=0,
            tolerance=0.000001,
            max_iterations=50000,
        ))
        .refreshing_degradation_every(1)
        .build()
    )
