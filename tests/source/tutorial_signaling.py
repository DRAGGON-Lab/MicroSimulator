import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    signal_inside = ms.Species("signal inside")
    signal_ = ms.Signal("signal")
    cell_ = (
        ms.Strain("cell")
        .with_radius(0.5)
        .grows(2)
        .expresses(
            signal_inside,
            1 + 0.1 * (signal_ - signal_inside) * ms.cell.surface_area / 64,
        )
        .consumes(signal_, 0.1 * (signal_ - signal_inside) * ms.cell.surface_area)
        .divides_at(ms.uniform(2.5, 3), ms.Jitter.XY)
    )
    device = (
        ms.Chamber(
            planes=[
                ms.PlaneConstraintInit(point=(0, -16, 0), inward_normal=(0, 1, 0), coefficient=1),
                ms.PlaneConstraintInit(point=(0, 16, 0), inward_normal=(0, -1, 0), coefficient=1),
            ],
            spheres=[],
            boxes=[],
            cylinders=[],
            lattice=ms.Lattice(origin=(-128, -18, -8), shape=(64, 10, 12), spacing=(4, 4, 4)),
            walls_block_signals=False,
            y_flow_faces=False,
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
        .flowing(0)
        .carrying(signal_, ms.Medium(diffusion=10, inlet=0, outlet=0, initial=0))
        .integrating(ms.SignalIntegrationKind.CRANK_NICOLSON)
        .advecting(ms.SignalAdvectionKind.UPWIND)
        .solving(ms.SignalSolveParameters(
            max_iterations=10000,
            absolute_tolerance=1e-12,
            relative_tolerance=0.00001,
        ))
    )
    return (
        ms.Model.builder("signaling single_gene")
        .on(context.on)
        .seed(context.seed)
        .time_unit("min")
        .inside(device)
        .inoculate(cell_, [ms.Founder(
            position=(0, 0, 0),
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
        .refreshing_degradation_every(1)
        .build()
    )
