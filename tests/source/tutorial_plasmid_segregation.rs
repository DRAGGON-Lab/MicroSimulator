use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let a_fraction = species("A fraction");
    let a_copies = property("A copies");
    let b_fraction = species("B fraction");
    let b_copies = property("B copies");
    let both_plasmids = strain("both plasmids")
        .with_radius(0.5)
        .grows(1.0)
        .reports(&a_fraction, &a_copies / 10.0)
        .reports(&b_fraction, &b_copies / 10.0)
        .divides_at(uniform(3.5, 4.0), None)
        .partitioning([&a_copies, &b_copies])
        .starting_with(&a_copies, 5.0)
        .starting_with(&b_copies, 5.0)
        .becomes(&strain("A only"), when(b_copies.equals(0.0)))
        .becomes(&strain("B only"), when(a_copies.equals(0.0)));
    let a_only = strain("A only")
        .with_radius(0.5)
        .grows(1.0)
        .reports(&a_fraction, &a_copies / 10.0)
        .reports(&b_fraction, &b_copies / 10.0)
        .divides_at(uniform(3.5, 4.0), None)
        .partitioning([&a_copies, &b_copies]);
    let b_only = strain("B only")
        .with_radius(0.5)
        .grows(1.0)
        .reports(&a_fraction, &a_copies / 10.0)
        .reports(&b_fraction, &b_copies / 10.0)
        .divides_at(uniform(3.5, 4.0), None)
        .partitioning([&a_copies, &b_copies]);
    let device = substrate(SubstrateDevice::default())
        .with_fluid(Fluid::default().viscosity(0.001).density(0.0))
        .with_surface(
            Surface::default()
                .friction(0.0)
                .adhesion(Adhesion::default()
                    .strength(0.0)
                    .stiffness(100.0)
                    .reach(0.05)
                    .binding_rate(0.0)
                    .unbinding_rate(0.0)
                    .force_scale(0.0)
                    .sites(1)),
        )
        .flowing(0.0)
        .integrating(SignalIntegration::BackwardEuler)
        .advecting(SignalAdvection::Upwind)
        .solving(
            SignalSolver::default()
                .max_iterations(10000)
                .absolute_tolerance(1.0e-7)
                .relative_tolerance(0.00001),
        );
    model("plasmid segregation")
        .time_unit(TimeUnit::Min)
        .division_orientation(planar_turn(uniform(-0.001, 0.001), [0.0, 0.0, 1.0]))
        .inside(device)
        .inoculate(&both_plasmids, [
            Founder::default()
                .position([0.0, 0.0, 0.0])
                .direction([1.0, 0.0, 0.0])
                .length(3.5)
                .fixed(false)
                .species([])
                .properties([]),
        ])
        .inoculate(&a_only, [])
        .inoculate(&b_only, [])
        .mechanics(
            Mechanics::default()
                .contact_stiffness(10000.0)
                .wall_stiffness(20000.0)
                .axial_stiffness(1000000.0)
                .pair_resistance(0.0)
                .roof_modulus(0.0)
                .roof_poisson_ratio(0.5)
                .roof_footprint(0.25)
                .roof_friction(0.0),
        )
        .contact(
            Contact::default()
                .overlap_tolerance(0.001)
                .candidate_margin(0.1)
                .max_overlap_recovery(0.05)
                .max_growth_fraction(0.25)
                .max_iterations(20000)
                .max_refinements(10)
                .max_step_halvings(12)
                .parallel_sine_threshold(0.1)
                .contact_degeneracy_epsilon(0.000001)
                .constraint_degeneracy_epsilon(0.000001),
        )
        .refreshing_degradation_every(1, 4.0)
}
