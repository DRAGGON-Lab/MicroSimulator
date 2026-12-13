use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let recipient = strain("recipient")
        .with_radius(0.4)
        .grows(1.0)
        .divides_after_adding(normal(1.9, 0.45).at_least(0.1), None)
        .becomes(
            &strain("transconjugant"),
            on_contact_with([&strain("donor"), &strain("transconjugant")], 0.1),
        );
    let donor = strain("donor")
        .with_radius(0.4)
        .grows(1.0)
        .divides_after_adding(normal(1.9, 0.45).at_least(0.1), None);
    let transconjugant = strain("transconjugant")
        .with_radius(0.4)
        .grows(1.0)
        .divides_after_adding(normal(1.9, 0.45).at_least(0.1), None);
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
    model("conjugation")
        .time_unit(TimeUnit::Min)
        .division_orientation(planar_turn(uniform(-0.001, 0.001), [0.0, 0.0, 1.0]))
        .inside(device)
        .inoculate(&recipient, [
            Founder::default()
                .position([-5.0, 0.0, 0.0])
                .direction([1.0, 0.0, 0.0])
                .length(1.9)
                .fixed(false)
                .species([])
                .properties([]),
        ])
        .inoculate(&donor, [
            Founder::default()
                .position([5.0, 0.0, 0.0])
                .direction([1.0, 0.0, 0.0])
                .length(1.9)
                .fixed(false)
                .species([])
                .properties([]),
        ])
        .inoculate(&transconjugant, [])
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
