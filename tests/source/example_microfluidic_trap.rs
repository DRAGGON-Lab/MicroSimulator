use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let nutrient = signal("nutrient");
    let e_coli = strain("E. coli")
        .with_radius(0.5)
        .grows(monod(&nutrient, 1.0, 5.0))
        .consumes(&nutrient, growth_yield(0.5))
        .divides_at(uniform(3.2, 3.8), Jitter::Xy);
    let device = trap_channel(
        TrapChannelDevice::default()
            .trap([40.0, 20.0, 1.5])
            .channel_width(20.0)
            .channel_length(120.0)
            .wall_thickness(2.0),
    )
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
        .flowing(20.0)
        .carrying(
            &nutrient,
            Medium::default().diffusion(40.0).inlet(10.0).outlet(0.0).initial(10.0),
        )
        .washing_out_beyond(50.0)
        .resolved_at([2.0, 2.0, 0.75])
        .integrating(SignalIntegration::BackwardEuler)
        .advecting(SignalAdvection::Upwind)
        .solving(
            SignalSolver::default()
                .max_iterations(10000)
                .absolute_tolerance(1.0e-7)
                .relative_tolerance(0.00001),
        );
    model("microfluidic trap")
        .time_unit(TimeUnit::Min)
        .inside(device)
        .inoculate(&e_coli, [
            Founder::default()
                .position([35.0, 0.0, 0.0])
                .direction([1.0, 0.0, 0.0])
                .length(3.5)
                .fixed(false)
                .species([])
                .properties([]),
        ])
        .mechanics(
            Mechanics::default()
                .contact_stiffness(10000.0)
                .wall_stiffness(20000.0)
                .axial_stiffness(1000000.0)
                .load(linear_load(200.0))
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
        .resolving_flow_every(
            5,
            FlowFeedback::default()
                .averaging_radius(4.0)
                .hindrance(10.0)
                .max_volume_fraction(0.5)
                .coupling_tolerance(0.0),
        )
        .solving_flow_to(0.000001, 50000)
        .refreshing_degradation_every(1, 4.0)
}
