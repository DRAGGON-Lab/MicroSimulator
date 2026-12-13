use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let nutrient = signal("nutrient");
    let luxi = species("LuxI");
    let ahl = signal("AHL");
    let aiia = species("AiiA");
    let gfp = species("GFP");
    let clock = strain("clock")
        .with_radius(0.5)
        .grows(monod(&nutrient, 1.0, 5.0))
        .expresses(
            &luxi,
            25.0 * (0.02 + 8.0 * (pow(max(&ahl, 0.0), 3.0) / (64.0 + pow(max(&ahl, 0.0), 3.0)))) - 30.0 * max(&luxi, 0.0),
        )
        .expresses(
            &aiia,
            25.0 * (0.02 + 8.0 * (pow(max(&ahl, 0.0), 3.0) / (64.0 + pow(max(&ahl, 0.0), 3.0)))) - 7.5 * max(&aiia, 0.0),
        )
        .expresses(
            &gfp,
            25.0 * (0.02 + 8.0 * (pow(max(&ahl, 0.0), 3.0) / (64.0 + pow(max(&ahl, 0.0), 3.0)))) - 12.5 * max(&gfp, 0.0),
        )
        .consumes(&nutrient, growth_yield(0.5))
        .secretes(&ahl, 200.0 * max(&luxi, 0.0) * cell::volume())
        .degrades(&ahl, 25.0 * max(&aiia, 0.0))
        .divides_at(uniform(3.2, 3.8), Jitter::Xy)
        .inheriting([&luxi, &aiia, &gfp], uniform(0.9, 1.1))
        .starting_with(&luxi, uniform(0.0, 0.2))
        .starting_with(&aiia, uniform(0.0, 0.2))
        .starting_with(&gfp, 0.0);
    let device = trap_channel(
        TrapChannelDevice::default()
            .trap([120.0, 30.0, 6.0])
            .channel_width(40.0)
            .channel_length(240.0)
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
            &ahl,
            Medium::default().diffusion(10000.0).inlet(0.0).outlet(0.0).initial(0.0),
        )
        .carrying(
            &nutrient,
            Medium::default().diffusion(20.0).inlet(10.0).outlet(0.0).initial(10.0),
        )
        .washing_out_beyond(40.0)
        .resolved_at([4.0, 4.0, 3.0])
        .integrating(SignalIntegration::BackwardEuler)
        .advecting(SignalAdvection::Upwind)
        .solving(
            SignalSolver::default()
                .max_iterations(10000)
                .absolute_tolerance(1.0e-7)
                .relative_tolerance(0.00001),
        );
    model("danino clock")
        .time_unit(TimeUnit::Min)
        .inside(device)
        .inoculate(&clock, [
            Founder::default()
                .position([115.0, 0.0, 0.0])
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
            400,
            FlowFeedback::default()
                .averaging_radius(4.0)
                .hindrance(10.0)
                .max_volume_fraction(0.9)
                .coupling_tolerance(0.0),
        )
        .solving_flow_to(0.000001, 50000)
        .refreshing_degradation_every(10, 4.0)
}
