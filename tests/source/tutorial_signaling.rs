use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let signal_inside = species("signal inside");
    let signal_ = signal("signal");
    let cell_ = strain("cell")
        .with_radius(0.5)
        .grows(2.0)
        .expresses(
            &signal_inside,
            1.0 + 0.1 * (&signal_ - &signal_inside) * cell::surface_area() / 64.0,
        )
        .consumes(&signal_, 0.1 * (&signal_ - &signal_inside) * cell::surface_area())
        .divides_at(uniform(2.5, 3.0), Jitter::Xy);
    let device = chamber(
        ChamberDevice::default()
            .planes([
                ChamberDevicePlane::default()
                    .point([0.0, -16.0, 0.0])
                    .inward_normal([0.0, 1.0, 0.0])
                    .coefficient(1.0),
                ChamberDevicePlane::default()
                    .point([0.0, 16.0, 0.0])
                    .inward_normal([0.0, -1.0, 0.0])
                    .coefficient(1.0),
            ])
            .spheres([])
            .boxes([])
            .cylinders([])
            .lattice(ChamberDeviceLattice::default()
                .origin([-128.0, -18.0, -8.0])
                .shape([64, 10, 12])
                .spacing([4.0, 4.0, 4.0]))
            .walls_block_signals(false)
            .y_flow_faces(false),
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
        .flowing(0.0)
        .carrying(
            &signal_,
            Medium::default().diffusion(10.0).inlet(0.0).outlet(0.0).initial(0.0),
        )
        .integrating(SignalIntegration::CrankNicolson)
        .advecting(SignalAdvection::Upwind)
        .solving(
            SignalSolver::default()
                .max_iterations(10000)
                .absolute_tolerance(1.0e-12)
                .relative_tolerance(0.00001),
        );
    model("signaling single_gene")
        .time_unit(TimeUnit::Min)
        .inside(device)
        .inoculate(&cell_, [
            Founder::default()
                .position([0.0, 0.0, 0.0])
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
        .refreshing_degradation_every(1, 4.0)
}
