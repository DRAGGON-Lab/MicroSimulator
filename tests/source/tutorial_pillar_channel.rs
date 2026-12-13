use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let nutrient = signal("nutrient");
    let biofilm = strain("biofilm")
        .with_radius(0.5)
        .grows(monod(&nutrient, 1.0, 5.0))
        .consumes(&nutrient, growth_yield(0.5))
        .divides_at(uniform(3.2, 3.8), Jitter::Xy)
        .anchoring();
    let device = chamber(
        ChamberDevice::default()
            .planes([])
            .spheres([])
            .boxes([
                ChamberDeviceBox::default()
                    .center([0.0, 0.0, 0.0])
                    .half_extents([40.0, 120.0, 3.0])
                    .coefficient(1.0)
                    .allowed_region(AllowedRegion::Inside),
            ])
            .cylinders([
                ChamberDeviceCylinder::default()
                    .center([-20.0, -60.0, 0.0])
                    .radius(10.0)
                    .half_height(4.0)
                    .coefficient(1.0)
                    .allowed_region(AllowedRegion::Outside),
                ChamberDeviceCylinder::default()
                    .center([20.0, -60.0, 0.0])
                    .radius(10.0)
                    .half_height(4.0)
                    .coefficient(1.0)
                    .allowed_region(AllowedRegion::Outside),
                ChamberDeviceCylinder::default()
                    .center([0.0, 0.0, 0.0])
                    .radius(10.0)
                    .half_height(4.0)
                    .coefficient(1.0)
                    .allowed_region(AllowedRegion::Outside),
                ChamberDeviceCylinder::default()
                    .center([-20.0, 60.0, 0.0])
                    .radius(10.0)
                    .half_height(4.0)
                    .coefficient(1.0)
                    .allowed_region(AllowedRegion::Outside),
                ChamberDeviceCylinder::default()
                    .center([20.0, 60.0, 0.0])
                    .radius(10.0)
                    .half_height(4.0)
                    .coefficient(1.0)
                    .allowed_region(AllowedRegion::Outside),
            ])
            .lattice(ChamberDeviceLattice::default()
                .origin([-42.0, -118.0, -4.5])
                .shape([22, 60, 4])
                .spacing([4.0, 4.0, 3.0]))
            .walls_block_signals(true)
            .y_flow_faces(true),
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
        .washing_out_beyond(110.0)
        .integrating(SignalIntegration::BackwardEuler)
        .advecting(SignalAdvection::Upwind)
        .solving(
            SignalSolver::default()
                .max_iterations(10000)
                .absolute_tolerance(1.0e-7)
                .relative_tolerance(0.00001),
        );
    model("pillar channel")
        .time_unit(TimeUnit::Min)
        .inside(device)
        .inoculate(&biofilm, [
            Founder::default()
                .position([-20.0, -46.0, 0.0])
                .direction([0.0, 1.0, 0.0])
                .length(3.5)
                .fixed(true)
                .species([])
                .properties([]),
            Founder::default()
                .position([20.0, -46.0, 0.0])
                .direction([0.0, 1.0, 0.0])
                .length(3.5)
                .fixed(true)
                .species([])
                .properties([]),
            Founder::default()
                .position([0.0, 14.0, 0.0])
                .direction([0.0, 1.0, 0.0])
                .length(3.5)
                .fixed(true)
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
            100,
            FlowFeedback::default()
                .averaging_radius(4.0)
                .hindrance(10.0)
                .max_volume_fraction(0.9)
                .coupling_tolerance(0.0),
        )
        .solving_flow_to(0.000001, 50000)
        .refreshing_degradation_every(1, 4.0)
}
