use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let signal_inside = species("signal inside");
    let signal_ = signal("signal");
    let cell_ = strain("cell")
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
                ChamberDevicePlane::default().point([0.0, -16.0, 0.0]),
                ChamberDevicePlane::default()
                    .point([0.0, 16.0, 0.0])
                    .inward_normal([0.0, -1.0, 0.0]),
            ])
            .lattice(ChamberDeviceLattice::default()
                .origin([-128.0, -18.0, -8.0])
                .shape([64, 10, 12])
                .spacing([4.0, 4.0, 4.0])),
    )
        .carrying(&signal_, Medium::default().diffusion(10.0))
        .integrating(SignalIntegration::CrankNicolson)
        .solving(SignalSolver::default().absolute_tolerance(1.0e-12));
    model("signaling single_gene")
        .inside(device)
        .inoculate(&cell_, [Founder::default()])
}
