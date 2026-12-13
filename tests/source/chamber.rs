use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let cell_ = strain("cell")
        .grows(0.4)
        .divides_when(cell::volume().greater_than(3.0), Jitter::Automatic);
    let waste = signal("waste");
    let device = chamber(
        ChamberDevice::default()
            .planes([
                ChamberDevicePlane::default()
                    .point([0.0, 0.0, 0.0])
                    .inward_normal([0.0, 0.0, 1.0]),
                ChamberDevicePlane::default()
                    .point([0.0, 0.0, 1.2])
                    .inward_normal([0.0, 0.0, -1.0])
                    .coefficient(0.5),
            ])
            .spheres([
                ChamberDeviceSphere::default()
                    .center([0.0, 0.0, 0.5])
                    .radius(25.0)
                    .allowed_region(AllowedRegion::Inside),
            ])
            .boxes([
                ChamberDeviceBox::default().center([8.0, 0.0, 0.5]).half_extents([1.0, 4.0, 1.0]),
            ])
            .cylinders([
                ChamberDeviceCylinder::default()
                    .center([-8.0, 0.0, 0.5])
                    .radius(2.0)
                    .half_height(1.0),
            ])
            .lattice(ChamberDeviceLattice::default()
                .origin([-16.0, -16.0, 0.0])
                .shape([16, 16, 1])
                .spacing([2.0, 2.0, 1.2]))
            .walls_block_signals(true),
    )
        .carrying(&waste, Medium::default().diffusion(50.0));
    model("walled-chamber")
        .inside(device)
        .inoculate(&cell_, [Founder::default().position([0.0, 0.0, 0.5])])
        .without_mechanics()
}
