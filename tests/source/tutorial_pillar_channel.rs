use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let nutrient = signal("nutrient");
    let biofilm = strain("biofilm")
        .grows(monod(&nutrient, 1.0, 5.0))
        .consumes(&nutrient, growth_yield(0.5))
        .divides_at(uniform(3.2, 3.8))
        .anchoring();
    let device = chamber(
        ChamberDevice::default()
            .boxes([
                ChamberDeviceBox::default()
                    .half_extents([40.0, 120.0, 3.0])
                    .allowed_region(AllowedRegion::Inside),
            ])
            .cylinders([
                ChamberDeviceCylinder::default()
                    .center([-20.0, -60.0, 0.0])
                    .radius(10.0)
                    .half_height(4.0),
                ChamberDeviceCylinder::default()
                    .center([20.0, -60.0, 0.0])
                    .radius(10.0)
                    .half_height(4.0),
                ChamberDeviceCylinder::default().radius(10.0).half_height(4.0),
                ChamberDeviceCylinder::default()
                    .center([-20.0, 60.0, 0.0])
                    .radius(10.0)
                    .half_height(4.0),
                ChamberDeviceCylinder::default()
                    .center([20.0, 60.0, 0.0])
                    .radius(10.0)
                    .half_height(4.0),
            ])
            .lattice(ChamberDeviceLattice::default()
                .origin([-42.0, -118.0, -4.5])
                .shape([22, 60, 4])
                .spacing([4.0, 4.0, 3.0]))
            .walls_block_signals(true)
            .ports([Port::default().speed(20.0), Port::default().side(Face::YUpper)]),
    )
        .carrying(&nutrient, Medium::default().diffusion(40.0).inlet(10.0).initial(10.0))
        .removing_cells_where(abs(cell::y()).greater_than(110.0));
    model("pillar channel")
        .inside(device)
        .inoculate(&biofilm, [
            Founder::default()
                .position([-20.0, -46.0, 0.0])
                .direction([0.0, 1.0, 0.0])
                .fixed(true),
            Founder::default()
                .position([20.0, -46.0, 0.0])
                .direction([0.0, 1.0, 0.0])
                .fixed(true),
            Founder::default()
                .position([0.0, 14.0, 0.0])
                .direction([0.0, 1.0, 0.0])
                .fixed(true),
        ])
        .resolving_flow_every(100, FlowFeedback::default())
}
