use microsimulator::documents::Named;
use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let cell_ = strain("cell")
        .grows(0.2)
        .divides_at(4.0, Jitter::None);
    let dye = signal("dye");
    let device = layout(
        LayoutDevice::default()
            .boxes([
                LayoutDeviceBox::default().low([0.0, 0.0, 0.0]).high([100.0, 60.0, 4.0]),
                LayoutDeviceBox::default().low([40.0, 20.0, 0.0]).high([60.0, 40.0, 1.6]),
            ])
            .size([100.0, 60.0])
            .wall_thickness(5.0)
            .ports([
                Port::default()
                    .side(Face::XLower)
                    .low(10.0)
                    .high(50.0)
                    .speed(30.0)
                    .media([Named::new("dye", 1.0)]),
                Port::default().side(Face::XUpper).low(10.0).high(50.0),
            ])
            .resolved_flow(true),
    )
        .solving_ports_to(0.00001)
        .carrying(&dye, Medium::default().diffusion(400.0).outlet(0.0));
    model("two-port-layout")
        .inside(device)
        .inoculate(&cell_, [Founder::default().position([50.0, 30.0, 0.8]).fixed(true)])
        .mechanics(Mechanics::default().flow_drift(true))
}
