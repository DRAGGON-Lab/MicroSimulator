use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let nutrient = signal("nutrient");
    let e_coli = strain("E. coli")
        .grows(monod(&nutrient, 1.0, 5.0))
        .consumes(&nutrient, growth_yield(0.5))
        .divides_at(uniform(3.2, 3.8));
    let device = layout(
        LayoutDevice::default()
            .boxes([
                LayoutDeviceBox::default().low([0.0, 0.0, 0.0]).high([20.0, 120.0, 1.5]),
                LayoutDeviceBox::default().low([20.0, 50.0, 0.0]).high([60.0, 70.0, 1.5]),
            ])
            .size([60.0, 120.0])
            .ports([Port::default().speed(20.0), Port::default().side(Face::YUpper)]),
    )
        .carrying(&nutrient, Medium::default().diffusion(40.0).inlet(10.0).initial(10.0))
        .removing_cells_where(abs(cell::y() - 60.0).greater_than(50.0))
        .resolved_at([2.0, 2.0, 0.75]);
    model("microfluidic trap")
        .inside(device)
        .inoculate(&e_coli, [Founder::default().position([55.0, 60.0, 0.75])])
        .mechanics(Mechanics::default().load(linear_load(200.0)))
        .resolving_flow_every(5, FlowFeedback::default().max_volume_fraction(0.5))
}
