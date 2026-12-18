use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let nutrient = signal("nutrient");
    let luxi = species("LuxI");
    let ahl = signal("AHL");
    let aiia = species("AiiA");
    let gfp = species("GFP");
    let clock = strain("clock")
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
        .divides_at(uniform(3.2, 3.8))
        .inheriting([&luxi, &aiia, &gfp], uniform(0.9, 1.1))
        .starting_with(&luxi, uniform(0.0, 0.2))
        .starting_with(&aiia, uniform(0.0, 0.2))
        .starting_with(&gfp, 0.0);
    let device = layout(
        LayoutDevice::default()
            .boxes([
                LayoutDeviceBox::default().low([0.0, 0.0, 0.0]).high([40.0, 240.0, 6.0]),
                LayoutDeviceBox::default().low([40.0, 105.0, 0.0]).high([160.0, 135.0, 6.0]),
            ])
            .size([160.0, 240.0])
            .ports([Port::default().speed(20.0), Port::default().side(Face::YUpper)]),
    )
        .carrying(&ahl, Medium::default().diffusion(10000.0))
        .carrying(&nutrient, Medium::default().diffusion(20.0).inlet(10.0).initial(10.0))
        .removing_cells_where(abs(cell::y() - 120.0).greater_than(40.0))
        .resolved_at([4.0, 4.0, 3.0]);
    model("danino clock")
        .inside(device)
        .inoculate(&clock, [Founder::default().position([155.0, 120.0, 3.0])])
        .resolving_flow_every(400, FlowFeedback::default())
        .refreshing_degradation_every(10, 4.0)
}
