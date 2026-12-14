use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let nutrient = signal("nutrient");
    let e_coli = strain("E. coli")
        .grows(monod(&nutrient, 1.0, 5.0))
        .consumes(&nutrient, growth_yield(0.5))
        .divides_at(uniform(3.2, 3.8), Jitter::Xy);
    let device = trap_channel(TrapChannelDevice::default().channel_length(120.0))
        .flowing(20.0)
        .carrying(&nutrient, Medium::default().diffusion(40.0).inlet(10.0).initial(10.0))
        .washing_out_beyond(50.0)
        .resolved_at([2.0, 2.0, 0.75]);
    model("microfluidic trap")
        .inside(device)
        .inoculate(&e_coli, [Founder::default().position([35.0, 0.0, 0.0])])
        .mechanics(Mechanics::default().load(linear_load(200.0)))
        .resolving_flow_every(5, FlowFeedback::default().max_volume_fraction(0.5))
}
