use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let cell_ = strain("cell")
        .with_radius(1.0)
        .grows(0.5)
        .divides_at(uniform(3.2, 3.8), Jitter::Xy);
    let device = dish(DishDevice::default().radius(60.0));
    model("A colony in a dish")
        .resource_name("colony")
        .time_unit(TimeUnit::H)
        .inside(device)
        .inoculate(&cell_, [
            Founder::default(),
            Founder::default()
                .position([4.0, 0.0, 0.0])
                .direction([0.0, 1.0, 0.0])
                .length(2.5)
                .radius(0.75)
                .fixed(true),
        ])
        .contact(Contact::default().max_iterations(5000))
        .stepping_by(0.05)
}
