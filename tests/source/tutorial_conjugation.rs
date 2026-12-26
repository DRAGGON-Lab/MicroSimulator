use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let recipient = strain("recipient")
        .with_radius(0.4)
        .grows(1.0)
        .divides_after_adding(normal(1.9, 0.45).at_least(0.1))
        .becomes(
            &strain("transconjugant"),
            on_contact_with([&strain("donor"), &strain("transconjugant")], 5.0, 0.1),
        );
    let donor = strain("donor")
        .with_radius(0.4)
        .grows(1.0)
        .divides_after_adding(normal(1.9, 0.45).at_least(0.1));
    let transconjugant = strain("transconjugant")
        .with_radius(0.4)
        .grows(1.0)
        .divides_after_adding(normal(1.9, 0.45).at_least(0.1));
    model("conjugation")
        .inoculate(
            &recipient,
            [Founder::default().position([-5.0, 0.0, 0.0]).length(1.9)],
        )
        .inoculate(&donor, [Founder::default().position([5.0, 0.0, 0.0]).length(1.9)])
        .inoculate(&transconjugant, [])
}
