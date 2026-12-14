use microsimulator::documents::Named;
use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let luxi = species("LuxI");
    let recipient = strain("recipient")
        .with_radius(0.45)
        .grows(0.3)
        .divides_after_adding(3.5)
        .inheriting([&luxi], uniform(0.9, 1.1))
        .becomes(&strain("donor"), on_contact_with([&strain("donor")], 0.02));
    let ahl = signal("AHL");
    let gfp = species("GFP");
    let target = property("target");
    let plasmids = property("plasmids");
    let donor = strain("donor")
        .with_radius(0.45)
        .grows(0.25)
        .expresses(&luxi, 1.5)
        .secretes(&ahl, 0.1 * &luxi)
        .degrades(&ahl, 0.05)
        .reports(&gfp, min(&ahl, 1.0))
        .division_orientation(isotropic_turn(uniform(-0.001, 0.001)))
        .divides_when(cell::length().at_least(&target))
        .partitioning([&plasmids])
        .anchoring()
        .dies_when(plasmids.less_than(1.0))
        .starting_with(&luxi, 0.0)
        .starting_with(&plasmids, 8.0)
        .starting_with(&target, uniform(3.2, 3.8))
        .becomes(&recipient, when(plasmids.equals(0.0)));
    let device = biopixel_trap(BiopixelTrapDevice::default())
        .with_surface(Surface::default().friction(0.002))
        .flowing(20.0)
        .carrying(&ahl, Medium::default().diffusion(100.0));
    model("biopixel-donors")
        .inside(device)
        .inoculate(&recipient, [
            Founder::default().position([20.0, 0.0, 0.8]),
            Founder::default().position([30.0, 5.0, 0.8]).fixed(true),
        ])
        .inoculate(&donor, [
            Founder::default()
                .position([40.0, -5.0, 0.8])
                .properties([Named::new("plasmids", 4.0)]),
        ])
        .mechanics(
            Mechanics::default()
                .contact_stiffness(5000.0)
                .load(linear_load(8.0).free_load(1.0)),
        )
        .refreshing_degradation_every(5, 3.0)
}
