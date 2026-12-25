use microsimulator::documents::Named;
use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let gfp = species("GFP");
    let luxi = species("LuxI");
    let recipient = strain("recipient")
        .with_radius(0.45)
        .grows(0.3)
        .reports(&gfp, 0.0)
        .divides_after_adding(3.5)
        .inheriting([&luxi], uniform(0.9, 1.1))
        .becomes(&strain("donor"), on_contact_with([&strain("donor")], 1.0, 0.1));
    let ahl = signal("AHL");
    let target = property("target");
    let plasmids = property("plasmids");
    let donor = strain("donor")
        .with_radius(0.45)
        .grows(0.25)
        .expresses(&luxi, 1.5)
        .secretes(&ahl, 0.1 * &luxi)
        .degrades(&ahl, 0.05)
        .reports(&gfp, min(&ahl, 1.0))
        .divides_when(cell::length().at_least(&target))
        .with_jitter(Jitter::Xyz)
        .partitioning([&plasmids])
        .anchoring()
        .dies_when(plasmids.less_than(1.0))
        .starting_with(&luxi, 0.0)
        .starting_with(&plasmids, 8.0)
        .starting_with(&target, uniform(3.2, 3.8))
        .becomes(&recipient, when(plasmids.equals(0.0)));
    let device = layout(
        LayoutDevice::default()
            .boxes([
                LayoutDeviceBox::default().low([0.0, 0.0, 0.0]).high([100.0, 300.0, 10.0]),
                LayoutDeviceBox::default().low([100.0, 100.0, 0.0]).high([185.0, 200.0, 1.65]),
            ])
            .size([185.0, 300.0])
            .ports([Port::default().speed(20.0), Port::default().side(Face::YUpper)]),
    )
        .with_surface(Surface::default().friction(0.002))
        .carrying(&ahl, Medium::default().diffusion(100.0));
    model("biopixel-donors")
        .inside(device)
        .inoculate(&recipient, [
            Founder::default().position([120.0, 150.0, 0.8]),
            Founder::default().position([130.0, 155.0, 0.8]).fixed(true),
        ])
        .inoculate(&donor, [
            Founder::default()
                .position([140.0, 145.0, 0.8])
                .properties([Named::new(&plasmids, 4.0)]),
        ])
        .mechanics(
            Mechanics::default()
                .contact_stiffness(5000.0)
                .load(linear_load(8.0).free_load(1.0)),
        )
        .refreshing_degradation_every(5, 3.0)
}
