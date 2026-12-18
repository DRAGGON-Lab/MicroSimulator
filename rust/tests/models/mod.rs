//! The models of the Python examples of the same names, stated with the
//! builders. Each is held to the fixture of the specification that holds the
//! model the Python program declares.

use std::f64::consts::PI;

use microsimulator::model::*;

fn n(value: f64) -> Expr {
    Expr::from(value)
}

/// A channel along y, `channel_width` wide and `channel_length` long, and a
/// trap `trap[0]` deep and `trap[1]` wide off its side halfway along, both
/// `trap[2]` high.
fn trap_layout(trap: [f64; 3], channel_width: f64, channel_length: f64) -> LayoutDevice {
    let middle = channel_length * 0.5;
    LayoutDevice::default()
        .boxes([
            LayoutDeviceBox::default().low([0.0, 0.0, 0.0]).high([
                channel_width,
                channel_length,
                trap[2],
            ]),
            LayoutDeviceBox::default()
                .low([channel_width, middle - trap[1] * 0.5, 0.0])
                .high([channel_width + trap[0], middle + trap[1] * 0.5, trap[2]]),
        ])
        .size([channel_width + trap[0], channel_length])
        .ports([
            Port::default().side(Face::YLower).speed(20.0),
            Port::default().side(Face::YUpper),
        ])
}

/// A cell trap fed by a flowing channel.
pub fn microfluidic_trap() -> ModelBuilder {
    let trap = [40.0, 20.0, 1.5];
    let channel_length = 120.0;
    let nutrient = signal("nutrient");
    let ecoli = strain("E. coli")
        .with_radius(0.5)
        .grows(monod(&nutrient, 1.0, 5.0))
        .consumes(&nutrient, growth_yield(0.5))
        .divides_at(uniform(3.2, 3.8));
    let channel_width = 20.0;
    let chip = layout(trap_layout(trap, channel_width, channel_length))
        .carrying(
            &nutrient,
            Medium::default().diffusion(40.0).inlet(10.0).initial(10.0),
        )
        .removing_cells_where(
            abs(cell::y() - channel_length * 0.5).greater_than(channel_length * 0.5 - 10.0),
        )
        .resolved_at([2.0, 2.0, 0.75]);
    model("microfluidic trap")
        .inside(chip)
        .inoculate(
            &ecoli,
            [Founder::default()
                .position([
                    channel_width + trap[0] - 5.0,
                    channel_length * 0.5,
                    trap[2] * 0.5,
                ])
                .length(3.5)],
        )
        .mechanics(Mechanics::default().load(linear_load(200.0)))
        .resolving_flow_every(5, FlowFeedback::default().max_volume_fraction(0.5))
}

/// Two species and two signals with names for people.
pub fn named_channels() -> ModelBuilder {
    let green = species("Green reporter");
    let red = species("Red reporter");
    let nutrient = signal("Nutrient");
    let cue = signal("Extracellular cue");
    let reporter = strain("cell")
        .starting_with(&green, 0.25)
        .starting_with(&red, 0.75);
    let lattice = ChamberDeviceLattice::default()
        .origin([0.0, 0.0, 0.0])
        .shape([4, 4, 1]);
    let medium = chamber(ChamberDevice::default().lattice(lattice))
        .carrying(&nutrient, Medium::default().diffusion(0.1).initial(0.25))
        .carrying(&cue, Medium::default().diffusion(0.2).initial(0.75));
    model("named channels")
        .inside(medium)
        .inoculate(&reporter, [Founder::default().length(2.0)])
        .without_mechanics()
}

pub fn replay_demo() -> ModelBuilder {
    let reporter = species("Reporter");
    let grower = strain("cell")
        .grows(0.5)
        .divides_when(cell::length().greater_than(4.2))
        .dies_when(cell::x().less_than(-1.0))
        .starting_with(&reporter, 0.25);
    model("replay demo")
        .inoculate(&grower, [Founder::default().length(4.0)])
        .without_mechanics()
}

pub fn batch_model() -> ModelBuilder {
    model("batch model")
        .inoculate(
            &strain("cell").grows(0.2),
            [Founder::default().position([0.0, 0.0, 0.0]).length(4.0)],
        )
        .without_mechanics()
}

pub fn minimal_model() -> ModelBuilder {
    let grower = strain("cell")
        .grows(0.2)
        .divides_when(cell::length().at_least(4.0));
    model("minimal model").inoculate(
        &grower,
        [Founder::default().position([0.0, 0.0, 0.0]).length(3.0)],
    )
}

pub fn culture_dish() -> ModelBuilder {
    let founders = (0..5).map(|index| {
        let angle = 2.0 * PI * f64::from(index) / 5.0;
        Founder::default()
            .position([10.0 * angle.cos(), 10.0 * angle.sin(), 0.0])
            .direction([angle.cos(), angle.sin(), 0.0])
            .length(3.0 + 0.2 * f64::from(index))
    });
    let ecoli = strain("E. coli")
        .with_radius(0.5)
        .grows(1.0)
        .divides_at(uniform(3.2, 3.8));
    model("culture dish")
        .inside(dish(DishDevice::default().radius(30.0).height(2.0)))
        .inoculate(&ecoli, founders)
}

pub fn biophysics() -> ModelBuilder {
    let grower = strain("cell")
        .with_radius(0.5)
        .grows(1.0)
        .divides_at(uniform(3.5, 4.0));
    model("biophysics basics").inoculate(&grower, [Founder::default().length(3.5)])
}

pub fn conjugation() -> ModelBuilder {
    let grower = |name: &str| {
        strain(name)
            .with_radius(0.4)
            .grows(1.0)
            .divides_after_adding(normal(1.9, 0.45).at_least(0.1))
    };
    let donor = grower("donor");
    let transconjugant = grower("transconjugant");
    let recipient = grower("recipient").becomes(
        &transconjugant,
        on_contact_with([&donor, &transconjugant], 0.1),
    );
    let at = |x: f64| [Founder::default().position([x, 0.0, 0.0]).length(1.9)];
    model("conjugation")
        .inoculate(&recipient, at(-5.0))
        .inoculate(&donor, at(5.0))
        .inoculate(&transconjugant, [])
}

pub fn plasmid_segregation() -> ModelBuilder {
    let copies = 10.0;
    let a = property("A copies");
    let b = property("B copies");
    let a_fraction = species("A fraction");
    let b_fraction = species("B fraction");
    let holder = |name: &str| {
        strain(name)
            .with_radius(0.5)
            .grows(1.0)
            .divides_at(uniform(3.5, 4.0))
            .partitioning([&a, &b])
            .reports(&a_fraction, &a / copies)
            .reports(&b_fraction, &b / copies)
    };
    let only_a = holder("A only");
    let only_b = holder("B only");
    let mixed = holder("both plasmids")
        .starting_with(&a, 5.0)
        .starting_with(&b, 5.0)
        .becomes(&only_a, when(b.equals(0.0)))
        .becomes(&only_b, when(a.equals(0.0)));
    model("plasmid segregation")
        .inoculate(&mixed, [Founder::default().length(3.5)])
        .inoculate(&only_a, [])
        .inoculate(&only_b, [])
}

pub fn gene_expression() -> ModelBuilder {
    let grower = strain("cell")
        .with_radius(0.5)
        .grows(1.0)
        .divides_at(uniform(3.0, 3.5))
        .expresses(&species("protein"), 2.0);
    model("gene expression constitutive").inoculate(&grower, [Founder::default().length(3.5)])
}

/// A quorum-sensing clock in a trap, after Danino and others.
pub fn danino_clock() -> ModelBuilder {
    let trap = [120.0, 30.0, 6.0];
    let clock_rate = 25.0;
    let ahl = signal("AHL");
    let nutrient = signal("nutrient");
    let luxi = species("LuxI");
    let aiia = species("AiiA");
    let gfp = species("GFP");

    let sensed = max(&ahl, 0.0);
    let sensed_cubed = sensed.to_the(3.0);
    let hill = &sensed_cubed / (n(64.0) + &sensed_cubed);
    let activated = n(clock_rate) * (n(0.02) + n(8.0) * hill);
    let decaying =
        |protein: &Species, rate: f64| &activated - n(clock_rate * rate) * max(protein, 0.0);

    let clock = strain("clock")
        .with_radius(0.5)
        .grows(monod(&nutrient, 1.0, 5.0))
        .consumes(&nutrient, growth_yield(0.5))
        .expresses(&luxi, decaying(&luxi, 1.2))
        .expresses(&aiia, decaying(&aiia, 0.3))
        .expresses(&gfp, decaying(&gfp, 0.5))
        .secretes(&ahl, n(clock_rate * 8.0) * max(&luxi, 0.0) * cell::volume())
        .degrades(&ahl, n(clock_rate * 1.0) * max(&aiia, 0.0))
        .divides_at(uniform(3.2, 3.8))
        .inheriting([&luxi, &aiia, &gfp], noisy(0.9, 1.1))
        .starting_with(&luxi, uniform(0.0, 0.2))
        .starting_with(&aiia, uniform(0.0, 0.2))
        .starting_with(&gfp, 0.0);
    let chip = layout(trap_layout(trap, 40.0, 240.0))
        .carrying(&ahl, Medium::default().diffusion(10_000.0))
        .carrying(
            &nutrient,
            Medium::default().diffusion(20.0).inlet(10.0).initial(10.0),
        )
        .removing_cells_where(abs(cell::y() - 120.0).greater_than(40.0))
        .resolved_at([4.0, 4.0, 3.0]);
    model("danino clock")
        .inside(chip)
        .inoculate(
            &clock,
            [Founder::default()
                .position([40.0 + trap[0] - 5.0, 120.0, trap[2] * 0.5])
                .length(3.5)],
        )
        .mechanics(Mechanics::default())
        .resolving_flow_every(400, FlowFeedback::default())
        .refreshing_degradation_every(10, 4.0)
}

/// A channel with pillars that a biofilm grows on.
pub fn pillar_channel() -> ModelBuilder {
    let half_height = 3.0;
    let half_length = 120.0;
    let pillars = [
        [-20.0, -60.0],
        [20.0, -60.0],
        [0.0, 0.0],
        [-20.0, 60.0],
        [20.0, 60.0],
    ];
    let founder_sites = [[-20.0, -46.0], [20.0, -46.0], [0.0, 14.0]];
    let device = ChamberDevice::default()
        .boxes([ChamberDeviceBox::default()
            .center([0.0, 0.0, 0.0])
            .half_extents([40.0, half_length, half_height])
            .allowed_region(AllowedRegion::Inside)])
        .cylinders(pillars.map(|[x, y]| {
            ChamberDeviceCylinder::default()
                .center([x, y, 0.0])
                .radius(10.0)
                .half_height(half_height + 1.0)
                .allowed_region(AllowedRegion::Outside)
        }))
        .lattice(
            ChamberDeviceLattice::default()
                .origin([-42.0, -118.0, -4.5])
                .shape([22, 60, 4])
                .spacing([4.0, 4.0, 3.0]),
        )
        .walls_block_signals(true)
        .ports([
            Port::default().side(Face::YLower).speed(20.0),
            Port::default().side(Face::YUpper),
        ]);
    let nutrient = signal("nutrient");
    let biofilm = strain("biofilm")
        .with_radius(0.5)
        .grows(monod(&nutrient, 1.0, 5.0))
        .consumes(&nutrient, growth_yield(0.5))
        .divides_at(uniform(3.2, 3.8))
        .anchoring();
    let channel = chamber(device)
        .carrying(
            &nutrient,
            Medium::default().diffusion(40.0).inlet(10.0).initial(10.0),
        )
        .removing_cells_where(abs(cell::y()).greater_than(half_length - 10.0));
    model("pillar channel")
        .inside(channel)
        .inoculate(
            &biofilm,
            founder_sites.map(|[x, y]| {
                Founder::default()
                    .position([x, y, 0.0])
                    .direction([0.0, 1.0, 0.0])
                    .length(3.5)
                    .fixed(true)
            }),
        )
        .mechanics(Mechanics::default())
        .resolving_flow_every(100, FlowFeedback::default())
}

/// A cell that makes a signal, takes it up, and reads it.
pub fn signaling() -> ModelBuilder {
    let site_volume = 64.0;
    let carried = signal("signal");
    let inside = species("signal inside");
    let uptake = n(0.1) * (&carried - &inside) * cell::surface_area();
    let plane = |y: f64, normal: f64| {
        ChamberDevicePlane::default()
            .point([0.0, y, 0.0])
            .inward_normal([0.0, normal, 0.0])
    };
    let device = ChamberDevice::default()
        .planes([plane(-16.0, 1.0), plane(16.0, -1.0)])
        .lattice(
            ChamberDeviceLattice::default()
                .origin([-128.0, -18.0, -8.0])
                .shape([64, 10, 12])
                .spacing([4.0, 4.0, 4.0]),
        );
    let channel = chamber(device)
        .carrying(&carried, Medium::default().diffusion(10.0))
        .solving(SignalSolver::default().absolute_tolerance(1e-12));
    let maker = strain("cell")
        .with_radius(0.5)
        .divides_at(uniform(2.5, 3.0))
        .grows(2.0)
        .expresses(&inside, n(1.0) + &uptake / site_volume)
        .consumes(&carried, &uptake);
    model("signaling single_gene")
        .inside(channel)
        .inoculate(&maker, [Founder::default().length(3.5)])
}

pub fn simbol_circuits() -> ModelBuilder {
    let gfp = species("GFP");
    let grower = strain("cell")
        .with_radius(0.5)
        .grows(1.0)
        .divides_at(uniform(3.5, 3.505))
        .starting_with(&gfp, 1.0)
        .expresses(&gfp, n(1.0) - n(0.05) * &gfp);
    model("simbol bba_0001").inoculate(&grower, [Founder::default().length(3.0)])
}
