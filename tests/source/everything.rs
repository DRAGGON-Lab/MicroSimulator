use microsimulator::documents::Named;
use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let nutrient = signal("nutrient");
    let copies = property("copies");
    let gfp = species("GFP");
    let extracellular_cue = signal("Extracellular cue");
    let ratio = species("ratio");
    let messages = property("messages");
    let a_pair = property("a pair");
    let e_coli_k_12 = strain("E. coli K-12")
        .with_radius(0.4)
        .grows(monod(&nutrient, 1.5, 2.0) * select(copies.greater_than(2.0), 0.5, 1.0))
        .expresses(&gfp, 4.0 / (4.0 + pow(&gfp, 2.0)) - -(-&gfp))
        .secretes(
            &extracellular_cue,
            exp(log(min(&gfp, 3.0) + 1.0)) + max(pow(2.0, &copies / 10.0), 0.0),
        )
        .consumes(&nutrient, growth_yield(0.5))
        .degrades(&extracellular_cue, max(abs(&gfp - 1.0), 0.0))
        .reports(&ratio, &copies / 10.0)
        .divides_after_adding(
            normal(1.9, 0.45)
                .at_least(0.1)
                .at_most(4.0),
        )
        .with_jitter(Jitter::Xyz)
        .splitting_at(uniform(0.4, 0.6))
        .reorienting(DivisionAxis::Across)
        .inheriting([&gfp], uniform(0.9, 1.1))
        .partitioning([&copies])
        .sharing([&messages])
        .reacts([Named::new(&messages, 1.0)], &copies * 0.5)
        .reacts(
            [Named::new(&messages, -2.0), Named::new(&a_pair, 1.0)],
            &messages * (&messages - 1.0),
        )
        .anchoring()
        .swims(cell::length() * 0.1)
        .tumbles_in_plane(select(copies.greater_than(1.0), 0.1, 1.0))
        .sticks_to(&strain("E. coli K-12"), 4.0)
        .sticks_to(&strain("other"), 1.5)
        .slows_diffusion(0.25)
        .sheds(&strain("matrix"), 0.5)
        .dies_when(
            cell::length().at_most(0.5).or(copies.not_equals(3.0)).and(copies.not_equals(5.0)),
        )
        .starting_with(&gfp, constant(1.0).at_least(0.0))
        .starting_with(&copies, 10.0)
        .becomes(
            &strain("other"),
            on_contact_with([&strain("other"), &strain("E. coli K-12")], 0.5, 0.2),
        )
        .becomes(&strain("other"), when(copies.less_than(1.0)));
    let other = strain("other")
        .grows(0.25)
        .reports(&ratio, 0.0)
        .chains(800.0);
    let matrix = strain("matrix");
    let device = layout(
        LayoutDevice::default()
            .boxes([
                LayoutDeviceBox::default().low([0.0, 0.0, 0.0]).high([40.0, 20.0, 2.0]),
                LayoutDeviceBox::default().low([40.0, 5.0, 0.0]).high([80.0, 15.0, 2.0]),
            ])
            .size([80.0, 20.0])
            .wall_thickness(2.0)
            .ports([
                Port::default()
                    .side(Face::XLower)
                    .low(0.0)
                    .high(20.0)
                    .speed(5.0)
                    .schedule(PortSchedule::default().times([1.0, 2.0]).values([8.0, 5.0]).ramp(true))
                    .media([Named::new(&nutrient, 10.0)]),
                Port::default().side(Face::XUpper),
            ])
            .resolved_flow(true),
    )
        .with_fluid(Fluid::default().viscosity(0.002))
        .with_surface(
            Surface::default()
                .friction(0.002)
                .adhesion(Adhesion::default()
                    .strength(4.0)
                    .binding_rate(2.0)
                    .unbinding_rate(0.1)
                    .force_scale(4.0)
                    .sites(3)),
        )
        .carrying(
            &nutrient,
            Medium::default()
                .diffusion(40.0)
                .inlet(pulse(1.0, 10.0, 2.0, 4.0))
                .outlet(0.5)
                .initial(1.0),
        )
        .carrying(
            &extracellular_cue,
            Medium::default()
                .diffusion(25.0)
                .inlet(MediumInlet::default().times([1.0, 2.0, 3.0]).values([1.0, 0.5, 0.0]).ramp(true)),
        )
        .removing_cells_where(abs(cell::y()).greater_than(30.0))
        .removing_cells_where(cell::z().greater_than(1.5))
        .resolved_at([2.0, 2.0, 1.0])
        .advecting(SignalAdvection::VanLeer)
        .solving(SignalSolver::default().max_iterations(500).absolute_tolerance(1.0e-9));
    model("Everything: a \"model\"")
        .resource_name("everything")
        .describing("States a little of everything.")
        .about(
            About::default().authors([
                Author::default().given_name("Ada".to_string()).family_name("Lovelace".to_string()),
            ]).license("CC0-1.0".to_string()).citations(["https://doi.org/10.1000/example".to_string()]),
        )
        .reference(Subject::Model, Qualifier::BqmodelIsDescribedBy, "https://doi.org/10.1000/example")
        .reference(Subject::Strain(&strain("E. coli K-12")), Qualifier::BqbiolHasTaxon, "https://identifiers.org/taxonomy:562")
        .reference(Subject::Species(&species("GFP")), Qualifier::BqbiolIs, "https://identifiers.org/uniprot:P42212")
        .inside(device)
        .inoculate(&e_coli_k_12, [
            Founder::default()
                .position([5.0, 10.0, 0.5])
                .direction([0.0, 1.0, 0.0])
                .length(2.5)
                .fixed(true)
                .species([Named::new(&gfp, 2.0)])
                .properties([Named::new(&copies, 8.0)]),
            Founder::default().position([12.5, 4.0, 0.5]),
        ])
        .inoculate(&other, [])
        .inoculate(&matrix, [])
        .mechanics(Mechanics::default().load(exponential_load(0.01)))
        .contact(Contact::default().overlap_tolerance(0.002).max_iterations(100))
        .solving_flow_to(0.00001, 50000)
        .refreshing_degradation_every(20, 3.0)
        .stepping_by(0.01)
}
