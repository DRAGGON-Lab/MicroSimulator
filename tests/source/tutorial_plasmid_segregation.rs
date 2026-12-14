use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let a_fraction = species("A fraction");
    let a_copies = property("A copies");
    let b_fraction = species("B fraction");
    let b_copies = property("B copies");
    let both_plasmids = strain("both plasmids")
        .grows(1.0)
        .reports(&a_fraction, &a_copies / 10.0)
        .reports(&b_fraction, &b_copies / 10.0)
        .divides_at(uniform(3.5, 4.0), None)
        .partitioning([&a_copies, &b_copies])
        .starting_with(&a_copies, 5.0)
        .starting_with(&b_copies, 5.0)
        .becomes(&strain("A only"), when(b_copies.equals(0.0)))
        .becomes(&strain("B only"), when(a_copies.equals(0.0)));
    let a_only = strain("A only")
        .grows(1.0)
        .reports(&a_fraction, &a_copies / 10.0)
        .reports(&b_fraction, &b_copies / 10.0)
        .divides_at(uniform(3.5, 4.0), None)
        .partitioning([&a_copies, &b_copies]);
    let b_only = strain("B only")
        .grows(1.0)
        .reports(&a_fraction, &a_copies / 10.0)
        .reports(&b_fraction, &b_copies / 10.0)
        .divides_at(uniform(3.5, 4.0), None)
        .partitioning([&a_copies, &b_copies]);
    model("plasmid segregation")
        .division_orientation(planar_turn(uniform(-0.001, 0.001), [0.0, 0.0, 1.0]))
        .inoculate(&both_plasmids, [Founder::default()])
        .inoculate(&a_only, [])
        .inoculate(&b_only, [])
}
