use microsimulator::model::*;

pub fn build() -> ModelBuilder {
    let a = species("A").with_cell_adhesion(
        CellAdhesion::default()
            .half_density(0.25)
            .binding_rate(10.0)
            .strength(1.0),
    );
    let producer = strain("producer").expresses(&a, 1.0);
    model("cell-adhesion").inoculate(
        &producer,
        [
            Founder::default().position([0.0, 0.0, 2.0]),
            Founder::default().position([0.0, 1.0, 2.0]),
        ],
    )
}
