import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    a = (
        ms.Species("A")
        .with_cell_adhesion(
            ms.CellAdhesion(half_density=0.25, binding_rate=10, strength=1),
        )
    )
    producer = ms.Strain("producer").expresses(a, 1)
    return (
        ms.Model.builder("cell-adhesion")
        .on(context.on)
        .seed(context.seed)
        .inoculate(
            producer,
            [ms.Founder(position=(0, 0, 2)), ms.Founder(position=(0, 1, 2))],
        )
        .build()
    )
