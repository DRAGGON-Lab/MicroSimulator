import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    recipient = (
        ms.Strain("recipient")
        .with_radius(0.4)
        .grows(1)
        .divides_after_adding(ms.normal(1.9, 0.45).at_least(0.1))
        .becomes(
            ms.Strain("transconjugant"),
            ms.on_contact_with([ms.Strain("donor"), ms.Strain("transconjugant")], 0.1),
        )
    )
    donor = (
        ms.Strain("donor")
        .with_radius(0.4)
        .grows(1)
        .divides_after_adding(ms.normal(1.9, 0.45).at_least(0.1))
    )
    transconjugant = (
        ms.Strain("transconjugant")
        .with_radius(0.4)
        .grows(1)
        .divides_after_adding(ms.normal(1.9, 0.45).at_least(0.1))
    )
    return (
        ms.Model.builder("conjugation")
        .on(context.on)
        .seed(context.seed)
        .division_orientation(ms.planar_turn(ms.uniform(-0.001, 0.001), (0, 0, 1)))
        .inoculate(recipient, [ms.Founder(position=(-5, 0, 0), length=1.9)])
        .inoculate(donor, [ms.Founder(position=(5, 0, 0), length=1.9)])
        .inoculate(transconjugant)
        .build()
    )
