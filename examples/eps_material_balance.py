# Closed chamber with one unit of EPS produced per unit time.
# The moving source leaves a contact trail, releases polymer into the fluid
# and sheds fragments. Mechanical capture is disabled to keep the source moving.

import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    eps = (
        ms.Signal("EPS")
        .with_coating(
            extends_reach=True,
            density=2,
            half_density=0.05,
            decay_rate=0,
            adsorption=ms.Adsorption(binding_rate=0.2, release_rate=0.6, saturation_density=0.5),
        )
        .with_wall_adhesion(
            ms.Adhesion(binding_rate=0, strength=1),
            adsorption=ms.Adsorption(binding_rate=1, release_rate=0.1, saturation_density=0.5),
            deposition_rate=2,
        )
        .with_aggregation(shedding_thickness=0.018, shedding_fraction=0.5)
    )
    channel = (
        ms.Layout(boxes=[((0, 0, 0), (20, 8, 2))], size=(20, 8))
        .carrying(eps, ms.Medium(diffusion=0.1))
        .resolved_at((0.5, 0.5, 0.5))
    )
    source = ms.Strain("source").swims(2).secretes(eps, 1)
    return (
        ms.Model.builder("EPS material balance")
        .on(context.on)
        .seed(context.seed)
        .inside(channel)
        .inoculate(source, [ms.Founder(position=(3, 4, 0.5), length=2)])
        .build()
    )
