# A short secretion pulse makes fragments that can move, bind and dissolve.
# Run on experimental CPU with seed 0. Inspect model.matrix_state(ms.Signal("EPS")).

import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    eps = (
        ms.Signal("EPS")
        .with_coating(
            density=2,
            half_density=0.05,
            decay_rate=0,
            adsorption=ms.Adsorption(binding_rate=0.1, release_rate=0.1, saturation_density=0.5),
        )
        .with_wall_adhesion(
            ms.Adhesion(binding_rate=300, strength=1, stiffness=1, sites=4, reach=0.35),
            adsorption=ms.Adsorption(binding_rate=0.5, release_rate=0.1, saturation_density=0.5),
            deposition_rate=0.2,
        )
        .with_aggregation(
            shedding_thickness=0.01,
            shedding_fraction=0.5,
            adsorption=ms.Adsorption(binding_rate=0.2, release_rate=0.8, saturation_density=0.5),
        )
    )
    timer = ms.Species("timer")
    producer = ms.Strain("producer").expresses(timer, 1).secretes(eps, ms.max(0, 2 - 8 * timer))
    channel = (
        ms.Layout(
            boxes=[((0, 0, 0), (10, 30, 2))],
            size=(10, 30),
            ports=[ms.Port(speed=5), ms.Port(side=ms.GridFace.Y_UPPER)],
        )
        .carrying(eps, ms.Medium(diffusion=0.1))
        .resolved_at((1, 1, 1))
    )
    return (
        ms.Model.builder("EPS fragments in flow")
        .on(context.on)
        .seed(context.seed)
        .time_unit("s")
        .inside(channel)
        .inoculate(
            producer,
            [
                ms.Founder(position=(5, 8, 0.5), length=2, fixed=True),
                ms.Founder(position=(5, 14, 1), length=2, fixed=True),
            ],
        )
        .resolving_flow_every(5, ms.FlowFeedback(max_volume_fraction=0.5))
        .stepping_by(0.01)
        .build()
    )
