# Two pairs sharing one EPS signal. Enable experimental_eps on the CPU context.

import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    adsorption = ms.Adsorption(
        binding_rate=0.1,
        release_rate=0.02,
        saturation_density=0.5,
    )
    adhesion = ms.Adhesion(
        binding_rate=2.0,
        unbinding_rate=0.05,
        sites=4,
        reach=0.05,
        stiffness=10.0,
        strength=0.6,
        force_scale=0.3,
    )
    mobile_eps = ms.Signal("EPS")
    eps = (
        mobile_eps.with_coating(
            density=1.0,
            half_density=0.05,
            decay_rate=0.01,
            adsorption=adsorption,
        )
        # Illustrative linear law. The input is mobile EPS in µM.
        .with_viscosity(1 + 300 * mobile_eps)
        .with_wall_adhesion(adhesion, adsorption=adsorption)
        .with_cell_adhesion(adhesion, partners=ms.MatrixPartners.SAME_COATING)
    )

    fast = ms.Strain("fast producer").secretes(eps, 0.1 * ms.cell.volume)
    slow = ms.Strain("slow producer").secretes(eps, 0.05 * ms.cell.volume)
    nonproducer = ms.Strain("nonproducer")

    device = (
        ms.Layout(
            boxes=[((0, 0, 0), (20, 60, 2))],
            size=(20, 60),
            ports=[ms.Port(speed=1.0), ms.Port(side=ms.GridFace.Y_UPPER)],
        )
        .carrying(eps, ms.Medium(diffusion=0.1, initial=0.0, inlet=0.0))
        .with_fluid(ms.Fluid(viscosity=0.001))
        .resolved_at((1, 1, 1))
    )

    # Left pair: two producers. Right pair: a producer and a nonproducer.
    # All four start bare. Even the nonproducer can adsorb mobile EPS.
    return (
        ms.Model.builder("EPS with matching coatings")
        .on(context.on)
        .seed(context.seed)
        .time_unit("min")
        .inside(device)
        .inoculate(
            fast,
            [
                ms.Founder(position=(5, 30, 0.5), length=2),
                ms.Founder(position=(15, 30, 0.5), length=2),
            ],
        )
        .inoculate(slow, [ms.Founder(position=(8, 30, 0.5), length=2)])
        .inoculate(nonproducer, [ms.Founder(position=(12, 30, 0.5), length=2)])
        .resolving_flow_every(1)
        .build()
    )
