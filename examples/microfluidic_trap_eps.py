# Microfluidic trap with constitutive EPS production on the experimental CPU backend.
# In the desktop app, select the EPS signal to see the mobile fraction.

import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    mobile_eps = ms.Signal("EPS")
    eps = (
        mobile_eps.with_coating(
            density=1.0,
            half_density=0.05,
            decay_rate=0.1,
            adsorption=ms.Adsorption(binding_rate=0.1, release_rate=0.5, saturation_density=0.5),
        )
        # Illustrative linear law. The input is mobile EPS in µM.
        .with_viscosity(1 + 300 * mobile_eps)
        .with_wall_adhesion(
            ms.Adhesion(
                binding_rate=2, strength=0.4, stiffness=8, reach=0.35, sites=4, unbinding_rate=1
            ),
            adsorption=ms.Adsorption(binding_rate=0.2, release_rate=0.05, saturation_density=0.5),
        )
        .with_cell_adhesion(
            ms.Adhesion(binding_rate=3, strength=0.4, stiffness=8, sites=8, unbinding_rate=1),
            partners=ms.MatrixPartners.SAME_COATING,
        )
    )
    e_coli = (
        ms.Strain("E. coli")
        .grows(ms.monod(nutrient, rate=1, half=5))
        .consumes(nutrient, ms.growth_yield(0.5))
        # New material coats the producer before release into the fluid.
        .secretes(eps, 0.2 * ms.cell.volume)
        .divides_at(ms.uniform(3.2, 3.8))
    )
    device = (
        ms.Layout(
            boxes=[((0, 0, 0), (20, 120, 1.5)), ((20, 50, 0), (60, 70, 1.5))],
            size=(60, 120),
            ports=[ms.Port(speed=20), ms.Port(side=ms.GridFace.Y_UPPER)],
        )
        .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10))
        .carrying(eps, ms.Medium(diffusion=0.1))
        .removing_cells_where(ms.abs(ms.cell.y - 60) > 50)
        .resolved_at((2, 2, 0.75))
    )
    return (
        ms.Model.builder("microfluidic trap with EPS")
        .on(context.on)
        .seed(context.seed)
        .inside(device)
        .inoculate(e_coli, [ms.Founder(position=(55, 60, 0.75))])
        .mechanics(ms.Mechanics(load=ms.linear_load(200)))
        .resolving_flow_every(5, ms.FlowFeedback(max_volume_fraction=0.5))
        .build()
    )
