# Experimental CPU, seed 0. Pause near step 25 and toggle the five EPS states.
# Illustrative rates and geometry, with one founder near the floor and one mid-channel.

import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    mobile_eps = ms.Signal("EPS")
    eps = (
        mobile_eps.with_coating(
            extends_reach=True,
            density=1.0,
            half_density=0.05,
            decay_rate=0.1,
            adsorption=ms.Adsorption(binding_rate=0.1, release_rate=0.5, saturation_density=0.5),
        )
        # Illustrative linear law. The input is mobile EPS in µM.
        .with_viscosity(1 + 300 * mobile_eps)
        .with_wall_adhesion(
            ms.Adhesion(binding_rate=300, strength=1, stiffness=1, reach=0.35, sites=4),
            adsorption=ms.Adsorption(binding_rate=0.2, release_rate=0.05, saturation_density=0.5),
            deposition_rate=0.2,
        )
        .with_aggregation(
            shedding_thickness=0.01,
            shedding_fraction=0.5,
            adsorption=ms.Adsorption(binding_rate=0.2, release_rate=0.8, saturation_density=0.5),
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
        .secretes(eps, 1 * ms.cell.volume)
        .divides_at(ms.uniform(3.2, 3.8))
    )
    device = (
        ms.Layout(
            boxes=[((0, 0, 0), (10, 30, 2)), ((10, 10, 0), (20, 20, 2))],
            size=(20, 30),
            ports=[ms.Port(speed=5), ms.Port(side=ms.GridFace.Y_UPPER)],
        )
        .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10))
        .carrying(eps, ms.Medium(diffusion=0.1))
        .removing_cells_where(ms.abs(ms.cell.y - 15) > 12)
        .resolved_at((1, 1, 1))
    )
    return (
        ms.Model.builder("microfluidic trap with EPS fragments")
        .on(context.on)
        .seed(context.seed)
        .inside(device)
        .inoculate(
            e_coli,
            [
                ms.Founder(position=(15, 13, 0.5), length=2),
                ms.Founder(position=(11, 17, 1), length=2),
            ],
        )
        .mechanics(ms.Mechanics(load=ms.linear_load(200)))
        .resolving_flow_every(5, ms.FlowFeedback(max_volume_fraction=0.5))
        .stepping_by(0.01)
        .build()
    )
