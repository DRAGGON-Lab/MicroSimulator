"""Microfluidic trap with constitutive adhesin production and first-order decay."""

import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    adhesin = ms.Species("B").with_cell_adhesion(
        half_density=0.05,
        binding_rate=3,
        unbinding_rate=1,
        strength=0.4,
        stiffness=8,
        sites=64,
    )
    e_coli = (
        ms.Strain("E. coli")
        .grows(ms.monod(nutrient, rate=1, half=5))
        .consumes(nutrient, ms.growth_yield(0.5))
        # Growth dilution is applied separately by the engine.
        .expresses(adhesin, 0.2 - 0.1 * adhesin)
        .divides_at(ms.uniform(3.2, 3.8))
    )
    device = (
        ms.Layout(
            boxes=[((0, 0, 0), (20, 120, 1.5)), ((20, 50, 0), (60, 70, 1.5))],
            size=(60, 120),
            ports=[ms.Port(speed=20), ms.Port(side=ms.GridFace.Y_UPPER)],
        )
        .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10))
        .removing_cells_where(ms.abs(ms.cell.y - 60) > 50)
        .resolved_at((2, 2, 0.75))
    )
    return (
        ms.Model.builder("microfluidic trap with adhesion")
        .on(context.on)
        .seed(context.seed)
        .inside(device)
        .inoculate(e_coli, [ms.Founder(position=(55, 60, 0.75))])
        .mechanics(ms.Mechanics(load=ms.linear_load(200)))
        .resolving_flow_every(5, ms.FlowFeedback(max_volume_fraction=0.5))
        .build()
    )
