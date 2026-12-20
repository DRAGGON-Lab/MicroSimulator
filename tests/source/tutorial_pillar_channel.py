import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    biofilm = (
        ms.Strain("biofilm")
        .grows(ms.monod(nutrient, rate=1, half=5))
        .consumes(nutrient, ms.growth_yield(0.5))
        .divides_at(ms.uniform(3.2, 3.8))
        .anchoring()
    )
    device = (
        ms.Chamber(
            boxes=[ms.BoxConstraintInit(
                half_extents=(40, 120, 3),
                allowed_region=ms.ConstraintRegion.INSIDE,
            )],
            cylinders=[
                ms.CylinderConstraintInit(center=(-20, -60, 0), radius=10, half_height=4),
                ms.CylinderConstraintInit(center=(20, -60, 0), radius=10, half_height=4),
                ms.CylinderConstraintInit(radius=10, half_height=4),
                ms.CylinderConstraintInit(center=(-20, 60, 0), radius=10, half_height=4),
                ms.CylinderConstraintInit(center=(20, 60, 0), radius=10, half_height=4),
            ],
            lattice=ms.Lattice(origin=(-42, -118, -4.5), shape=(22, 60, 4), spacing=(4, 4, 3)),
            walls_block_signals=True,
            ports=[ms.Port(speed=20), ms.Port(side=ms.GridFace.Y_UPPER)],
        )
        .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10))
        .removing_cells_where(ms.abs(ms.cell.y) > 110)
    )
    return (
        ms.Model.builder("pillar channel")
        .on(context.on)
        .seed(context.seed)
        .inside(device)
        .inoculate(biofilm, [
            ms.Founder(position=(-20, -46, 0), direction=(0, 1, 0), fixed=True),
            ms.Founder(position=(20, -46, 0), direction=(0, 1, 0), fixed=True),
            ms.Founder(position=(0, 14, 0), direction=(0, 1, 0), fixed=True),
        ])
        .resolving_flow_every(100)
        .build()
    )
