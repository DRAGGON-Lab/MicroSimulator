import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    cell_ = (
        ms.Strain("cell")
        .grows(0.4)
        .divides_when(ms.cell.volume > 3)
    )
    waste = ms.Signal("waste")
    device = (
        ms.Chamber(
            planes=[
                ms.PlaneConstraintInit(point=(0, 0, 0), inward_normal=(0, 0, 1)),
                ms.PlaneConstraintInit(
                    point=(0, 0, 1.2),
                    inward_normal=(0, 0, -1),
                    coefficient=0.5,
                ),
            ],
            spheres=[ms.SphereConstraintInit(
                center=(0, 0, 0.5),
                radius=25,
                allowed_region=ms.ConstraintRegion.INSIDE,
            )],
            boxes=[ms.BoxConstraintInit(center=(8, 0, 0.5), half_extents=(1, 4, 1))],
            cylinders=[ms.CylinderConstraintInit(center=(-8, 0, 0.5), radius=2, half_height=1)],
            lattice=ms.Lattice(origin=(-16, -16, 0), shape=(16, 16, 1), spacing=(2, 2, 1.2)),
            walls_block_signals=True,
        )
        .carrying(waste, ms.Medium(diffusion=50))
    )
    return (
        ms.Model.builder("walled-chamber")
        .on(context.on)
        .seed(context.seed)
        .inside(device)
        .inoculate(cell_, [ms.Founder(position=(0, 0, 0.5))])
        .without_mechanics()
        .build()
    )
