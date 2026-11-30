import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    cell_ = (
        ms.Strain("cell")
        .grows(0.2)
        .divides_at(4)
    )
    dye = ms.Signal("dye")
    device = (
        ms.Layout(
            boxes=[((0, 0, 0), (100, 60, 4)), ((40, 20, 0), (60, 40, 1.6))],
            size=(100, 60),
            wall_thickness=5,
            ports=[
                ms.LayoutPort(side=ms.GridFace.X_LOWER, low=10, high=50, speed=30, media={dye: 1}),
                ms.LayoutPort(side=ms.GridFace.X_UPPER, low=10, high=50),
            ],
            resolved_flow=True,
            flow_tolerance=0.00001,
        )
        .carrying(dye, ms.Medium(diffusion=400, outlet=0))
    )
    return (
        ms.Model.builder("two-port-layout")
        .on(context.on)
        .seed(context.seed)
        .inside(device)
        .inoculate(cell_, [ms.Founder(position=(50, 30, 0.8), fixed=True)])
        .mechanics(ms.Mechanics(flow_drift=True))
        .build()
    )
