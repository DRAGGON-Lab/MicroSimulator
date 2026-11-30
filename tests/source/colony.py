import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    cell_ = (
        ms.Strain("cell")
        .with_radius(1)
        .grows(0.5)
        .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
    )
    device = ms.Dish(radius=60)
    return (
        ms.Model.builder("A colony in a dish")
        .on(context.on)
        .seed(context.seed)
        .resource_name("colony")
        .time_unit("h")
        .inside(device)
        .inoculate(cell_, [ms.Founder(), ms.Founder(
            position=(4, 0, 0),
            direction=(0, 1, 0),
            length=2.5,
            radius=0.75,
            fixed=True,
        )])
        .mechanics(ms.Mechanics(max_iterations=5000))
        .stepping_by(0.05)
        .build()
    )
