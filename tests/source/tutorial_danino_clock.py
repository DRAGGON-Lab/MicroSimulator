import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    luxi = ms.Species("LuxI")
    ahl = ms.Signal("AHL")
    aiia = ms.Species("AiiA")
    gfp = ms.Species("GFP")
    clock = (
        ms.Strain("clock")
        .grows(ms.monod(nutrient, rate=1, half=5))
        .expresses(
            luxi,
            25 * (0.02 + 8 * (ms.max(ahl, 0) ** 3 / (64 + ms.max(ahl, 0) ** 3))) - 30 * ms.max(luxi, 0),
        )
        .expresses(
            aiia,
            25 * (0.02 + 8 * (ms.max(ahl, 0) ** 3 / (64 + ms.max(ahl, 0) ** 3))) - 7.5 * ms.max(aiia, 0),
        )
        .expresses(
            gfp,
            25 * (0.02 + 8 * (ms.max(ahl, 0) ** 3 / (64 + ms.max(ahl, 0) ** 3))) - 12.5 * ms.max(gfp, 0),
        )
        .consumes(nutrient, ms.growth_yield(0.5))
        .secretes(ahl, 200 * ms.max(luxi, 0) * ms.cell.volume)
        .degrades(ahl, 25 * ms.max(aiia, 0))
        .divides_at(ms.uniform(3.2, 3.8))
        .inheriting([luxi, aiia, gfp], ms.uniform(0.9, 1.1))
        .starting_with(luxi, ms.uniform(0, 0.2))
        .starting_with(aiia, ms.uniform(0, 0.2))
        .starting_with(gfp, 0)
    )
    device = (
        ms.Layout(
            boxes=[((0, 0, 0), (40, 240, 6)), ((40, 105, 0), (160, 135, 6))],
            size=(160, 240),
            ports=[ms.Port(speed=20), ms.Port(side=ms.GridFace.Y_UPPER)],
        )
        .carrying(ahl, ms.Medium(diffusion=10000))
        .carrying(nutrient, ms.Medium(diffusion=20, inlet=10, initial=10))
        .removing_cells_where(ms.abs(ms.cell.y - 120) > 40)
        .resolved_at((4, 4, 3))
    )
    return (
        ms.Model.builder("danino clock")
        .on(context.on)
        .seed(context.seed)
        .inside(device)
        .inoculate(clock, [ms.Founder(position=(155, 120, 3))])
        .resolving_flow_every(400)
        .refreshing_degradation_every(10)
        .build()
    )
