import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    gfp = ms.Species("GFP")
    luxi = ms.Species("LuxI")
    recipient = (
        ms.Strain("recipient")
        .with_radius(0.45)
        .grows(0.3)
        .reports(gfp, 0)
        .divides_after_adding(3.5)
        .inheriting([luxi], ms.uniform(0.9, 1.1))
        .becomes(ms.Strain("donor"), ms.on_contact_with([ms.Strain("donor")], 1, 0.1))
    )
    ahl = ms.Signal("AHL")
    target = ms.Property("target")
    plasmids = ms.Property("plasmids")
    donor = (
        ms.Strain("donor")
        .with_radius(0.45)
        .grows(0.25)
        .expresses(luxi, 1.5)
        .secretes(ahl, 0.1 * luxi)
        .degrades(ahl, 0.05)
        .reports(gfp, ms.min(ahl, 1))
        .divides_when(ms.cell.length >= target, ms.Jitter.XYZ)
        .partitioning([plasmids])
        .anchoring()
        .dies_when(plasmids < 1)
        .starting_with(luxi, 0)
        .starting_with(plasmids, 8)
        .starting_with(target, ms.uniform(3.2, 3.8))
        .becomes(recipient, ms.when(plasmids == 0))
    )
    device = (
        ms.Layout(
            boxes=[((0, 0, 0), (100, 300, 10)), ((100, 100, 0), (185, 200, 1.65))],
            size=(185, 300),
            ports=[ms.Port(speed=20), ms.Port(side=ms.GridFace.Y_UPPER)],
        )
        .with_surface(ms.Surface(friction=0.002))
        .carrying(ahl, ms.Medium(diffusion=100))
    )
    return (
        ms.Model.builder("biopixel-donors")
        .on(context.on)
        .seed(context.seed)
        .inside(device)
        .inoculate(recipient, [
            ms.Founder(position=(120, 150, 0.8)),
            ms.Founder(position=(130, 155, 0.8), fixed=True),
        ])
        .inoculate(
            donor,
            [ms.Founder(position=(140, 145, 0.8), properties={plasmids: 4})],
        )
        .mechanics(ms.Mechanics(contact_stiffness=5000, load=ms.linear_load(8, 1)))
        .refreshing_degradation_every(5, 3)
        .build()
    )
