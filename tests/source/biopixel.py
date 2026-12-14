import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    luxi = ms.Species("LuxI")
    recipient = (
        ms.Strain("recipient")
        .with_radius(0.45)
        .grows(0.3)
        .divides_after_adding(3.5)
        .inheriting([luxi], ms.uniform(0.9, 1.1))
        .becomes(ms.Strain("donor"), ms.on_contact_with([ms.Strain("donor")], 0.02))
    )
    ahl = ms.Signal("AHL")
    gfp = ms.Species("GFP")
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
        .division_orientation(ms.isotropic_turn(ms.uniform(-0.001, 0.001)))
        .divides_when(ms.cell.length >= target)
        .partitioning([plasmids])
        .anchoring()
        .dies_when(plasmids < 1)
        .starting_with(luxi, 0)
        .starting_with(plasmids, 8)
        .starting_with(target, ms.uniform(3.2, 3.8))
        .becomes(recipient, ms.when(plasmids == 0))
    )
    device = (
        ms.BiopixelTrap()
        .with_surface(ms.Surface(friction=0.002))
        .flowing(20)
        .carrying(ahl, ms.Medium(diffusion=100))
    )
    return (
        ms.Model.builder("biopixel-donors")
        .on(context.on)
        .seed(context.seed)
        .inside(device)
        .inoculate(
            recipient,
            [ms.Founder(position=(20, 0, 0.8)), ms.Founder(position=(30, 5, 0.8), fixed=True)],
        )
        .inoculate(donor, [ms.Founder(position=(40, -5, 0.8), properties={plasmids: 4})])
        .mechanics(ms.Mechanics(contact_stiffness=5000, load=ms.linear_load(8, 1)))
        .refreshing_degradation_every(5, 3)
        .build()
    )
