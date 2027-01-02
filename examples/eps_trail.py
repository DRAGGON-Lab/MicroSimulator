# A moving source deposits EPS indirectly through the liquid and then leaves.
# Run scripts/check_eps_trails.py for the contact-only, liquid-only and combined
# controls using this chamber. The extra direct route uses deposition_rate.

import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    eps = (
        ms.Signal("EPS")
        .with_coating(
            density=1,
            half_density=0.05,
            decay_rate=0.01,
            adsorption=ms.Adsorption(binding_rate=0.1, release_rate=1, saturation_density=0.5),
        )
        # Disable mechanical capture here to isolate the trail from attachment.
        .with_wall_adhesion(
            ms.Adhesion(binding_rate=0, strength=1),
            adsorption=ms.Adsorption(binding_rate=1, release_rate=0.05, saturation_density=0.5),
        )
    )
    source = ms.Strain("source").swims(2).secretes(eps, 0.1 * ms.cell.volume)
    channel = (
        ms.Layout(boxes=[((0, 0, 0), (20, 8, 2))], size=(20, 8))
        .carrying(eps, ms.Medium(diffusion=0.1))
        .removing_cells_where(ms.cell.x > 16)
        .resolved_at((0.5, 0.5, 0.5))
    )
    return (
        ms.Model.builder("EPS trail")
        .on(context.on)
        .seed(context.seed)
        .inside(channel)
        .inoculate(source, [ms.Founder(position=(3, 4, 0.5), length=2)])
        .build()
    )
