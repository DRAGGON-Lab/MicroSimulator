import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    nutrient = ms.Signal("nutrient")
    copies = ms.Property("copies")
    gfp = ms.Species("GFP")
    extracellular_cue = ms.Signal("Extracellular cue")
    ratio = ms.Species("ratio")
    messages = ms.Property("messages")
    a_pair = ms.Property("a pair")
    e_coli_k_12 = (
        ms.Strain("E. coli K-12")
        .with_radius(0.4)
        .grows(ms.monod(nutrient, rate=1.5, half=2) * ms.select(copies > 2, 0.5, 1))
        .expresses(gfp, 4 / (4 + gfp ** 2) - -(-gfp))
        .secretes(
            extracellular_cue,
            ms.exp(ms.log(ms.min(gfp, 3) + 1)) + ms.max(2 ** (copies / 10), 0),
        )
        .consumes(nutrient, ms.growth_yield(0.5))
        .degrades(extracellular_cue, ms.max(ms.abs(gfp - 1), 0))
        .reports(ratio, copies / 10)
        .divides_after_adding(
            ms.normal(1.9, 0.45)
            .at_least(0.1)
            .at_most(4),
            ms.Jitter.XYZ,
        )
        .splitting_at(ms.uniform(0.4, 0.6))
        .reorienting(ms.DivisionAxis.ACROSS)
        .inheriting([gfp], ms.uniform(0.9, 1.1))
        .partitioning([copies])
        .sharing([messages])
        .reacts({messages: 1}, copies * 0.5)
        .reacts({messages: -2, a_pair: 1}, messages * (messages - 1))
        .anchoring()
        .swims(ms.cell.length * 0.1)
        .tumbles_in_plane(ms.select(copies > 1, 0.1, 1))
        .sticks_to(ms.Strain("E. coli K-12"), 4)
        .sticks_to(ms.Strain("other"), 1.5)
        .slows_diffusion(0.25)
        .sheds(ms.Strain("matrix"), 0.5)
        .dies_when(((ms.cell.length <= 0.5) | (copies != 3)) & (copies != 5))
        .starting_with(gfp, ms.Distribution(1).at_least(0))
        .starting_with(copies, 10)
        .becomes(
            ms.Strain("other"),
            ms.on_contact_with([ms.Strain("other"), ms.Strain("E. coli K-12")], 0.5, 0.2),
        )
        .becomes(ms.Strain("other"), ms.when(copies < 1))
    )
    other = (
        ms.Strain("other")
        .grows(0.25)
        .reports(ratio, 0)
        .chains(800)
    )
    matrix = ms.Strain("matrix")
    device = (
        ms.Layout(
            boxes=[((0, 0, 0), (40, 20, 2)), ((40, 5, 0), (80, 15, 2))],
            size=(80, 20),
            wall_thickness=2,
            ports=[
                ms.Port(
                    side=ms.GridFace.X_LOWER,
                    low=0,
                    high=20,
                    speed=5,
                    schedule=ms.PortSchedule(times=[1, 2], values=[8, 5], ramp=True),
                    media={nutrient: 10},
                ),
                ms.Port(side=ms.GridFace.X_UPPER),
            ],
            resolved_flow=True,
        )
        .with_fluid(ms.Fluid(viscosity=0.002))
        .with_surface(ms.Surface(friction=0.002, adhesion=ms.Adhesion(
            strength=4,
            binding_rate=2,
            unbinding_rate=0.1,
            force_scale=4,
            sites=3,
        )))
        .carrying(
            nutrient,
            ms.Medium(diffusion=40, inlet=ms.pulse(1, 10, 2, 4), outlet=0.5, initial=1),
        )
        .carrying(extracellular_cue, ms.Medium(
            diffusion=25,
            inlet=ms.InletSchedule(times=[1, 2, 3], values=[1, 0.5, 0], ramp=True),
        ))
        .removing_cells_where(ms.abs(ms.cell.y) > 30)
        .removing_cells_where(ms.cell.z > 1.5)
        .resolved_at((2, 2, 1))
        .advecting(ms.SignalAdvectionKind.VAN_LEER)
        .solving(ms.SignalSolveParameters(max_iterations=500, absolute_tolerance=1e-9))
    )
    return (
        ms.Model.builder("Everything: a \"model\"")
        .on(context.on)
        .seed(context.seed)
        .resource_name("everything")
        .describing("States a little of everything.")
        .about({
            "authors": [{"givenName": "Ada", "familyName": "Lovelace"}],
            "license": "CC0-1.0",
            "citations": ["https://doi.org/10.1000/example"],
        })
        .reference(
            "Model",
            "",
            "bqmodel:isDescribedBy",
            "https://doi.org/10.1000/example",
        )
        .reference(
            "Strain",
            "E. coli K-12",
            "bqbiol:hasTaxon",
            "https://identifiers.org/taxonomy:562",
        )
        .reference(
            "Species",
            "GFP",
            "bqbiol:is",
            "https://identifiers.org/uniprot:P42212",
        )
        .inside(device)
        .inoculate(e_coli_k_12, [
            ms.Founder(
                position=(5, 10, 0.5),
                direction=(0, 1, 0),
                length=2.5,
                fixed=True,
                species={gfp: 2},
                properties={copies: 8},
            ),
            ms.Founder(position=(12.5, 4, 0.5)),
        ])
        .inoculate(other)
        .inoculate(matrix)
        .mechanics(ms.Mechanics(
            overlap_tolerance=0.002,
            max_iterations=100,
            load=ms.exponential_load(0.01),
        ))
        .solving_flow_to(0.00001, 50000)
        .refreshing_degradation_every(20, 3)
        .stepping_by(0.01)
        .build()
    )
