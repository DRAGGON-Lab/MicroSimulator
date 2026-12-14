import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    signal_inside = ms.Species("signal inside")
    signal_ = ms.Signal("signal")
    cell_ = (
        ms.Strain("cell")
        .grows(2)
        .expresses(
            signal_inside,
            1 + 0.1 * (signal_ - signal_inside) * ms.cell.surface_area / 64,
        )
        .consumes(signal_, 0.1 * (signal_ - signal_inside) * ms.cell.surface_area)
        .divides_at(ms.uniform(2.5, 3), ms.Jitter.XY)
    )
    device = (
        ms.Chamber(
            planes=[
                ms.PlaneConstraintInit(point=(0, -16, 0)),
                ms.PlaneConstraintInit(point=(0, 16, 0), inward_normal=(0, -1, 0)),
            ],
            lattice=ms.Lattice(origin=(-128, -18, -8), shape=(64, 10, 12), spacing=(4, 4, 4)),
        )
        .carrying(signal_, ms.Medium(diffusion=10))
        .integrating(ms.SignalIntegrationKind.CRANK_NICOLSON)
        .solving(ms.SignalSolveParameters(absolute_tolerance=1e-12))
    )
    return (
        ms.Model.builder("signaling single_gene")
        .on(context.on)
        .seed(context.seed)
        .inside(device)
        .inoculate(cell_, [ms.Founder()])
        .build()
    )
