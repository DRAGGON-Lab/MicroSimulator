import microsimulator as ms

def _strain(name: str, growth_rate: float,
            division: tuple[float, float],
            jitter: ms.Jitter = ms.Jitter.XY) -> ms.Strain:
    # A strain that grows at one rate and divides in a range of lengths.
    return ms.Strain(name).grows(growth_rate).divides_at(
        ms.uniform(*division), jitter)
