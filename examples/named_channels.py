"""Two intracellular reporters and two extracellular signals, each with a name.

A species and a signal are declared by name, and a checkpoint of the model
records those names as the labels of its channels.
"""

from __future__ import annotations

import microsimulator as ms


def build(context: ms.ModelContext) -> ms.Model:
    green = ms.Species("Green reporter")
    red = ms.Species("Red reporter")
    nutrient = ms.Signal("Nutrient")
    cue = ms.Signal("Extracellular cue")

    cell = ms.Strain("cell").starting_with(green, 0.25).starting_with(red, 0.75)
    medium = (
        ms.Chamber(lattice=ms.Lattice(origin=(0.0, 0.0, 0.0), shape=(4, 4, 1)))
        .carrying(nutrient, ms.Medium(diffusion=0.1, initial=0.25))
        .carrying(cue, ms.Medium(diffusion=0.2, initial=0.75))
    )
    return (
        ms.Model.builder("named channels")
        .on(context.on)
        .seed(context.seed)
        .inside(medium)
        .inoculate(cell, [ms.Founder(length=2.0)])
        .without_mechanics()
        .build()
    )
