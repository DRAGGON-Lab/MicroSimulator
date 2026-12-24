# ADR 0034: a cell's length yields to its axial load

- Status: accepted
- Date: 2026-12-02

## Context

Confined *E. coli* press on what holds them with forces of a tenth of a micronewton and more, and their growth stalls near there. Contacts are linear springs of about ten thousand piconewtons per micrometer ([ADR 0026](0026-contact-dynamics.md)), the measured stiffness of a cell pressed across its width. A rigid rod under a stall load would overlap its neighbors by micrometers, so loads of that size could not be stated, and a model could match an experiment only in the ratio of its stall load to what resists its cells.

Cells under such loads are not rigid along their length. They shorten by a tenth to a quarter and recover within minutes of release, and they go on making wall while they are held.

## Decision

**A cell has a length at rest, and its length is that less what its load presses out.** The world keeps each cell's `compression`, its length at rest less its length. With axial stiffness `K`, a cell under a steady axial load `F` comes to the length `R / (1 + F / K)`. That is `R (1 - F / K)`, the elastic rod, for loads well below `K`, and unlike the rod it leaves the cell a length under any load, which [a model needs to be well posed](../well-posedness.md).

**The compression follows the load with the delay of the fluid.** It changes at the rate `(L F / K - C) / tau`, for the compression `C`, the length `L`, and `tau = zeta (L + 2r) / (12 K)`, where `zeta` is the fluid's drag along the cell. A cell that shortens moves each part of itself toward its middle, at a speed in proportion to the distance, and the drag on that motion is a twelfth of the drag on the cell as a whole. Friction with walls is left out, so the delay is the shortest the cell can have.

A length that answered its load at once would not be one length. The push between two cells fades where their centerlines meet, so a cell that reaches deep into a neighbour is pressed less the longer it is, and [can rest at two lengths](../../../lean/MicroSimulator/Mechanics/Contact/Force/TwoLengths.lean). One neighbour is enough for a soft cell, and a stiff one needs many, whose number no check of a document bounds. With the delay the compression is state, as a cell's place is, and the load says only how fast it changes.

**The length at rest is what grows.** It elongates at the cell's rate times the factor of its load response. A stalled cell therefore holds a compression, and a cell freed of its load recovers.

**The yield is part of a cell's response in the solve.** Over a substep the rate of change of a cell's length falls by `L / (K (dt + tau))` per unit of load, for the length `L` as the substep begins, measured from the load its compression holds as the substep begins. The term is linear and decreasing in the load, as the linear load response is, so each substep stays a bounded convex problem and needs no new rows. When a substep is accepted, the length at rest advances by the growth the solve found and the compression is what remains over the new length.

**The default stiffness is a micronewton**, from the wall modulus that Tuson and colleagues fitted to *E. coli* in gels, a wall four nanometers thick, and a cell a micrometer wide.

## Consequences

- Stall loads and stiffnesses can be stated in the units they are measured in.
- A step is exact for a steady load and first order in the growth of a step: the length at rest that a substep adds is compressed from the next substep on.
- The delay is a few billionths of a second for a bacterium in water at the default stiffness, so it changes no result there. A freed cell keeps the share `tau / (dt + tau)` of its compression over a step.
- Compression is state: a checkpoint stores it, and daughters share their parent's in proportion to their lengths.
- A cell's width does not yield. Squeezing across the axis is the contact compliance alone.
- The law by which elongation falls with load is not measured for bacteria. A model states it.
