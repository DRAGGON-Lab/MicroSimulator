# ADR 0034: a cell's length yields to its axial load

- Status: accepted
- Date: 2026-12-02

## Context

Confined *E. coli* press on what holds them with forces of a tenth of a micronewton and more, and their growth stalls near there. Contacts are linear springs of about ten thousand piconewtons per micrometer ([ADR 0026](0026-contact-dynamics.md)), the measured stiffness of a cell pressed across its width. A rigid rod under a stall load would overlap its neighbors by micrometers, so loads of that size could not be stated, and a model could match an experiment only in the ratio of its stall load to what resists its cells.

Cells under such loads are not rigid along their length. They shorten by a tenth to a quarter and recover within minutes of release, and they go on making wall while they are held.

## Decision

**A cell has a length at rest, and its length is that less what its load presses out.** The world keeps each cell's `compression`, its length at rest less its length. With axial stiffness `K`, a cell under axial load `F` has length `R / (1 + F / K)`. That is `R (1 - F / K)`, the elastic rod, for loads well below `K`, and unlike the rod it leaves the cell a length under any load, which [a model needs to be well posed](../well-posedness.md).

**The length at rest is what grows.** It elongates at the cell's rate times the factor of its load response. A stalled cell therefore holds a compression, and a cell freed of its load recovers.

**The yield is part of a cell's response in the solve.** Over a substep the rate of change of a cell's length falls by `L / (K dt)` per unit of load, for the length `L` as the substep begins, measured from the load its compression holds as the substep begins. The term is linear and decreasing in the load, as the linear load response is, so each substep stays a bounded convex problem and needs no new rows. When a substep is accepted, the length at rest advances by the growth the solve found and the compression is what remains over the new length.

**The default stiffness is a micronewton**, from the wall modulus that Tuson and colleagues fitted to *E. coli* in gels, a wall four nanometers thick, and a cell a micrometer wide.

## Consequences

- Stall loads and stiffnesses can be stated in the units they are measured in.
- A step is exact for a steady load and first order in the growth of a step: the length at rest that a substep adds is compressed from the next substep on.
- Compression is state: a checkpoint stores it, and daughters share their parent's in proportion to their lengths.
- A cell's width does not yield. Squeezing across the axis is the contact compliance alone.
- The law by which elongation falls with load is not measured for bacteria. A model states it.
