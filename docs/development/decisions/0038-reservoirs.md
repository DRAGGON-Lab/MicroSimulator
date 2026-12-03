# ADR 0038: reservoirs and what transport carries through a boundary

- Status: accepted
- Date: 2026-12-03

## Context

A fixed boundary holds a stated concentration outside a face of the grid ([ADR 0006](0006-grid-signaling.md)), which stands for a supply that nothing depletes. Experiments also run from finite volumes: a chemostat that a feed dilutes, a syringe that empties, a loop that returns what leaves the device. The medium such a volume supplies changes with what the device takes from it and returns to it.

A balance for that volume needs the amount of each signal that crossed each port during a step. Transport did not report it. Recomputing it outside the step from the levels before and after cannot recover it where reactions and cells also change the grid, and a second calculation of the fluxes would not equal the one the step made.

## Decision

**Every transport step reports what it carried through each boundary region.** For each fixed face and each of its patches, the report gives the amount of each signal that entered the grid: the diffusive flux toward or from the boundary's concentration and the advective flux of the face's velocity. Both are evaluated from the levels the step's integration used: those before the step for forward Euler, those after it for backward Euler, and the mean of the two for Crank-Nicolson. The sum is made in binary64 from the levels each backend returns, so it is one calculation on every backend. It is always reported, which also gives every run a ledger of what its inlets supplied.

**A reservoir is a well-mixed volume that a layout's ports open onto.** Its concentrations are the boundary values of its ports, whichever way they flow. After each step it takes what the step's transport reported for its ports, adds what its feed brought, and loses to an overflow, at its own composition, whatever arrived beyond its volume. Its volume is therefore constant and finite. A supply that nothing depletes is a port that states its media. [Transport](../../engine/transport.md#reservoirs) gives the update.

**A reservoir's change follows the step that produced it.** The boundary values of a step are the reservoir's concentrations at the step's start. An update solved together with the grid would be second order in the time step and would join every port's sites to one unknown, which no backend's transport solve has.

**A step that would overdraw a reservoir is refused before anything advances.** That is a step whose ports draw more than the feed and the other ports bring in, or one that could take more than half of what a reservoir holds through its ports. A concentration then never falls below zero, and a refused step leaves the model as it was.

**Reservoir concentrations are state of the model.** A checkpoint records them and each step reports them.

## Consequences

- A device and a reservoir it recirculates through keep their total of every signal to the tolerance of the transport solve, because the amount the reservoir gains is the amount the grid lost. This is a test.
- A reservoir is first order in the time step. One small enough to turn over within a step needs a shorter step, and the half-volume rule refuses the steps that would be worst.
- A reservoir holds signals only. Cells that leave through a port are removed and do not return through another.
- Only the ports of a layout open onto a reservoir. A device whose flow runs along one axis keeps its stated inlet and outlet concentrations.
