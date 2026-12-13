# ADR 0033: adhesion as links that hold a pole and are solved with contact

- Status: accepted
- Date: 2026-12-02

[ADR 0040](0040-effective-mechanics.md) revises attachment groups, forces and event timing. The [mechanics chapter](../../engine/mechanics.md) gives the current equations.

## Context

Cells in a flow leave a surface when the fluid's force on them exceeds what holds them, and a simulator that is to predict detachment needs both forces in one balance. The fluid's force on each cell is part of the contact solve ([ADR 0026](0026-contact-dynamics.md)). What holds a cell was a flag: a fixed cell never moves, whatever pulls on it.

Explicit particle codes hold cells with spring or van der Waals forces integrated at steps of a microsecond or less, which a model that grows for hours cannot afford. Their attraction also has no kinetics: a cell is held or it is not. Measurements say otherwise. Attached *E. coli* leave a surface under shear forces far smaller than the force that ruptures their adhesion, cells held by one pole leave more readily than cells held by two, and a cell's adhesion strengthens with the time it has been in contact.

## Decision

**A link group is state of the world.** `WorldState` holds, for a pole of a cell, the point the links hold the end of the cell's centerline at and how many links there are (`Link` in `world_state.hpp`). A pole holds at most one group. A daughter keeps the group of the pole it inherits, a removed cell's groups go with it, and a checkpoint stores them.

**A group is three bounded rows of the contact solve.** A row of the solve states the least and the most its multiplier may be. A contact's bounds are zero and infinity. A link group has a row along each axis whose offset is the displacement of the pole's end from the point it is held at, whose compliance is that of its links together, and whose bounds are plus and minus the most they carry. The rows have no length lever, so the force of a link does not enter a cell's growth load and the solve stays a bounded convex problem. Because the solve is implicit, a link is stable at any step length.

**A group holds a point.** The rows act at the end of the centerline and carry no torque. A cell held by one pole turns into line with a flow about that pole, as a tethered cell does, and a cell held by both poles is held in direction too.

One row along the line from the pole to the point would not do. A row has one direction for a whole substep, so a link of no length, or a pull across the link, would meet no resistance until the next substep, and the cell would overshoot and break its link. Three rows resist a displacement in any direction within the substep that makes it.

**Links bind and let go at random, once per step.** `advance_links` (`cpp/core/links.cpp`) runs after the contact step. Each link of a group lets go with the probability its rate gives it over the step, by Bell's law at the force the group shares among its links, and a group that carried all that its links can lets go of them all. Each free site of a pole within reach of a wall binds with the probability of the binding rate. The draws are functions of the model's seed, the cell, the pole, and the time of the step, so a run repeats and resumes exactly.

**Adhesion belongs to the surface.** A model states it as `environment.surface.adhesion`, beside the surface's friction.

## Consequences

- Detachment follows from a force balance: a cell leaves when its links have let go, which the fluid's force on it hastens.
- The number of links a pole holds varies, so a cell held by one pole or by few links leaves sooner than one held by many, without a rule that says so.
- A surface with adhesion holds a cell against a force up to what its links carry, which the surface's friction alone does not: friction slows a cell and never stops it.
- Kinetics are resolved to one step. A step much longer than the mean life of a link resolves neither the order of events within it nor how load shifts as links let go.
- Cells do not link to each other.
- The rates of binding and letting go are not established by measurement for bacteria and are fitted.
