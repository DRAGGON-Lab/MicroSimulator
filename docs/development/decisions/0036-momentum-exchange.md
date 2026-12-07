# ADR 0036: momentum exchange between cells and the flow

- Status: accepted
- Date: 2026-12-03

## Context

A cell that the fluid passes feels the fluid's drag, and the fluid feels the opposite force. A model that solves its flow again as its colony moves returns that force to the fluid ([flow](../../engine/flow.md#cells-in-the-flow)). Four things had to be settled: what the solved velocity stands for where cells fill part of the volume, how the drag enters the solve, how crowding changes the drag on a rod, and how a fluid with inertia takes what the cells exert.

Codes that couple a particle solver to a fluid solver commonly solve for the fluid's own flux. Their continuity equation then carries the rate at which particles displace fluid, their pressure equation has to be given the particles' drag as well as their momentum equation, and the two solvers exchange forces between steps.

## Decision

**The solved velocity is that of fluid and cells together, by volume.** A cell grows from the medium it takes up, at the medium's density. Growth then turns a volume of fluid into the same volume of cell, and the velocity by volume has no divergence whatever the cells do. Continuity stays `D v = 0`. A term for displaced fluid was built and removed: with it, cells that drift with the flow lowered the pressure that drives it, because the solve then treated the fluid's flux alone as what the walls resist.

**The drag is implicit in velocity and pressure at once.** Each cell deposits its mean drag, which the fluid feels on its own velocity, and that drag times the velocity the cell read less the force it felt, which is the source. The drag is part of the momentum operator. The resolved solver finds velocity and pressure as one system whose pressure preconditioner is built from that operator ([ADR 0023](0023-mac-stokes.md)), and the shallow solver's pressure equation is that of the mobility the drag has lowered ([ADR 0022](0022-brinkman-flow.md)), so neither corrects a pressure found without the drag.

**The implicit drag is a cell's whole drag, whether or not the cell is free.** The source cancels it exactly for a cell that moves with the fluid once the flow has settled. A smaller implicit drag, fitted to how freely each cell moves, would follow a changing flow more closely between solves, and it would let the exchange between a held colony and the flow diverge. The whole drag is the largest response a cell can have, so the exchange contracts for any colony.

**Crowding adds a bed's drag, more across a rod than along it.** A sphere among others at volume fraction `f` has its drag raised by the factor `1 + k f / (1 - f)^3`, which with `k = 10` is the Kozeny-Carman relation. A rod takes the addition on the sphere of its own volume, times 1.13 along its axis and 1.72 across it. Those are the ratios to the sphere's coefficient of the coefficients Sanjeevi and Padding (2020) fitted to resolved flow through beds of spherocylinders four widths long, up to a volume fraction of 0.5. A shorter rod is raised in proportion to how far it is from a sphere. The relative velocity is the one by volume, which is the velocity those fits are stated against.

**A fluid with inertia keeps its momentum when the cells' drag changes.** A re-solve gives the fluid what the cells now exert, and the steps that follow carry it there ([ADR 0035](0035-inertial-flow.md)). The Stokes flow is found at once only where the fluid has no motion yet.

## Consequences

- Cells that move with the flow leave it unchanged, and a colony held in place raises the pressure by the force on it over the channel's cross-section in the shallow solver, and by that and the change in wall shear in the resolved one. Both are tests.
- The coupling lags by the interval between solves. Between solves a free cell resists a change in the flow as a held cell would, until the next solve cancels it.
- A solute is carried at the velocity by volume. Within a moving colony that exceeds the fluid's own flux by the cells' volume fraction times their velocity, which is small beside diffusion at the speeds colonies move.
- The crowding law extrapolates beyond a volume fraction of 0.5 and beyond rods four widths long. No closure is validated for a dense colony, and a measured permeability is the better guide to `hindrance`.
- A cell's torque from the fluid and the stress it adds to the fluid are not returned to the flow.
