# ADR 0035: inertia as steps of the resolved block solve

- Status: withdrawn; the engine has no flow with inertia
- Date: 2026-12-02

## Context

Resolved flow is the Stokes-Brinkman block system of [ADR 0023](0023-mac-stokes.md): momentum `A v + G p = f` with continuity `D v = 0`, solved by flexible GMRES. A fluid with density adds the rate of change of its momentum and the flux of momentum, `rho (dv/dt + div(v v))`.

In a microfluidic device the viscous time across a channel is far shorter than the time fluid takes to cross a site. A scheme that splits velocity from pressure, or that treats viscosity explicitly, would be held to the viscous time or would carry a splitting error at the long steps the flow allows. The flux of momentum makes the steady equations nonlinear and their linearisation nonsymmetric, which the momentum preconditioner, a conjugate-gradient solve, does not admit.

## Decision

**A fluid step is one block solve.** The step adds the fluid's inertia, `rho / (mu dt)` times the weight its time difference gives the new velocity, to the drag of every face. Viscosity, drag, pressure and continuity stay implicit and coupled, as in Stokes flow. The momentum operator stays symmetric and positive, and gains on its diagonal.

**The flux of momentum is explicit.** It is evaluated from velocities already known and moves to the right-hand side, with the velocities the time difference needs. The first step from a state is backward Euler. A later step of the same length is the second-order backward difference with the flux extrapolated from the two steps before.

**The flux is conservative and limited.** Each face's velocity is carried through the sides of its own staggered control volume, upwind with the van Leer increment of [ADR 0028](0028-limited-advection.md). The step length keeps the fastest fluid within half a spacing a step.

**Ports combine as in Stokes flow.** With the flux explicit, a step is linear in its port pressures. The basis of one solve per port ([ADR 0022](0022-brinkman-flow.md)) serves every step of one length, and each step adds one solve for what it inherits with every port at zero. No new kind of boundary is needed.

**Steady flow is marched to.** The same steps, continued until the velocity stops changing, give the steady flow at any Reynolds number the grid resolves.

**The state is the velocity, the velocity one step before, and that step.** Pressure is not state: each step solves for it whole.

## Consequences

- No step is limited by viscosity, and a fluid of zero density reproduces the Stokes solve.
- The step is limited by the speed of the fluid. A flow at a cell Reynolds number above about two wants a finer grid before a shorter step.
- The pressure preconditioner needs no change: the commutator is built from the momentum operator, which carries the inertia.
- A change of step length rebuilds the port basis, at one solve per port.
- Every step of one length has one operator, which a backend prepares once and keeps.
- Turbulence, free surfaces and non-Newtonian fluids are outside the model.
