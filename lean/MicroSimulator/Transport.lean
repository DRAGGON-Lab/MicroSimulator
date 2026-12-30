module

public import MicroSimulator.Transport.Equation
public import MicroSimulator.Transport.Crowding
public import MicroSimulator.Transport.Reservoir
public import MicroSimulator.Transport.Scheme.Limiter
public import MicroSimulator.Transport.Scheme.FaceFlux
public import MicroSimulator.Transport.Scheme.Lattice
public import MicroSimulator.Transport.Scheme.TimeStep
public import MicroSimulator.Transport.Scheme.Stability
public import MicroSimulator.Transport.Scheme.Consistency
public import MicroSimulator.Transport.Scheme.Laid
public import MicroSimulator.Transport.Scheme.LaidLattice
public import MicroSimulator.Transport.Scheme.LaidSides
public import MicroSimulator.Transport.Scheme.Levels
public import MicroSimulator.Transport.Scheme.Exchanged
public import MicroSimulator.Transport.Scheme.Greatest
public import MicroSimulator.Transport.Scheme.Burst
public import MicroSimulator.Transport.Scheme.SideDefect
public import MicroSimulator.Transport.Scheme.Convergence
public import MicroSimulator.Transport.Scheme.Jacobi
public import MicroSimulator.Transport.Scheme.Limited
public import MicroSimulator.Transport.Scheme.Relaxed
public import MicroSimulator.Transport.Scheme.LimitedSolve
public import MicroSimulator.Transport.Scheme.LimitedLaid
public import MicroSimulator.Transport.Scheme.LatticeStep
public import MicroSimulator.Transport.Evolution.Reacting
public import MicroSimulator.Transport.Evolution.Stretches
public import MicroSimulator.Transport.Evolution.Cutoff
public import MicroSimulator.Transport.Evolution.Nearby
public import MicroSimulator.Transport.Evolution.WeakLaw
public import MicroSimulator.Transport.Evolution.WeakBlocks
public import MicroSimulator.Transport.Evolution.WeakContinuity
public import MicroSimulator.Transport.Evolution.WeakExistence
public import MicroSimulator.Transport.Evolution.Limits
public import MicroSimulator.Transport.Evolution.Clocked
public import MicroSimulator.Transport.Signals.Amounts
public import MicroSimulator.Transport.Signals.Uptake
public import MicroSimulator.Transport.Signals.Positive
public import MicroSimulator.Transport.Signals.Cut
public import MicroSimulator.Transport.Signals.Solutes
public import MicroSimulator.Transport.Signals.Apart
public import MicroSimulator.Transport.Signals.Flows
public import MicroSimulator.Transport.Signals.Diffusing
public import MicroSimulator.Transport.Signals.Carried
public import MicroSimulator.Transport.Signals.Compared
public import MicroSimulator.Transport.Signals.Diverted
public import MicroSimulator.Transport.Signals.Bounded
public import MicroSimulator.Transport.Signals.Moving
public import MicroSimulator.Transport.Signals.Begun
public import MicroSimulator.Transport.Signals.Approached
public import MicroSimulator.Transport.Signals.Lines
public import MicroSimulator.Transport.Signals.Stepped
public import MicroSimulator.Transport.Signals.Slowed
public import MicroSimulator.Transport.Signals.Gradual
public import MicroSimulator.Transport.Signals.Settled
public import MicroSimulator.Transport.Signals.Level
public import MicroSimulator.Transport.Signals.Transported
public import MicroSimulator.Transport.Signals.Fed
public import MicroSimulator.Transport.Signals.Made
public import MicroSimulator.Transport.Signals.Overflow
public import MicroSimulator.Transport.Signals.Inside
public import MicroSimulator.Transport.Signals.Steep

/-!
# Transport

The transport of solutes: the advection-diffusion-reaction equation, how fast a solute diffuses
among cells, and the scheme on the grid that conserves and keeps concentrations from going negative.

The scheme approaches the equation where the solution is smooth up to the walls. `Laid` says what it
is for a grid to be laid over a region, and `LaidLattice` that the fluid sites of a lattice are.
`LaidSides` makes such a grid from what lies behind its sides. `Levels` bounds what a small error in
the levels at the ports does. `Stability` bounds how the errors of the steps add up, whatever the
grid, `Consistency` how far the differences between sites are from derivatives, and `Convergence`
puts the two together. `LimitedLaid` finds that the limited scheme is the first-order one with a
little less diffusion. `SideDefect` compares a run with a course that misses the fluxes a little, by
the squares of what it misses. `Exchanged` is a step of the reservoirs behind the ports beside one
of the sites, `Levels` bounds what an error of the levels does to a signal, and `Burst` what the
ports send into the grid in one step. `LimitedSolve` shows that sweeps solve a step of the limited
scheme where the flow carries little through each site in the step.

A signal that spreads while cells change it is described in two parts, and the first is the law of a
signal in a device. `WeakLaw` states a law of change against test fields, for any space of states,
and proves the inequality from which the balance of energy follows. `WeakContinuity` proves that
what changes weakly is continuous in time, and `WeakExistence` that a law whose form controls the
gradient has a solution from every start. `WeakBlocks` cuts such a law into finitely many blocks of
time with a steady balance in each. `Solutes` is the space of concentrations with which a
device tests a signal, and `Apart` finds one that stands at any levels in ports kept apart. `Cut`
makes a test field of the positive part of a concentration. `Overflow` says what a flow draws from
the reservoirs behind the ports and what runs over, and `Fed` what fresh liquid brings into them.
`Flows` is the space of flows that may carry a signal: those of finite energy that make nothing of a
uniform concentration. `Diffusing` says how a signal may diffuse, from place to place and from time
to time, and `Carried` states what a signal is in such a flow. `Compared` proves that no signal
appears from nowhere, so two signals are never farther apart than their starts and what was made of
them explain, and `Bounded` that a signal stays within the bounds of its start, its ports and what
is made of it. `Diverted` compares signals that two flows carry, and `Slowed` signals that diffuse
differently. `Begun` finds a signal in every bounded flow, and `Approached` in every flow, as the
limit of signals in bounded ones. `Stepped` does so where the levels of the ports change in steps,
in each of which `Moving` has a concentration follow them at a bounded rate. `Gradual` finds such
steps in all levels that change gradually but at some times, as functions made of `Lines` do.
`Settled` proves that a signal hardly moves in a short moment. `Level` concludes that what enters
through ports does not raise the amount of a signal, if it is counted from the highest level of the
ports.

The second part is what cells do to it. `Reacting` proves that what spreads and reacts has one
course from each start. `Stretches` joins two stretches of time. `Amounts` measures signals by their
amount, which is what cells read, `Limits` extends a law to all fields with a finite amount,
`Clocked` compares what starts at near times where a law depends on the clock, and `Transported`
proves that the law of a signal is one of spreading in this sense. `Made` finds a signal that reacts
to what stands at each place, and `Steep` bounds gradients alike for all flows. `Uptake` proves that
what cells take up varies smoothly even where a signal runs out, `Positive` holds the facts about
fields that are not negative, `Cutoff` proves that a bound on solutions makes them last, and
`Nearby` that near starts and near rates give near solutions.
-/
