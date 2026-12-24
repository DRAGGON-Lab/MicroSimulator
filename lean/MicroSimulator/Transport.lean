module

public import MicroSimulator.Transport.Equation
public import MicroSimulator.Transport.Limiter
public import MicroSimulator.Transport.FaceFlux
public import MicroSimulator.Transport.Crowding
public import MicroSimulator.Transport.Lattice
public import MicroSimulator.Transport.TimeStep
public import MicroSimulator.Transport.Jacobi
public import MicroSimulator.Transport.Limited
public import MicroSimulator.Transport.LatticeStep
public import MicroSimulator.Transport.Reservoir
public import MicroSimulator.Transport.Reacting
public import MicroSimulator.Transport.Amounts
public import MicroSimulator.Transport.Uptake
public import MicroSimulator.Transport.Positive
public import MicroSimulator.Transport.Cutoff
public import MicroSimulator.Transport.Nearby
public import MicroSimulator.Transport.WeakLaw
public import MicroSimulator.Transport.WeakContinuity
public import MicroSimulator.Transport.WeakExistence
public import MicroSimulator.Transport.Cut
public import MicroSimulator.Transport.Solutes
public import MicroSimulator.Transport.Carried
public import MicroSimulator.Transport.Compared
public import MicroSimulator.Transport.Stepped
public import MicroSimulator.Transport.Lines
public import MicroSimulator.Transport.Level
public import MicroSimulator.Transport.Limits
public import MicroSimulator.Transport.Clocked
public import MicroSimulator.Transport.Transported

/-!
# Transport

The transport of solutes: the advection-diffusion-reaction equation, how fast a solute diffuses
among cells, and the scheme on the grid that conserves and keeps concentrations from going negative.

A signal that spreads while cells change it is described in two parts, and the first is the law of a
signal in a device. `WeakLaw` states a law of change against test fields, for any space of states,
and proves the inequality from which the balance of energy follows. `WeakContinuity` proves that
what changes weakly is continuous in time, and `WeakExistence` that a law whose form controls the
gradient has a solution from every start. `Solutes` is the space of concentrations with which a
device tests a signal, and `Cut` makes a test field of the positive part of a concentration.
`Carried` proves that signals exist in any bounded flow, with ports, and `Stepped` that they do
where the levels of the ports move along lines but at finitely many times, which `Lines` finds in
functions that are made of lines. `Compared` proves that no
signal appears from nowhere, so two signals are never farther apart than their starts and what was
made of them explain. `Level` concludes that what enters through ports does not raise the amount of
a signal, if it is counted from the highest level of the ports.

The second part is what cells do to it. `Reacting` proves that what spreads and reacts has one
course from each start. `Amounts` measures signals by their amount, which is what cells read,
`Limits` extends a law to all fields with a finite amount, `Clocked` compares what starts at near
times where a law depends on the clock, and `Transported` proves that the law of a signal is one of
spreading in this sense. `Uptake` proves that what cells take up varies smoothly
even where a signal runs out, `Positive` holds the facts about fields that are not negative,
`Cutoff` proves that a bound on solutions makes them last, and `Nearby` that near starts and near
rates give near solutions.
-/
