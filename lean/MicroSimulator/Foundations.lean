module

public import MicroSimulator.Foundations.Calculus
public import MicroSimulator.Foundations.Compact
public import MicroSimulator.Foundations.Coordinates
public import MicroSimulator.Foundations.CriticalValues
public import MicroSimulator.Foundations.FirstOrder
public import MicroSimulator.Foundations.Hats
public import MicroSimulator.Foundations.Integrates
public import MicroSimulator.Foundations.Iterated
public import MicroSimulator.Foundations.LateError
public import MicroSimulator.Foundations.Lipschitz
public import MicroSimulator.Foundations.LocallyLipschitz
public import MicroSimulator.Foundations.Nearest
public import MicroSimulator.Foundations.OneStep
public import MicroSimulator.Foundations.Redraw
public import MicroSimulator.Foundations.Resisted
public import MicroSimulator.Foundations.Stages
public import MicroSimulator.Foundations.Steady
public import MicroSimulator.Foundations.StepDraws
public import MicroSimulator.Foundations.StepLaw
public import MicroSimulator.Foundations.WeightedGraph
public import MicroSimulator.Foundations.Windows

/-!
# Foundations

The mathematics that the subsystems share and that is about none of them. `Calculus` holds fields on
space and their divergence, and `Coordinates` vectors written out in coordinates. `Integrates` is a
quantity that is the integral of its rate, and `Iterated` finds a course that decides its own rate.
`Nearest` gives the nearest point of a ball, an interval, and a cylinder, `Steady` functions that
have no jump on a set, `Compact` bounds finitely many functions together, and `WeightedGraph` the
Laplacian of a graph and when it is positive definite. `Lipschitz` is what changes little where its
argument does, as long as that is bounded, and `LocallyLipschitz` what does so near each point.
`Resisted` is the one motion at which a force and a resistance balance. `OneStep` bounds the error
of a method that advances a quantity one step at a time, `LateError` that of one that also feeds on
an error of the step before, and `Stages` that of one whose quantity jumps at events on the way.
`Windows` proves that the means of a quantity over short windows of time come near it, and `Hats`
gives the weights of a state that goes along a line from the end of each block of time to the next.
`StepDraws` proves that a process that draws in every step whether an event happens is one that
draws once how long to wait for it. `FirstOrder` compares ways to draw the events of a short step,
and `StepLaw` shows that such a process ends with nearly the same law by any of them.
`CriticalValues` proves that a function of the time passes almost every value steeply, and `Redraw`
that a set of independent draws has probability zero if it has so for each draw taken again.
-/
