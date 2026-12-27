module

public import MicroSimulator.Convergence.Spots
public import MicroSimulator.Convergence.Answers
public import MicroSimulator.Convergence.Stirring
public import MicroSimulator.Convergence.SignalLaws
public import MicroSimulator.Convergence.Hearing
public import MicroSimulator.Convergence.Snug

/-!
# Convergence

What a run computes approaches the solution of the document that it is given, as the grid becomes
fine, the steps short, and the solves exact. The subsystems before this one prove so of a flow, of
the signals, of cells in contact, and of a colony in the flow that it stirs, each under conditions
on the model. This one shows that documents meet the conditions.

`Spots` says where the cells of a document read the flow, and with what weights on a grid. `Answers`
gives the rates of the cells and the velocities that they give the fluid as functions of what they
read there, and proves that these have no jumps and pass on no more of an error than they are given.
`Stirring` concludes that the runs of a document whose cells stir its flow approach its solution
between two events, `Model.exists_run_near`. It asks that the device be snug, which `Snug` decides
from the bounds of the walls and ports of a chamber, `Model.isSnug_device`. `SignalLaws` gives what
the cells release, take up, and break down of signals, and how they slow them, as fields that follow
the numbers of the cells and what they hear. By these, `Hearing` concludes that the runs of a
document with signals approach its solution too, `Model.exists_run_near_signals`.
-/
