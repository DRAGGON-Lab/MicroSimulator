module

public import MicroSimulator.Convergence.Spots
public import MicroSimulator.Convergence.Answers
public import MicroSimulator.Convergence.Round
public import MicroSimulator.Convergence.TightInside
public import MicroSimulator.Convergence.GivesWay
public import MicroSimulator.Convergence.Snug
public import MicroSimulator.Convergence.Grip
public import MicroSimulator.Convergence.Stirring
public import MicroSimulator.Convergence.Stocks
public import MicroSimulator.Convergence.SignalLaws
public import MicroSimulator.Convergence.Deposits
public import MicroSimulator.Convergence.Weights
public import MicroSimulator.Convergence.Hearing
public import MicroSimulator.Convergence.Substeps
public import MicroSimulator.Convergence.Record
public import MicroSimulator.Convergence.Tested
public import MicroSimulator.Convergence.SameRadii
public import MicroSimulator.Convergence.Advancing
public import MicroSimulator.Convergence.NearColony
public import MicroSimulator.Convergence.PortLevels
public import MicroSimulator.Convergence.Rates
public import MicroSimulator.Convergence.Stretch
public import MicroSimulator.Convergence.Lone
public import MicroSimulator.Convergence.Run
public import MicroSimulator.Convergence.Moment
public import MicroSimulator.Convergence.Moves
public import MicroSimulator.Convergence.Excess
public import MicroSimulator.Convergence.Leg
public import MicroSimulator.Convergence.Events
public import MicroSimulator.Convergence.Distribution
public import MicroSimulator.Convergence.Rounding
public import MicroSimulator.Convergence.Theorem
public import MicroSimulator.Convergence.Method
public import MicroSimulator.Convergence.Made
public import MicroSimulator.Convergence.GridStep
public import MicroSimulator.Convergence.GridMethod
public import MicroSimulator.Convergence.Meshes
public import MicroSimulator.Convergence.Clean
public import MicroSimulator.Convergence.Drawn
public import MicroSimulator.Convergence.Conditions

/-!
# Convergence

What a run computes approaches the solution of the document that it is given, as the grid becomes
fine, the steps short, and the solves exact. The subsystems before this one prove so of a flow, of
the signals, of cells in contact, and of a colony in the flow that it stirs, each under conditions
on the model. This one shows that documents meet the conditions.

`Spots` says where the cells of a document read the flow, and with what weights on a grid. `Answers`
gives the rates of the cells and the velocities that they give the fluid as functions of what they
read there, and proves that these have no jumps and pass on no more of an error than they are given.
`Stirring` shows that the cells of a document stir its flow as the theorem on converging colonies
asks. The fluid of a document clings to its walls or slips along them, `Model.grip`. The theorem
asks that the device suit this. `Snug` and `Grip` prove it of every sound document,
`Model.suits_device`, from the bounds of its walls and ports, and `Round` does for cylinders.
`GivesWay` proves it from how the fluid lies at the walls. At a port that is narrower than its wall
it lays a plate and takes what holds for the fluid that is left, for signals by `TightInside`.
`SignalLaws` gives what the cells release, take up, and break down of signals, and how they slow
them, as fields that follow the numbers of the cells and what they hear. `Deposits` gives the
weights by which they do so on a grid. `Weights` shows that on one fine grid all these weights are
near those of the model for every colony that events lead to, `Model.exists_weights_weigh`.
`Hearing` shows that by these laws the cells hear the signals of the document as that theorem asks.

Cells that push on each other are advanced in substeps, each of which solves a contact problem.
`Substeps` states this problem for a document, and when numbers follow from others by such a step,
`Model.IsAdvanced`. `Advancing` proves that short steps whose solves err by little advance the cells
at nearly the rate of the document, `Model.exists_isAdvanced_near`.

`Record` says what a run of a document is, by the laws of the document at the numbers and the time
of the run itself. A run may begin from a colony that is a little off. `SameRadii` says what such
colonies share, and `NearColony` that their laws are near. `PortLevels` shows that the levels that a
run gives its ports, by what its solves bring in there, are near those of the document but in a few
steps. `Stretch` shows that runs approach a
course of the model as long as nothing jumps that the ports and the media state. `Run` goes from one
jump to the next and concludes that the runs of a document approach its solution between two events,
`Model.exists_run_near_signals`.
A document that states no signals and no ports has nothing to solve on a grid. `Lone` shows that the
steps of its cells alone approach its solution, in a device of any shape,
`Model.exists_lone_run_near`.

`Moment` says when a run is near a state of the model at one moment, and that events respect it.
`Excess` compares how far the cells of a run and those of the solution are past the causes of their
events. `Stocks` shows that a run uses up no more of a species than there is, and `Rates` that its
random events come at rates that have a bound. `Leg` follows a run from one event to the next.
`Events` puts the stretches together. The runs of a document approach its history through any number
of events, if this is clean, `Model.Runs.exists_near`. `Distribution` concludes that what is
expected of the runs approaches what is expected of the model, `Model.Runs.tendsto_integral`, and so
do the expected values of an engine that draws the events of each step by rules of its own,
`Model.Runs.tendsto_integral_lawAfter`. `Theorem` says so of every document that passes the check,
with nothing asked of it besides, `everyValidModelConverges`.

That a method makes such runs is a statement about the method. For documents without signals and
ports `Moves` defines a step, whose substeps each take any answer that passes the test of a contact
solve, and shows that it is one of a run, `Model.exists_isAdvanced`. `Method` goes with such steps
from event to event and proves that this makes runs. So for these documents the convergence is that
of steps which are written out, `everyLoneModelIsComputed`.

With signals or ports the method also solves on a grid. `Made` says what it computes there and that
this is a run as long as its solves are good, `Model.Record.IsMade.isRun`. `GridStep` shows that the
solves of a step have answers, `Model.exists_solves`. `GridMethod` goes from step to step and from
event to event. It shows that the solves are good, that the method ends, on every fine mesh with
steps that are short beside it, and that wherever it ends is near the model. This holds for every
document that passes the check, `everyValidModelIsComputedOnGrids`. All of this is about grids that
fill the device up to its walls, as those of a run do, `Model.IsRunBy`. They may follow a round body
by stairs. `Meshes` finds such grids for every document that passes the check, as fine as desired,
`Model.exists_isMesh_le`. So the method ends as near as desired to what the model reaches,
`everyValidModelIsReachedOnGrids`.

All of these theorems ask that almost all histories of the document be clean. `Clean` proves it of
documents whose cells only grow and divide, for all ends but countably many. For them the
convergence holds with nothing asked of the histories, `growingCellsAreComputed`. `Drawn` says the
same of documents whose cells divide at drawn lengths, `drawnLengthsAreComputed`. Their cells may
push on each other, and nothing is asked of the end, but the start is the colony that the document
founds. If the cells die on a condition as well, it is asked that they go past it and do not just
touch it, `dyingCellsAreComputed`. `Conditions` says it of every valid document and every start. Its
random events are clean almost surely, so it is enough that the conditions are met cleanly,
`everyValidModelIsComputed`.

The errors of the solves are among those that have to go to zero. `Tested` shows that a tolerance on
each solve of the flow is enough for this, on every fine grid, `Model.exists_tested_le`. `Rounding`
bounds what is left of them where the numbers of a run are stored to a fixed number of digits, and
so how fine a grid and how short a step such a run can use,
`Model.Record.sum_abs_residual_round_le`.
-/
