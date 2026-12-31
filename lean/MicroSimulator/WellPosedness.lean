module

public import MicroSimulator.WellPosedness.Statement
public import MicroSimulator.WellPosedness.Goal
public import MicroSimulator.WellPosedness.Equations.InRange
public import MicroSimulator.WellPosedness.Equations.Reads
public import MicroSimulator.WellPosedness.Equations.Rates
public import MicroSimulator.WellPosedness.Equations.Evolution
public import MicroSimulator.WellPosedness.Equations.Felt
public import MicroSimulator.WellPosedness.Equations.Moves
public import MicroSimulator.WellPosedness.Equations.Numbers
public import MicroSimulator.WellPosedness.Equations.AnsweringFlow
public import MicroSimulator.WellPosedness.Equations.Moving
public import MicroSimulator.WellPosedness.Equations.Slowing
public import MicroSimulator.WellPosedness.Equations.AnsweringPorts
public import MicroSimulator.WellPosedness.Equations.Courses
public import MicroSimulator.WellPosedness.Equations.Signals
public import MicroSimulator.WellPosedness.Equations.Programs
public import MicroSimulator.WellPosedness.Boundedness.Switches
public import MicroSimulator.WellPosedness.Boundedness.Speeds
public import MicroSimulator.WellPosedness.Boundedness.Count
public import MicroSimulator.WellPosedness.Boundedness.Quantities
public import MicroSimulator.WellPosedness.Boundedness.Production
public import MicroSimulator.WellPosedness.Boundedness.Balance
public import MicroSimulator.WellPosedness.Boundedness.Passage
public import MicroSimulator.WellPosedness.Boundedness.Joined
public import MicroSimulator.WellPosedness.Boundedness.Run
public import MicroSimulator.WellPosedness.Boundedness.Readings
public import MicroSimulator.WellPosedness.Boundedness.Concentrations
public import MicroSimulator.WellPosedness.Boundedness.Watched
public import MicroSimulator.WellPosedness.Boundedness.Divisions
public import MicroSimulator.WellPosedness.Boundedness.Short
public import MicroSimulator.WellPosedness.Boundedness.Lineage
public import MicroSimulator.WellPosedness.Boundedness.Levels
public import MicroSimulator.WellPosedness.Boundedness.Particles
public import MicroSimulator.WellPosedness.Boundedness.Bounds
public import MicroSimulator.WellPosedness.Uniqueness.Between
public import MicroSimulator.WellPosedness.Uniqueness.Due
public import MicroSimulator.WellPosedness.Uniqueness.History
public import MicroSimulator.WellPosedness.Continuity.NearStart
public import MicroSimulator.WellPosedness.Continuity.Advance
public import MicroSimulator.WellPosedness.Continuity.NearState
public import MicroSimulator.WellPosedness.Continuity.NearLeave
public import MicroSimulator.WellPosedness.Continuity.Commute
public import MicroSimulator.WellPosedness.Continuity.Path
public import MicroSimulator.WellPosedness.Continuity.NearPath
public import MicroSimulator.WellPosedness.Continuity.HistoryPath
public import MicroSimulator.WellPosedness.Continuity.Crossing
public import MicroSimulator.WellPosedness.Continuity.OnlyDivides
public import MicroSimulator.WellPosedness.Continuity.Dependence
public import MicroSimulator.WellPosedness.Measurability.Random
public import MicroSimulator.WellPosedness.Measurability.RandomLeave
public import MicroSimulator.WellPosedness.Measurability.Outcome
public import MicroSimulator.WellPosedness.Clean.Relength
public import MicroSimulator.WellPosedness.Clean.Simple
public import MicroSimulator.WellPosedness.Clean.Twins
public import MicroSimulator.WellPosedness.Clean.Courses
public import MicroSimulator.WellPosedness.Clean.Waits
public import MicroSimulator.WellPosedness.Clean.Edges
public import MicroSimulator.WellPosedness.Clean.Numbers
public import MicroSimulator.WellPosedness.Clean.Replay
public import MicroSimulator.WellPosedness.Clean.Path
public import MicroSimulator.WellPosedness.Clean.Founders
public import MicroSimulator.WellPosedness.Clean.Almost
public import MicroSimulator.WellPosedness.Clean.Conditions
public import MicroSimulator.WellPosedness.InTime
public import MicroSimulator.WellPosedness.Theorem

/-!
# Well-posedness

Every document that passes validation describes a well-posed model. `Statement` says what a
well-posed model is: from each start, and for almost all draws, it has one history, the state that
the history reaches depends continuously on the start, and it is a measurable function of the draws.
`Goal` states the sentence about all documents, and `Theorem` proves it. The proof has five steps,
each a directory that uses only those before it.

1. **Equations.** Between events a colony solves equations whose rates have no jumps. `InRange` says
   which states the proof is about, and `Reads` and `Rates` bound what a rule can give by what a
   cell reads. `Moves` states how its cells move, and `Evolution` that a colony in range stays in
   range between events. `Numbers` describes the cells by finitely many numbers, and proves that the
   rates of these are locally Lipschitz, also where cells touch. `AnsweringFlow` proves the same of
   the flow among the cells, `Moving` of all their rates in it, `Slowing` of how fast a signal
   diffuses among them, and `AnsweringPorts` of what stands outside the ports. `Courses` and
   `Signals` show that the laws of the numbers and of the signals are those of the document.

2. **Boundedness.** Nothing runs away in finite time, and events do not pile up. A colony has a few
   numbers that say how large everything in it is, its `Quantities`. `Production` proves that they
   are made no faster than the check says, `Balance` adds this up between two events, and `Passage`
   says what an event does to them. `Switches` bounds how often a cell can change its strain on
   conditions, if it has traits that change slowly and tell the conditions apart. `Speeds` bounds
   how fast it changes, grows, and moves, and `Concentrations` how much there is of a signal. What a
   cell reads of a signal can change at any speed, so `Readings` finds smooth fields that tell it
   nearly, and `Watched` proves that what they see changes slowly. `Count` bounds the number of
   events by the biomass that a colony gains. `Joined` and `Run` follow the colony over many events,
   `Divisions` how often its lines of cells divide, and `Lineage`, `Levels`, and `Particles` what
   its cells hand down and shed. `Bounds` concludes with one bound for all runs up to a time,
   `Model.exists_bound`.

3. **Uniqueness.** There is exactly one history: there is one, and there is no other. Rates with no
   jumps give at most one solution between events, and since it stays bounded it lasts for as long
   as is asked, which is `Between`. `Due` proves that an event has a first time. As boundedly many
   events fall in a finite time, `History` joins the solutions to one history,
   `Model.existsUnique_reaches`.

4. **Continuity.** The history depends continuously on its start. This is not its continuity in
   time, for a state jumps at every event. As there is one solution from each state, `Advance`
   states a document by three functions of its state: the state after a time, the margin of each
   condition, and what an event leaves. `NearStart` and `NearState` prove that the first two are
   continuous, and `NearLeave` that the third is where an event has one cause. Events that fall at
   one instant commute, by `Commute`, so `Path` can take them in any order, and `NearPath` proves by
   induction on the events that near starts have near paths. `HistoryPath` shows that a history is a
   path, and `Dependence` concludes, `Model.eventually_reaches`. It asks for a history that crosses
   its events cleanly. `Crossing` shows that a cell that is getting longer does, and `OnlyDivides`
   that all cells do where nothing goes on but growth and division.

5. **Measurability.** The state that a history reaches is a measurable function of the draws, so it
   has a distribution. `Random` proves it of what a document draws, `RandomLeave` of what an event
   leaves, and `Outcome` of the whole history, one step after another,
   `Model.stronglyMeasurable_outcome`. It comes after the fourth step, though `Statement` lists it
   before, because it uses that the first two of these functions are continuous.

Growth may be the faster the longer a cell is, if every cell divides in time. The five steps are
then taken for the document in which growth takes no cell for longer than a cap. `Boundedness.Short`
proves that no cell of the colony gets longer than some number, and `InTime` that the document is
well-posed because those with a cap are.

**Clean histories.** The fourth step asks for a history that crosses its events cleanly, and so do
the theorems on convergence. `Clean` proves that almost all histories are such where the cells
divide at lengths that are drawn, also where they push on each other. If they die on a condition, it
has to be known that they go past it, `Model.DiesCleanly`. A number that is drawn for an event
decides nothing until the event comes, so the history can be told again with another one. `Relength`
shows that the equations do not feel it, `Simple` describes the colonies in question, and `Twins`
that two which differ in one number take the same events. `Courses` proves that how far a cell has
come has a derivative. `Replay` concludes that an event goes wrong for a set of numbers of measure
zero, `Path` that a history in which none does is clean if its deaths are, and `Almost` that this is
so for almost all founders, `Founders`, and draws, `Model.ae_path`.

In every other document the waits for random events are drawn as well. `Waits` tells its history
again with another wait, and `Conditions` concludes that almost surely no random event goes wrong.
The other numbers of an event fall on no edge for a given cell, `Edges`, and so for the cell that a
history brings to it, since it uses them only once, `Numbers`.
So a history is clean if it meets its conditions cleanly, `Model.ae_path_of_meetsConditions`.

The validation accepts the features that `Model.isCovered` lists, and to widen that list is the work
that is left.
-/
