module

public import MicroSimulator.Document.Expression
public import MicroSimulator.Document.Distribution
public import MicroSimulator.Document.Model
public import MicroSimulator.Document.Resolved
public import MicroSimulator.Document.Schedule
public import MicroSimulator.Document.Ports
public import MicroSimulator.Document.Bound
public import MicroSimulator.Document.Valid
public import MicroSimulator.Document.Reasons
public import MicroSimulator.Document.Read
public import MicroSimulator.Document.Contact
public import MicroSimulator.Document.Meeting
public import MicroSimulator.Document.Shedding
public import MicroSimulator.Document.Meaning
public import MicroSimulator.Document.Counts
public import MicroSimulator.Document.Start
public import MicroSimulator.Document.Growth
public import MicroSimulator.Document.Holds
public import MicroSimulator.Document.Functions
public import MicroSimulator.Document.Sound
public import MicroSimulator.Document.Reads
public import MicroSimulator.Document.Bounded
public import MicroSimulator.Document.Count
public import MicroSimulator.Document.Rates
public import MicroSimulator.Document.Census
public import MicroSimulator.Document.Production
public import MicroSimulator.Document.Evolution
public import MicroSimulator.Document.Balance
public import MicroSimulator.Document.Passage
public import MicroSimulator.Document.Joined
public import MicroSimulator.Document.Run
public import MicroSimulator.Document.Lineage
public import MicroSimulator.Document.Levels
public import MicroSimulator.Document.Particles
public import MicroSimulator.Document.Bounds
public import MicroSimulator.Document.Moves
public import MicroSimulator.Document.Numbers
public import MicroSimulator.Document.Courses
public import MicroSimulator.Document.Signals
public import MicroSimulator.Document.Between
public import MicroSimulator.Document.Due
public import MicroSimulator.Document.History
public import MicroSimulator.Document.NearStart
public import MicroSimulator.Document.Advance
public import MicroSimulator.Document.NearState
public import MicroSimulator.Document.NearLeave
public import MicroSimulator.Document.Commute
public import MicroSimulator.Document.Path
public import MicroSimulator.Document.NearPath
public import MicroSimulator.Document.HistoryPath
public import MicroSimulator.Document.Dependence
public import MicroSimulator.Document.Random
public import MicroSimulator.Document.RandomLeave
public import MicroSimulator.Document.Outcome
public import MicroSimulator.Document.Accepted
public import MicroSimulator.Document.Refused

/-!
# Documents

A model as its user writes it, and what it means. `Model` holds what a document can state, with its
rules in the language of `Expression` and its random quantities in that of `Distribution`.
`Resolved` writes out the species that a rule holds at a value. `Valid` is the check that the
theorem is about, for which `Bound` works out how large each rule can be and how it grows. `Reasons`
says in words why a document does not pass, and `Read` takes a model file to its document.
`Contact` turns the walls and stiffnesses of a document into the surfaces and pairs that push its
cells, `Meeting` gives the rate at which neighbors change the strain of a cell, and `Shedding` the
place at which a particle of matrix starts. `Meaning` is the coupled model that a document
describes, `Counts` says what the descendants of a cell can hold once
divisions have dealt its counts out and reactions have changed them, and `Start` gives the states
that a document may start from.

What the check says of a rule is true. `Growth` says what it means for a value to grow with
monomials, `Holds` and `Functions` prove the arithmetic of bounds, `Sound` concludes it for every
rule, and `Reads` for the rules of a document on the cells of its colony. `Bounded` proves that
quantities that grow no faster than a sound document allows stay bounded, and `Count` that a colony
of bounded biomass, whose random events have bounded rates, has boundedly many events. `Rates`,
`Census`, and `Production` prove that a colony produces no more at an instant than the check says,
`Moves` that its cells push each other apart no faster than the size of the colony allows, and
`Evolution` that it grows and spreads no faster between events. `Passage` proves what an event
leaves, `Joined` makes one function of time of the stretches of a run, and `Run` follows a colony
over many events. `Lineage` follows a cell and its parents, and `Levels` bounds what they hand down,
the levels of species and the counts of molecules. `Particles` proves that a colony sheds no more
matrix than a multiple of what it has grown by. `Bounds` concludes that every run of a sound
document up to a time stays below one bound and has boundedly many events.

Between events a document has one solution. `Numbers` describes its cells by finitely many numbers,
the place and the axis of each among them, and proves that the rates of these numbers have no jumps,
also where cells touch. `Courses` shows that the laws of the numbers and of the signals are those of
the document, and `Between` concludes that a solution exists for as long as is asked and that there
is only one. `Due` proves that an event has a first time, and `History` that a valid document has
one history for almost all draws. `NearStart` proves that near starts have near solutions between
events.

`Advance` states a document by three functions of its state: the state after a time, the margin of
each condition, and what an event leaves. `NearState` proves that the first two are continuous, and
`NearLeave` that the third is where an event has one cause. Events that fall at one instant commute,
by `Commute`, so `Path` can take them in any order, and `NearPath` proves by induction on the events
that near starts have near paths. `HistoryPath` shows that a history is a path, and `Dependence`
concludes that a valid document depends continuously on its start.

The state that a history reaches is a measurable function of the draws. `Random` proves it of what a
document draws from its distributions, `RandomLeave` of what an event leaves, and `Outcome` of the
whole history, one step after another.

`Accepted` holds a document that passes the check, and `Refused` rules that the language can state
and no colony can follow.
-/
