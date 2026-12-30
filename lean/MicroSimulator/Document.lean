module

public import MicroSimulator.Document.Format.Expression
public import MicroSimulator.Document.Format.Distribution
public import MicroSimulator.Document.Format.Model
public import MicroSimulator.Document.Format.Layout
public import MicroSimulator.Document.Format.Resolved
public import MicroSimulator.Document.Check.Bound
public import MicroSimulator.Document.Check.Facing
public import MicroSimulator.Document.Check.Loops
public import MicroSimulator.Document.Check.Passage
public import MicroSimulator.Document.Check.Supply
public import MicroSimulator.Document.Check.Valid
public import MicroSimulator.Document.Check.Capped
public import MicroSimulator.Document.Check.OnlyDivides
public import MicroSimulator.Document.Check.DrawsLengths
public import MicroSimulator.Document.Check.Reasons
public import MicroSimulator.Document.Check.Read
public import MicroSimulator.Document.Check.Gradual
public import MicroSimulator.Document.Check.Growth
public import MicroSimulator.Document.Check.Holds
public import MicroSimulator.Document.Check.Functions
public import MicroSimulator.Document.Check.Sound
public import MicroSimulator.Document.Check.Bounded
public import MicroSimulator.Document.Meaning.Schedule
public import MicroSimulator.Document.Meaning.Region
public import MicroSimulator.Document.Meaning.Gap
public import MicroSimulator.Document.Meaning.Passage
public import MicroSimulator.Document.Meaning.Opening
public import MicroSimulator.Document.Meaning.Reservoirs
public import MicroSimulator.Document.Meaning.Resistance
public import MicroSimulator.Document.Meaning.Ports
public import MicroSimulator.Document.Meaning.Supply
public import MicroSimulator.Document.Meaning.Contact
public import MicroSimulator.Document.Meaning.Meeting
public import MicroSimulator.Document.Meaning.Shedding
public import MicroSimulator.Document.Meaning.Basic
public import MicroSimulator.Document.Meaning.Capped
public import MicroSimulator.Document.Meaning.Counts
public import MicroSimulator.Document.Meaning.Crowding
public import MicroSimulator.Document.Meaning.Start
public import MicroSimulator.Document.Accepted
public import MicroSimulator.Document.Refused

/-!
# Documents

A model as its user writes it, whether it passes the check, and what it means.

**What a document states.** `Model` holds it member by member, with its rules in the language of
`Expression` and its random quantities in that of `Distribution`. `Resolved` writes out the species
that a rule holds at a value, and `Layout` the walls around fluid that is drawn as boxes.

**The check.** `Valid` is the check that the theorem is about, for which `Bound` works out how large
each rule can be and how it grows. `Reasons` says in words why a document does not pass, and `Read`
takes a model file to its document. What the check says of a rule is true. `Growth` says what it
means for a value to grow with monomials, `Holds` and `Functions` prove the arithmetic of bounds,
and `Sound` concludes it for every rule. `Bounded` proves that quantities that grow no faster than a
sound document allows stay bounded. `Check.Passage` looks for a way for the fluid past the walls of
a chamber, `Facing` for walls that touch without overlapping, `Loops` whether conditions could
change the strain of a cell in a circle at one instant, and `Supply` asks whether the ports ever
draw more from a reservoir than its feed replaces, which `Meaning.Supply` proves enough.
`Check.Capped` says that the check of a document in which growth takes no cell for longer than a cap
does not depend on the cap. `OnlyDivides` recognizes documents whose cells do nothing but grow and
divide, and `DrawsLengths` those whose cells divide at drawn lengths and on no other condition.

**What a document means.** `Meaning.Basic` is the coupled model that a document describes. `Contact`
turns its walls and stiffnesses into the surfaces and pairs that push its cells. `Region` is the
part of space that its fluid fills, `Gap` is the depth of the fluid over each place and what it
resists, and `Meaning.Passage` proves that a way which the check finds lets fluid through. `Opening`
bounds the area that a port opens, and `Reservoirs` puts the reservoirs behind the ports. `Schedule`
and `Ports` give what flows through its device, `Meeting` the rate at which neighbors change the
strain of a cell, and `Shedding` the place at which a particle of matrix starts. `Crowding` is how
much the cells around a cell raise its drag, where the flow answers the cells. `Counts` says what
the descendants of a cell can hold once divisions have dealt its counts out and reactions have
changed them, and `Start` gives the states that a document may start from. `Meaning.Capped` proves
that a colony whose cells are shorter than a cap does not notice it.

`Accepted` holds documents that pass the check, and `Refused` rules that the language can state and
no colony can follow. That a document which passes is well-posed is proved in `WellPosedness`.
-/
