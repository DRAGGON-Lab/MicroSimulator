module

public import MicroSimulator.Document.Expression
public import MicroSimulator.Document.Distribution
public import MicroSimulator.Document.Model
public import MicroSimulator.Document.Bound
public import MicroSimulator.Document.Valid
public import MicroSimulator.Document.Meaning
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
public import MicroSimulator.Document.Refused

/-!
# Documents

A model as its user writes it, and what it means. `Model` holds what a document can state, with its
rules in the language of `Expression` and its random quantities in that of `Distribution`. `Valid`
is the check that a document passes before it runs, for which `Bound` works out how large each rule
can be and how it grows. `Meaning` is the coupled model that a document describes, and `Start` the
states that it may start from.

What the check says of a rule is true. `Growth` says what it means for a value to grow with
monomials, `Holds` and `Functions` prove the arithmetic of bounds, `Sound` concludes it for every
rule, and `Reads` for the rules of a document on the cells of its colony. `Bounded` proves that
quantities that grow no faster than a sound document allows stay bounded, and `Count` that a colony
of bounded biomass has boundedly many events. `Rates`, `Census`, and `Production` prove that a
colony produces no more at an instant than the check says.

`Refused` holds rules that the language can state and no colony can follow.
-/
