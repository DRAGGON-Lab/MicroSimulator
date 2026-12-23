module

public import MicroSimulator.Document.Expression
public import MicroSimulator.Document.Distribution
public import MicroSimulator.Document.Model
public import MicroSimulator.Document.Bound
public import MicroSimulator.Document.Valid
public import MicroSimulator.Document.Meaning
public import MicroSimulator.Document.Start
public import MicroSimulator.Document.Refused

/-!
# Documents

A model as its user writes it, and what it means. `Model` holds what a document can state, with its
rules in the language of `Expression` and its random quantities in that of `Distribution`. `Valid`
is the check that a document passes before it runs, for which `Bound` works out how large each rule
can be and how it grows. `Meaning` is the coupled model that a document describes, and `Start` the
states that it may start from. `Refused` holds rules that the language can state and no colony can
follow.
-/
