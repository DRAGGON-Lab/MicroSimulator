module

public import MicroSimulator.WellPosedness.Statement
public import MicroSimulator.WellPosedness.Goal
public import MicroSimulator.WellPosedness.Theorem

/-!
# Well-posedness

Every document that passes validation describes a well-posed model. `Statement` says what a
well-posed model is, `Goal` states the sentence about all documents, and `Theorem` proves it. The
validation accepts the features that `Model.isCovered` lists, and to widen that list is the work
that is left.
-/
