module

public import MicroSimulator.Document.Start /- Model.starts, Model.validates -/
public import MicroSimulator.WellPosedness.Statement /- IsWellPosed -/

/-!
# The goal

> Every Model document that passes validation describes a well-posed mathematical model.

`EveryValidModelIsWellPosed` is that sentence. Each of its words is a definition of the library.

* A *Model document* is a `Model`, which holds what a user can state in the model format.
* It *passes validation* when `Model.validates` is true. This is a computation on the document and
  asks nothing of its user.
* What it *describes* is `Model.coupled`, the laws of growth, chemistry, transport, and division
  that the document stands for, and the states in `Model.starts`, among them its founders.
* *Well-posed* is `CoupledModel.IsWellPosed`: one history for almost all draws, one distribution at
  each time, and continuous dependence on the start.

The statement is about all documents at once, so its proof will cover models that nobody has written
yet. Of the three demands, `Model.existsUnique_reaches` proves the first, that there is one history,
and `Model.eventually_reaches` the third, that it depends continuously on the start. The second,
that the state it reaches has a distribution, is open.

It is also no stronger than `Model.validates` is wide. A check that refused everything would make it
true and worthless. `Model.isCovered` marks how far the check reaches: to cells that grow, exchange
signals, divide, and die, and do not push on each other. The work toward the goal is to prove the
statement and to take conditions out of `Model.isCovered`, until every sound document of the format
passes.
-/

@[expose] public section

namespace MicroSimulator

/-- **A document describes a well-posed model.** -/
def Model.IsWellPosed (model : Model) : Prop :=
  model.coupled.IsWellPosed model.starts

/-- **The goal**: every document that passes validation describes a well-posed model. -/
def EveryValidModelIsWellPosed : Prop :=
  ∀ model : Model, model.validates → model.IsWellPosed

end MicroSimulator
