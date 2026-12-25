module

public import MicroSimulator.Document.Meaning.Start /- Model.starts, Model.validates -/
public import MicroSimulator.WellPosedness.Statement /- IsWellPosed -/

/-!
# The goal

> Every Model document that passes validation describes a well-posed mathematical model.

`EveryValidModelIsWellPosed` is that sentence. Each of its words is a definition of the library.

* A *Model document* is a `Model`, which holds what a user can state in the model format.
* It *passes validation* when `Model.validates` is true. This is a computation on the document and
  asks nothing of its user.
* What it *describes* is `Model.coupled`, the laws of growth, chemistry, transport, and division
  that the document stands for, and the states in `Model.starts`, among them its founders. They
  are those of `Model.resolved`, in which each species that the document assigns a value has its
  rule in its place, and a layout is the chamber that it draws.
* *Well-posed* is `CoupledModel.IsWellPosed`: one history for almost all draws, one distribution at
  each time, and continuous dependence on the start.

The statement is about all documents at once, so its proof, `everyValidModelIsWellPosed`, covers
models that nobody has written yet.

It is no stronger than `Model.validates` is wide. A check that refused everything would make it true
and worthless. `Model.isCovered` marks how far the check reaches: to cells that grow, swim, tumble,
push on each other and on walls, hold on to each other and to surfaces, stay joined in chains,
exchange signals, play out reactions among whole counts of molecules, divide, change their strain,
shed matrix, and die, in fluid that is at rest, or that flows through a channel and answers them.
The work that is left is to take conditions out of `Model.isCovered` and prove the statement again,
until every sound document of the format passes.
-/

@[expose] public section

namespace MicroSimulator

/-- **A document describes a well-posed model.** The laws are those of the document in which the
values of its assigned species are written out. -/
def Model.IsWellPosed (model : Model) : Prop :=
  model.resolved.coupled.IsWellPosed model.resolved.starts

/-- **The goal**: every document that passes validation describes a well-posed model. -/
def EveryValidModelIsWellPosed : Prop :=
  ∀ model : Model, model.validates → model.IsWellPosed

end MicroSimulator
