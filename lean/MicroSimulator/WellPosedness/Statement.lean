module

public import MicroSimulator.Coupling.History.History /- Reaches, CrossesCleanly -/

/-!
# What it means for a model to be well posed

A simulation approximates its model. That says something only if the model has an answer, if it has
no more than one, and if a small error at the start does not make a large one later. These are the
three demands of Hadamard (1902) on a problem that is *well posed*.

A model of cells is random, and "one answer" has to be read with care. Two runs of one model differ,
because their draws do. What a model must have is one answer *for the draws*: once every number that
chance decides is given, one history follows. The state at a time is then a function of the draws,
and the distribution of the draws gives it one probability distribution. Two runs that differ are
two samples from that distribution, and the distribution is the answer.

`CoupledModel.IsWellPosed` states the three demands for the states `S` from which a model may start.

1. *One history.* From each start, and for all draws but a set of probability zero, the model
   reaches exactly one state at every time. That it reaches one says that a solution exists and that
   events do not pile up.
2. *One distribution.* The state at a time is a measurable function of the draws, so that events
   such as "the colony has more than a hundred cells" have a probability.
3. *Continuous dependence.* With the same draws, a start that is close enough to another leads to a
   state, and one that is as close as asked. This is demanded of every history that crosses its
   thresholds cleanly. Of the others it is false, for any model with a threshold. If a cell comes
   exactly to the length at which it divides and stalls there, it has divided, and one that starts
   any shorter never does. Nor can the order of events that fall at one instant decide what a clean
   history leads to, because the least change to the start can reverse it.

The demands are on the model and not on the engine. That a run comes close to the model as its step
shortens is another statement.
-/

@[expose] public section

open MeasureTheory Topology

namespace MicroSimulator.CoupledModel

variable {σ κ ξ η M : Type*} [DecidableEq η] [TopologicalSpace M] {device : Device σ}

/-- **Well-posed models** (Hadamard 1902), for the starts in `S`. -/
structure IsWellPosed (model : CoupledModel device κ ξ η M) (S : Set (State device κ ξ η M)) :
    Prop where
  /-- one history for almost all draws -/
  existsUnique : ∀ start ∈ S, ∀ᵐ draws ∂Draws.law, ∀ T ≥ start.t,
    ∃! stop, model.Reaches draws start T stop
  /-- one distribution at each time -/
  measurable : ∀ start ∈ S, ∀ T ≥ start.t, ∃ outcome : Draws η → State device κ ξ η M,
    AEMeasurable outcome Draws.law ∧
      ∀ᵐ draws ∂Draws.law, model.Reaches draws start T (outcome draws)
  /-- continuous dependence on the start, where thresholds are crossed cleanly -/
  continuous : ∀ start ∈ S, ∀ᵐ draws ∂Draws.law, ∀ T ≥ start.t, ∀ N stretch,
    model.IsHistory draws start T N stretch → model.CrossesCleanly draws N stretch →
      ∀ U ∈ 𝓝 (stretch N).stop, ∀ᶠ near in 𝓝[S] start,
        (∃ stop, model.Reaches draws near (T + (near.t - start.t)) stop) ∧
          ∀ stop, model.Reaches draws near (T + (near.t - start.t)) stop → stop ∈ U

/-- **The distribution of the state** at the time `T`, of the states that a function of the draws
gives. -/
noncomputable def distribution (outcome : Draws η → State device κ ξ η M) :
    Measure (State device κ ξ η M) :=
  Draws.law.map outcome

/-- **A well-posed model has one distribution** at each time: any two functions of the draws that
give the state it reaches have the same. -/
theorem IsWellPosed.distribution_eq {model : CoupledModel device κ ξ η M}
    {S : Set (State device κ ξ η M)} (wellPosed : model.IsWellPosed S)
    {start : State device κ ξ η M} (allowed : start ∈ S) {T : ℝ} (later : T ≥ start.t)
    {f g : Draws η → State device κ ξ η M}
    (reaches_f : ∀ᵐ draws ∂Draws.law, model.Reaches draws start T (f draws))
    (reaches_g : ∀ᵐ draws ∂Draws.law, model.Reaches draws start T (g draws)) :
    distribution f = distribution g := by
  refine Measure.map_congr ?_
  filter_upwards [wellPosed.existsUnique start allowed, reaches_f, reaches_g] with draws one hf hg
  exact (one T later).unique hf hg

end MicroSimulator.CoupledModel
