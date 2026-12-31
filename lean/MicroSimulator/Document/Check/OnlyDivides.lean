module

public import MicroSimulator.Document.Check.Capped /- rangeOf_capped, within_eq_capped -/

/-!
# Documents whose cells only grow and divide

In some documents nothing happens to a cell but that it grows, divides at a size, and exchanges
signals. `Model.onlyDivides` recognizes them by what their strains state. A strain states either the
length at which its cells divide or the condition that they are longer or larger than a number,
`Expression.isSize`. Mechanics is off, so that no load can hold a cell at the length at which it
divides. A strain whose cells divide has a rate of growth above a positive number. And no number
that is drawn for a division can fall on an edge, since no daughter is laid across her parent, no
molecule is dealt out by the share of the biomass, and no lineage stays attached to one of the
daughters.

The answer does not depend on how long growth lets a cell become, `onlyDivides_within`.
-/

@[expose] public section

namespace MicroSimulator

open Document

/-- **The condition that a cell is longer or larger than a number.** -/
def Expression.isSize {κ ξ π : Type*} : Expression κ ξ π → Bool
  | .binary op (.cell terminal) (.constant _) =>
    decide (op = .greater ∨ op = .greaterEqual) && decide (terminal = .length ∨ terminal = .volume)
  | _ => false

/-- **The cells of the strain only grow and divide**, and those that divide always grow. -/
def Document.Strain.onlyDivides {names : Vocabulary} (strain : Strain names)
    (range : Range names) : Bool :=
  (strain.divisionLength.isNone && strain.divisionCondition.isNone ||
      (strain.growthBound range none).any Bound.isPositive) &&
    strain.divisionCondition.all (fun rule => rule.isSize && strain.divisionLength.isNone) &&
    strain.death.isNone && strain.transitions.isEmpty &&
    decide (∀ j, (strain.reactions j).isNone) && decide (∀ m, (strain.shedding m).isNone) &&
    strain.shares.isEmpty && !strain.anchors && decide (strain.divisionAxis ≠ .across)

namespace Model

/-- **The cells of the document only grow and divide**, and nothing pushes them. -/
def onlyDivides (model : Model) : Bool :=
  !model.mechanics.enabled && decide (∀ s, (model.strain s).onlyDivides (model.rangeOf s))

variable {model : Model}

/-- The answer is the same for every cap. -/
theorem onlyDivides_capped (a b : ℚ≥0) :
    (model.capped a).onlyDivides = (model.capped b).onlyDivides := by
  unfold onlyDivides
  rw [rangeOf_capped, rangeOf_capped]
  rfl

/-- **So it is that of the document that the check looks at.** -/
theorem onlyDivides_within (cap : ℚ≥0) :
    (model.within cap).onlyDivides = model.bounded.onlyDivides := by
  unfold bounded
  cases divides : model.dividesInTime with
  | false => rw [within_eq_self _ divides, within_eq_self _ divides]
  | true => rw [within_eq_capped _ divides, within_eq_capped _ divides, onlyDivides_capped cap 0]

/-- **What such a strain states.** -/
structure OnlyDivides (model : Model) (s : Fin model.names.strains) : Prop where
  /-- a strain whose cells divide always grows -/
  grows : (model.strain s).divisionLength ≠ none ∨ (model.strain s).divisionCondition ≠ none →
    ((model.strain s).growthBound (model.rangeOf s) none).any Bound.isPositive
  /-- a condition on which its cells divide is one on their size, and it states no length then -/
  divisionCondition : ∀ rule, (model.strain s).divisionCondition = some rule →
    rule.isSize ∧ (model.strain s).divisionLength = none
  /-- they do not die -/
  death : (model.strain s).death = none
  /-- they do not change their strain -/
  transitions : (model.strain s).transitions = []
  /-- nothing reacts in them -/
  reactions : ∀ j, (model.strain s).reactions j = none
  /-- they shed nothing -/
  shedding : ∀ m, (model.strain s).shedding m = none
  /-- no molecule is dealt out by the share of the biomass -/
  shares : (model.strain s).shares = []
  /-- no lineage stays attached to a daughter -/
  anchors : (model.strain s).anchors = false
  /-- no daughter lies across her parent -/
  divisionAxis : (model.strain s).divisionAxis ≠ .across

/-- The check finds this. -/
theorem onlyDivides_facts (plain : model.onlyDivides) :
    model.mechanics.enabled = false ∧ ∀ s, model.OnlyDivides s := by
  simp only [onlyDivides, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at plain
  refine ⟨plain.1, fun s => ?_⟩
  have facts := plain.2 s
  simp only [Strain.onlyDivides, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
    List.isEmpty_iff, decide_eq_true_eq, Bool.not_eq_true'] at facts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨grows, condition⟩, death⟩, transitions⟩, reactions⟩, shedding⟩, shares⟩,
    anchors⟩, axis⟩ := facts
  refine ⟨fun some => grows.resolve_left fun none => ?_, fun rule stated => ?_, death, transitions,
    reactions, shedding, shares, anchors, axis⟩
  · exact some.elim (· none.1) (· none.2)
  · rw [stated] at condition
    simpa using condition

end Model

end MicroSimulator
