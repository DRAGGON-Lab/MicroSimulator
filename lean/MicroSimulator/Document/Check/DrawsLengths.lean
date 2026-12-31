module

public import MicroSimulator.Document.Check.Capped /- rangeOf_capped, within_eq_capped -/

/-!
# Documents whose cells divide at drawn lengths

A cell of most documents divides at a length that is drawn evenly from between two numbers when it
is born. `Model.drawsLengths` recognizes the documents in which a cell can meet no other condition
but one on which it dies, such as that it is past the end of a channel. Its cells may push on each
other, swim, tumble, react, and exchange signals. But they do not change their strain or stay
joined, and they bind to nothing. In some of these documents no cell dies, `Model.neverDies`.

Three more things are asked, so that the number that is drawn has room to matter and matters only
where it should. No rule reads the length at which its cell will divide, `ruleIgnoresLength`. The
draw is even, with no bound that would give some length a positive probability of its own, and a
cell of any of the lengths has room for two daughters, `Distribution.isEven`. And in a strain whose
cells die, no daughter is born as long as where it divides, so that no cell is due to divide and to
die at one instant. A cell of the length `l` and the radius `r` leaves less than `l - 2 r` to each
daughter, so it is enough that this is at most the least length that can be drawn.
`Distribution.isEven` asks it of the greatest length that can be drawn, and `Distribution.isNear` of
the founders, which may be longer than where they divide.

The answer does not depend on how long growth lets a cell become, `drawsLengths_within`.
-/

@[expose] public section

namespace MicroSimulator

open Document

/-- **An expression ignores the length at which the cell divides.** -/
def Expression.ignoresLength {κ ξ π : Type*} : Expression κ ξ π → Bool
  | .constant _ | .signal _ | .species _ | .property _ => true
  | .cell terminal => decide (terminal ≠ .divisionLength)
  | .unary _ a => a.ignoresLength
  | .binary _ a b => a.ignoresLength && b.ignoresLength
  | .select condition a b => condition.ignoresLength && a.ignoresLength && b.ignoresLength

/-- Its value is the same whatever that is. -/
theorem Expression.value_congr_length {κ ξ π : Type*} {scope scope' : Scope κ ξ π}
    {e : Expression κ ξ π} (ignores : e.ignoresLength) (signal : scope.signal = scope'.signal)
    (species : scope.species = scope'.species) (property : scope.property = scope'.property)
    (cell : ∀ terminal, terminal ≠ .divisionLength →
      scope.cell terminal = scope'.cell terminal) : e.value scope = e.value scope' := by
  induction e with
  | constant => rfl
  | signal k => exact congrFun signal k
  | species s => exact congrFun species s
  | property p => exact congrFun property p
  | cell terminal => exact cell terminal (of_decide_eq_true ignores)
  | unary op a step => exact congrArg op.apply (step ignores)
  | binary op a b first second =>
    simp only [ignoresLength, Bool.and_eq_true] at ignores
    exact congrArg₂ op.apply (first ignores.1) (second ignores.2)
  | select condition a b first second third =>
    simp only [ignoresLength, Bool.and_eq_true] at ignores
    simp only [value, first ignores.1.1, second ignores.1.2, third ignores.2]

/-- So is the margin of a condition. -/
theorem Expression.margin_congr_length {κ ξ π : Type*} {scope scope' : Scope κ ξ π}
    {e : Expression κ ξ π} (ignores : e.ignoresLength) (signal : scope.signal = scope'.signal)
    (species : scope.species = scope'.species) (property : scope.property = scope'.property)
    (cell : ∀ terminal, terminal ≠ .divisionLength →
      scope.cell terminal = scope'.cell terminal) : e.margin scope = e.margin scope' := by
  have value {e : Expression κ ξ π} (ignores : e.ignoresLength) : e.value scope = e.value scope' :=
    value_congr_length ignores signal species property cell
  induction e with
  | constant | signal | species | property | cell | unary =>
    exact congrArg verdict (value ignores)
  | binary op a b first second =>
    have parts := ignores
    simp only [ignoresLength, Bool.and_eq_true] at parts
    cases op <;> first
      | exact congrArg verdict (value ignores)
      | simp only [margin, value ignores, value parts.1, value parts.2, first parts.1,
          second parts.2]
  | select condition a b first second third =>
    simp only [ignoresLength, Bool.and_eq_true] at ignores
    simp only [margin, first ignores.1.1, second ignores.1.2, third ignores.2]

/-- A rule that a strain may state ignores that length. -/
def ruleIgnoresLength {names : Vocabulary} (rule : Option (Rule names)) : Bool :=
  rule.all Expression.ignoresLength

/-- **A length of division is drawn from between two numbers**, evenly. The lower one leaves room
for the ends of a cell. Unless the strain is `exempt`, so little is between the two that a daughter
is shorter than it. -/
def Distribution.isEven (length : Distribution) (range : ℚ × ℚ) (exempt : Bool) : Bool :=
  match length with
  | ⟨.uniform lower upper, none, none⟩ =>
    decide (lower < upper ∧ 2 * range.2 ≤ lower ∧ (exempt ∨ upper - 2 * range.1 ≤ lower))
  | _ => false

/-- **The daughters of a cell of the length `l` are shorter than where they divide**, if `length`
is drawn and the cell has the radius `radius` at least. The cell itself may be longer. This is not
asked of a strain that is `exempt`. -/
def Distribution.isNear (length : Distribution) (l radius : ℚ) (exempt : Bool) : Bool :=
  match length with
  | ⟨.uniform lower _, _, _⟩ => exempt || decide (l - 2 * radius ≤ lower)
  | _ => false

/-- **Nothing is asked of how long the cells of the strain are at birth.** Where the length that is
drawn is added to it, no cell is born longer than where it divides. Where no cell dies, one that is
so divides at once. -/
def Document.Strain.mayBeLong {names : Vocabulary} (strain : Strain names) : Bool :=
  strain.addsLength || strain.death.isNone

/-- **The cells of the strain divide at drawn lengths**, and meet no other condition but one on
which they die. No rule reads the length that was drawn. -/
def Document.Strain.drawsLengths {names : Vocabulary} (strain : Strain names)
    (range : Range names) : Bool :=
  strain.divisionLength.all (fun length =>
      length.isEven (range.leastRadius, range.greatestRadius) strain.mayBeLong &&
        strain.founders.all fun founder =>
          length.isNear founder.length range.leastRadius strain.mayBeLong) &&
    strain.divisionCondition.isNone && ruleIgnoresLength strain.death &&
    strain.transitions.isEmpty && decide (∀ m, (strain.shedding m).isNone) &&
    !strain.anchors && decide (strain.jointStrength = 0) &&
    ruleIgnoresLength strain.growth && ruleIgnoresLength strain.swimming &&
    ruleIgnoresLength strain.tumbling &&
    decide (∀ s, ruleIgnoresLength (strain.expression s)) &&
    decide (∀ k, ruleIgnoresLength (strain.exchange k)) &&
    decide (∀ k, ruleIgnoresLength (strain.degradation k)) &&
    decide (∀ j, (strain.reactions j).all fun reaction => reaction.propensity.ignoresLength)

namespace Model

/-- **All cells of the document divide at drawn lengths**, and nothing else happens to them on a
condition but that they die. -/
def drawsLengths (model : Model) : Bool :=
  decide (model.environment.adhesion.strength = 0) &&
    decide (∀ s, (model.strain s).drawsLengths (model.rangeOf s))

/-- **No cell of the document dies** on a condition. -/
def neverDies (model : Model) : Bool :=
  decide (∀ s, (model.strain s).death.isNone)

variable {model : Model}

/-- The answer is the same for every cap. -/
theorem drawsLengths_capped (a b : ℚ≥0) :
    (model.capped a).drawsLengths = (model.capped b).drawsLengths := by
  unfold drawsLengths
  rw [rangeOf_capped, rangeOf_capped]
  rfl

/-- **So it is that of the document that the check looks at.** -/
theorem drawsLengths_within (cap : ℚ≥0) :
    (model.within cap).drawsLengths = model.bounded.drawsLengths := by
  unfold bounded
  cases divides : model.dividesInTime with
  | false => rw [within_eq_self _ divides, within_eq_self _ divides]
  | true => rw [within_eq_capped _ divides, within_eq_capped _ divides, drawsLengths_capped cap 0]

/-- With a cap a document has the same deaths. -/
theorem neverDies_within (cap : ℚ≥0) : (model.within cap).neverDies = model.neverDies := by
  cases divides : model.dividesInTime with
  | false => rw [within_eq_self _ divides]
  | true =>
    rw [within_eq_capped _ divides]
    rfl

/-- **What such a strain states.** -/
structure DrawsLengths (model : Model) (s : Fin model.names.strains) : Prop where
  /-- the length at which a cell divides is drawn from between two numbers -/
  divisionLength : ∀ length, (model.strain s).divisionLength = some length →
    ∃ lower upper, length = ⟨.uniform lower upper, none, none⟩ ∧ lower < upper ∧
      2 * (model.rangeOf s).greatestRadius ≤ lower ∧
      ((model.strain s).mayBeLong ∨ upper - 2 * (model.rangeOf s).leastRadius ≤ lower) ∧
      ∀ founder ∈ (model.strain s).founders,
        (model.strain s).mayBeLong ∨
          (founder.length : ℚ) - 2 * (model.rangeOf s).leastRadius ≤ lower
  /-- its cells divide on no condition -/
  divisionCondition : (model.strain s).divisionCondition = none
  /-- the condition on which they die ignores the length that was drawn -/
  death : ruleIgnoresLength (model.strain s).death
  /-- they do not change their strain -/
  transitions : (model.strain s).transitions = []
  /-- they shed nothing -/
  shedding : ∀ m, (model.strain s).shedding m = none
  /-- no lineage stays attached to a daughter -/
  anchors : (model.strain s).anchors = false
  /-- the daughters are not joined -/
  jointStrength : (model.strain s).jointStrength = 0
  /-- growth ignores the length that was drawn -/
  growth : ruleIgnoresLength (model.strain s).growth
  /-- so does the speed at which a cell swims -/
  swimming : ruleIgnoresLength (model.strain s).swimming
  /-- and how often it tumbles -/
  tumbling : ruleIgnoresLength (model.strain s).tumbling
  /-- and what changes its species -/
  expression : ∀ v, ruleIgnoresLength ((model.strain s).expression v)
  /-- and what it gives to the fluid -/
  exchange : ∀ k, ruleIgnoresLength ((model.strain s).exchange k)
  /-- and how fast it breaks signals down -/
  degradation : ∀ k, ruleIgnoresLength ((model.strain s).degradation k)
  /-- and how fast its molecules react -/
  reactions : ∀ j reaction, (model.strain s).reactions j = some reaction →
    reaction.propensity.ignoresLength

/-- The check finds this. -/
theorem drawsLengths_facts (drawn : model.drawsLengths) :
    model.environment.adhesion.strength = 0 ∧ ∀ s, model.DrawsLengths s := by
  simp only [drawsLengths, Bool.and_eq_true, decide_eq_true_eq] at drawn
  refine ⟨drawn.1, fun s => ?_⟩
  have facts := drawn.2 s
  simp only [Strain.drawsLengths, Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff,
    decide_eq_true_eq, Bool.not_eq_true'] at facts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨length, condition⟩, death⟩, transitions⟩, shedding⟩, anchors⟩,
    joint⟩, growth⟩, swimming⟩, tumbling⟩, expression⟩, exchange⟩, degradation⟩,
    reactions⟩ := facts
  refine ⟨fun drawn stated => ?_, condition, death, transitions, shedding, anchors, joint,
    growth, swimming, tumbling, expression, exchange, degradation,
    fun j reaction stated => ?_⟩
  · rw [stated] at length
    simp only [Option.all_some, Bool.and_eq_true, List.all_eq_true] at length
    obtain ⟨even, near⟩ := length
    obtain ⟨spread, low, high⟩ := drawn
    cases spread with
    | constant | normal => exact absurd even (by simp [Distribution.isEven])
    | uniform lower upper =>
      cases low with
      | some => exact absurd even (by simp [Distribution.isEven])
      | none =>
        cases high with
        | some => exact absurd even (by simp [Distribution.isEven])
        | none =>
          obtain ⟨less, room, short⟩ := of_decide_eq_true even
          refine ⟨lower, upper, rfl, less, room, short, fun founder member => ?_⟩
          simpa [Distribution.isNear] using near founder member
  · have := reactions j
    rw [stated] at this
    exact this

end Model

end MicroSimulator
