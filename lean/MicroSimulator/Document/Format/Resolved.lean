module

public import MicroSimulator.Document.Format.Layout /- Shape.written -/
public import MicroSimulator.Document.Format.Model /- Model -/

/-!
# Species that a rule holds at a value

A strain may state a value for a species in place of a rate, as in `ratio = x / (x + y)`. The
species then has that value at every instant, and it has no course of its own. Whatever reads it
reads the rule that it is assigned.

So a document that assigns species says the same as one that assigns none, in which every rule has
the assigned value written out where it read the species. `Model.resolved` is that document, and the
laws of a document are those of its resolved one. Nothing else in the library needs to know of
assignments.

## Assignments that read each other

An assigned value may read a species that is assigned as well. `Strain.assigned` writes these out
too, as often as there are species. An assignment that reads its own species, directly or through
others, still reads it after that. It describes no value, since `a = a + 1` has no solution, and
`Strain.isSettled` refuses it. Where nothing is refused, `Strain.speciesOf` gives the level of every
species in a cell. `Strain.speciesOf_eq` proves that the level of an assigned species is the value
of its rule on a cell with these levels, and `Strain.value_resolve` that a resolved rule has the
value that the rule has on that cell.

## Removal

An environment may state a condition on which it removes any cell. It is a condition of death that
all strains share, but a species that it reads may be assigned a value by each strain. The resolved
document therefore states it for each strain, joined to its own condition of death.

## Layouts

A layout says the same as a chamber too, whose walls hang down to the boxes that it draws. The
resolved document has that chamber, `Shape.written`, and its environment says whether the flow is
resolved over the depth.
-/

@[expose] public section

namespace MicroSimulator

/-! ### Rules in place of species -/

namespace Expression

variable {κ ξ π : Type*} (values : ξ → Option (Expression κ ξ π))

/-- **An expression in which rules stand in place of species.** -/
def substitute : Expression κ ξ π → Expression κ ξ π
  | constant value => constant value
  | signal k => signal k
  | species s => (values s).getD (species s)
  | property p => property p
  | cell terminal => cell terminal
  | unary op a => unary op a.substitute
  | binary op a b => binary op a.substitute b.substitute
  | select condition a b => select condition.substitute a.substitute b.substitute

/-- An expression reads the level of a species. -/
def reads [DecidableEq ξ] (s : ξ) : Expression κ ξ π → Bool
  | constant _ | signal _ | property _ | cell _ => false
  | species t => t = s
  | unary _ a => a.reads s
  | binary _ a b => a.reads s || b.reads s
  | select condition a b => condition.reads s || a.reads s || b.reads s

/-- What an expression is evaluated on, with the values of the rules for the species they stand
for. -/
noncomputable def _root_.MicroSimulator.Scope.assign (scope : Scope κ ξ π) : Scope κ ξ π :=
  { scope with species := fun s => (values s).elim (scope.species s) (value scope) }

/-- **A rule in place of a species has the value of the species**, if the level of that is the value
of the rule. -/
theorem value_substitute (scope : Scope κ ξ π) (e : Expression κ ξ π) :
    (e.substitute values).value scope = e.value (scope.assign values) := by
  induction e with
  | species s =>
    change ((values s).getD (species s)).value scope = (values s).elim _ _
    cases values s <;> rfl
  | constant | signal | property | cell => rfl
  | unary _ _ a => simp only [substitute, value, a]
  | binary _ _ _ a b => simp only [substitute, value, a, b]
  | select _ _ _ c a b => simp only [substitute, value, c, a, b]

/-- An expression has one value on cells that differ only in species it does not read. -/
theorem value_congr [DecidableEq ξ] (scope : Scope κ ξ π) {q : ξ → ℝ} {e : Expression κ ξ π}
    (same : ∀ s, e.reads s → scope.species s = q s) :
    e.value scope = e.value { scope with species := q } := by
  induction e with
  | species s => exact same s (by simp [reads])
  | constant | signal | property | cell => rfl
  | unary _ _ a => simp only [value, a same]
  | binary _ _ _ a b =>
    simp only [reads, Bool.or_eq_true] at same
    simp only [value, a fun s read => same s (.inl read), b fun s read => same s (.inr read)]
  | select _ _ _ c a b =>
    simp only [reads, Bool.or_eq_true] at same
    simp only [value, c fun s read => same s (.inl (.inl read)),
      a fun s read => same s (.inl (.inr read)), b fun s read => same s (.inr read)]

/-- Rules in place of species, several times over, have the values of rules in which each reads the
values of the last. -/
private theorem value_iterate (n : ℕ) (scope : Scope κ ξ π) (e : Expression κ ξ π) :
    ((substitute values)^[n] e).value scope = e.value ((Scope.assign values)^[n] scope) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, value_substitute, Function.iterate_succ_apply']

/-- The rules written out `n` times give the levels that come of assigning `n + 1` times. -/
private theorem assign_iterate (n : ℕ) (scope : Scope κ ξ π) :
    (Scope.assign values)^[n + 1] scope =
      scope.assign fun s => (values s).map (substitute values)^[n] := by
  induction n generalizing scope with
  | zero => simp [Scope.assign]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    unfold Scope.assign
    congr 1
    funext s
    cases rule : values s with
    | none => simp [rule]
    | some e =>
      simp only [rule]
      change ((substitute values)^[n] e).value (scope.assign values) =
        ((substitute values)^[n + 1] e).value scope
      rw [Function.iterate_succ_apply', value_substitute]

end Expression

namespace Document.Strain

open Expression

variable {names : Vocabulary} (strain : Strain names)

/-! ### The assignments of a strain -/

/-- **The rule that a species is assigned**, with the assigned species that it reads written
out. -/
def assigned (s : Fin names.species) : Option (Rule names) :=
  (strain.assignment s).map (substitute strain.assignment)^[names.species]

/-- **Assignments are settled**: once written out, none reads a species that is assigned, and no
species has a rate as well as a value. -/
def isSettled : Bool :=
  decide (∀ s, (strain.assignment s).isSome → (strain.expression s).isNone ∧
    ∀ t, (strain.assignment t).isSome → (strain.assigned s).all (!·.reads t))

/-- **A rule that reads no assigned species**: each has its rule in its place. -/
def resolve (rule : Rule names) : Rule names :=
  rule.substitute strain.assigned

/-- **The levels of the species in a cell**: of one that is assigned, the value of its rule. -/
noncomputable def speciesOf
    (scope : Scope (Fin names.signals) (Fin names.species) (Fin names.properties)) :
    Fin names.species → ℝ :=
  fun s => (strain.assigned s).elim (scope.species s) (value scope)

variable {strain}

/-- **A resolved rule has the value of the rule**, on a cell whose species have their levels. -/
theorem value_resolve
    (scope : Scope (Fin names.signals) (Fin names.species) (Fin names.properties))
    (rule : Rule names) :
    (strain.resolve rule).value scope =
      rule.value { scope with species := strain.speciesOf scope } :=
  value_substitute _ _ _

/-- **An assigned species has the value of its rule**, on a cell whose species have their levels. -/
theorem speciesOf_eq (settled : strain.isSettled)
    (scope : Scope (Fin names.signals) (Fin names.species) (Fin names.properties))
    {s : Fin names.species} {rule : Rule names} (states : strain.assignment s = some rule) :
    strain.speciesOf scope s = rule.value { scope with species := strain.speciesOf scope } := by
  have free := (of_decide_eq_true settled s (states ▸ rfl)).2
  have written : strain.assigned s =
      some ((substitute strain.assignment)^[names.species] rule) := by simp [assigned, states]
  rw [written] at free
  have all : ({ scope with species := strain.speciesOf scope } : Scope _ _ _) =
      (Scope.assign strain.assignment)^[names.species + 1] scope :=
    (assign_iterate _ _ _).symm
  rw [all, ← value_iterate, Function.iterate_succ_apply', value_substitute]
  change (strain.assigned s).elim _ _ = _
  rw [written]
  refine value_congr scope fun t reads => ?_
  cases rule_t : strain.assignment t with
  | none => simp
  | some _ =>
    have := free t (rule_t ▸ rfl)
    simp [reads] at this

/-! ### The document without assignments -/

/-- Two conditions as one, which holds where either does. -/
def either (a b : Option (Rule names)) : Option (Rule names) :=
  a.elim b fun a => some (b.elim a (.binary .maximum a))

variable (strain)

/-- What makes a cell change its strain, resolved. -/
def resolveTrigger : Trigger names → Trigger names
  | .condition condition => .condition (strain.resolve condition)
  | .neighbors strains rate reach => .neighbors strains rate reach

/-- **The strain without assignments.** Its rules are resolved, and it dies where the environment
removes its cells. The state of a cell has a place for every species. For an assigned one it holds
zero, which nothing reads. -/
def resolved (removal : Option (Rule names)) : Strain names :=
  { strain with
    growth := strain.growth.map strain.resolve
    expression := fun s => (strain.expression s).map strain.resolve
    exchange := fun k => (strain.exchange k).map strain.resolve
    degradation := fun k => (strain.degradation k).map strain.resolve
    assignment := fun _ => none
    reactions := fun j => (strain.reactions j).map fun reaction =>
      { reaction with propensity := strain.resolve reaction.propensity }
    divisionCondition := strain.divisionCondition.map strain.resolve
    inheritance := fun s => if (strain.assignment s).isSome then none else strain.inheritance s
    swimming := strain.swimming.map strain.resolve
    tumbling := strain.tumbling.map strain.resolve
    shedding := fun s => (strain.shedding s).map strain.resolve
    death := (either removal strain.death).map strain.resolve
    transitions := strain.transitions.map fun change =>
      { change with trigger := strain.resolveTrigger change.trigger }
    initialSpecies := fun s =>
      if (strain.assignment s).isSome then none else strain.initialSpecies s
    founders := strain.founders.map fun founder =>
      { founder with species := fun s =>
          if (strain.assignment s).isSome then none else founder.species s } }

end Document.Strain

namespace Model

variable (model : Model)

/-- **The document without assignments**, which says the same. Each strain states the condition on
which the environment removes its cells, and a layout is written out as a chamber. -/
def resolved : Model :=
  { model with
    strain := fun s => (model.strain s).resolved model.environment.removal
    environment := { model.environment with
      removal := none, device := model.environment.device.written,
      noSlip := model.environment.noSlip || model.environment.device.resolvesFlow } }

end Model

end MicroSimulator
