module

public import MicroSimulator.Document.Check.Functions /- quotients, exponentials, powers -/

/-!
# What the analysis says of a rule is true

`Expression.bound` works out a range, a growth, and a floor for a rule from what is known of the
quantities it reads. `Expression.holds_of_bound` proves that the result holds of the value of the
rule, whenever what is known holds of what is read. In particular a rule with a bound is locally
Lipschitz in all that varies between events.

The points at which the rule is read all have the same strain. Their properties may differ, and
points with different properties are not near each other, since only events change a property. So
near each point a rule is a function of the rest.
-/

@[expose] public section

namespace MicroSimulator

open Set Topology

variable {κ ξ π : Type*} [Fintype κ] [Fintype ξ] [Fintype π] {X : Type*} [PseudoEMetricSpace X]
  {q : X → Document.Quantity κ ξ π → ℝ}

/-- **What is known holds** of what the rules read at each point. The points have one strain, points
near each other have the same properties, and a property has finitely many values below a number. -/
structure Known.Holds (known : Known κ ξ π) (q : X → Document.Quantity κ ξ π → ℝ)
    (scope : X → Scope κ ξ π) : Prop where
  /-- each signal -/
  signal : ∀ k, MicroSimulator.Holds q (known.signal k) fun p => (scope p).signal k
  /-- each species -/
  species : ∀ s, MicroSimulator.Holds q (known.species s) fun p => (scope p).species s
  /-- each property -/
  property : ∀ i, MicroSimulator.Holds q (known.property i) fun p => (scope p).property i
  /-- what the cell knows about itself -/
  cell : ∀ terminal, ∀ x ∈ known.cell terminal,
    MicroSimulator.Holds q x fun p => (scope p).cell terminal
  /-- the properties are the same near a point -/
  property_near : ∀ i p, ∀ᶠ p' in 𝓝 p, (scope p').property i = (scope p).property i
  /-- a property has finitely many values where its size is bounded -/
  property_finite : ∀ i, ∀ K : ℝ, {a | ∃ p, q p (.count i) ≤ K ∧ (scope p).property i = a}.Finite
  /-- the strain is the same at all points -/
  strain_eq : ∀ p p', (scope p).cell .strain = (scope p').cell .strain

/-- What a steady value falls back on holds. -/
private theorem Holds.orSteady {hidden : Option (Monomial κ ξ π)} {f : X → ℝ}
    {x : Option (Bound κ ξ π)} {z : Bound κ ξ π}
    (steady : ∀ t ∈ hidden, Holds q (.ofSteady t) f) (holds : x = some z → Holds q z f)
    (eq : Bound.orSteady hidden x = some z) : Holds q z f := by
  unfold Bound.orSteady at eq
  rcases x with _ | y
  · obtain ⟨t, t_mem, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact steady t t_mem
  · exact holds eq

namespace Expression

omit [Fintype κ] [Fintype ξ] [Fintype π] in
/-- **A steady expression** has one value where the strain and properties have one. -/
theorem value_eq_of_isSteady {e : Expression κ ξ π} (steady : e.isSteady) {a b : Scope κ ξ π}
    (property : ∀ i, a.property i = b.property i) (strain : a.cell .strain = b.cell .strain) :
    e.value a = e.value b := by
  induction e with
  | constant => rfl
  | signal | species => simp [isSteady] at steady
  | property i => exact property i
  | cell terminal => cases terminal <;> simp_all [isSteady, value]
  | unary op e step => simp only [value, step steady]
  | binary op e f step step' =>
    simp only [isSteady, Bool.and_eq_true] at steady
    simp only [value, step steady.1, step' steady.2]
  | select c e f step step' step'' =>
    simp only [isSteady, Bool.and_eq_true] at steady
    simp only [value, step steady.1.1, step' steady.1.2, step'' steady.2]

/-- A steady expression does not change near a point. -/
theorem value_near_of_isSteady {known : Known κ ξ π} {scope : X → Scope κ ξ π}
    (reads : known.Holds q scope) {e : Expression κ ξ π} (steady : e.isSteady) (p : X) :
    ∀ᶠ p' in 𝓝 p, e.value (scope p') = e.value (scope p) :=
  (Filter.eventually_all.mpr fun i => reads.property_near i p).mono fun p' same =>
    value_eq_of_isSteady steady same (reads.strain_eq p' p)

/-- **A steady expression has finitely many values** where the properties that it reads are
bounded. -/
theorem finite_value_of_isSteady [DecidableEq π] {known : Known κ ξ π} {scope : X → Scope κ ξ π}
    (reads : known.Holds q scope) {e : Expression κ ξ π} (steady : e.isSteady) (K : ℝ) :
    {a | ∃ p, (∀ i, e.readsProperty i → q p (.count i) ≤ K) ∧ e.value (scope p) = a}.Finite := by
  induction e with
  | constant b => exact (finite_singleton (b : ℝ)).subset fun a ⟨_, _, eq⟩ => eq.symm
  | signal | species => simp [isSteady] at steady
  | property i =>
    exact (reads.property_finite i K).subset fun a ⟨p, small, eq⟩ =>
      ⟨p, small i (by simp [Expression.readsProperty]), eq⟩
  | cell terminal =>
    refine Set.Subsingleton.finite ?_
    rintro _ ⟨p, _, rfl⟩ _ ⟨p', _, rfl⟩
    cases terminal <;> simp [isSteady] at steady
    exact reads.strain_eq p p'
  | unary op e step =>
    exact ((step steady).image op.apply).subset fun a ⟨p, small, eq⟩ => ⟨_, ⟨p, small, rfl⟩, eq⟩
  | binary op e f step step' =>
    simp only [isSteady, Bool.and_eq_true] at steady
    refine (Set.Finite.image2 op.apply (step steady.1) (step' steady.2)).subset
      fun a ⟨p, small, eq⟩ => ⟨_, ⟨p, fun i i_mem => small i ?_, rfl⟩, _,
        ⟨p, fun i i_mem => small i ?_, rfl⟩, eq⟩ <;> simp [Expression.readsProperty, i_mem]
  | select c e f _ step step' =>
    simp only [isSteady, Bool.and_eq_true] at steady
    refine ((step steady.1.2).union (step' steady.2)).subset fun a ⟨p, small, eq⟩ => ?_
    simp only [value] at eq
    split_ifs at eq
    · exact .inl ⟨p, fun i i_mem => small i (by simp [Expression.readsProperty, i_mem]), eq⟩
    · exact .inr ⟨p, fun i i_mem => small i (by simp [Expression.readsProperty, i_mem]), eq⟩

omit [Fintype κ] [Fintype ξ] [Fintype π] in
/-- The number that an expression states is its value. -/
theorem value_of_number {e : Expression κ ξ π} {a : ℚ} (states : e.number = some a)
    (scope : Scope κ ξ π) : e.value scope = a := by
  induction e generalizing a with
  | constant b => simp_all [number, value]
  | unary op e step =>
    cases op <;> simp only [number, reduceCtorEq, Option.map_eq_some_iff] at states
    obtain ⟨b, b_eq, rfl⟩ := states
    simp [value, UnaryOp.apply, step b_eq]
  | _ => simp [number] at states

variable [DecidableEq κ] [DecidableEq ξ] [DecidableEq π]

omit [Fintype κ] [Fintype ξ] [Fintype π] in
/-- Opposite expressions have opposite values. -/
theorem value_eq_neg_of_isOpposite {a b : Expression κ ξ π} (opposite : a.isOpposite b)
    (scope : Scope κ ξ π) : b.value scope = -a.value scope := by
  unfold isOpposite at opposite
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at opposite
  rcases opposite with (rfl | rfl) | opposite
  · simp [value, UnaryOp.apply]
  · simp [value, UnaryOp.apply]
  · split at opposite
    · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at opposite
      obtain ⟨rfl, rfl⟩ := opposite
      simp [value, BinaryOp.apply]
    · cases opposite

omit [Fintype κ] [Fintype ξ] [Fintype π] in
/-- An operation that never gives anything negative does not. -/
theorem value_nonneg_of_isNeverNegative {op : BinaryOp} {a b : Expression κ ξ π}
    {x y : Bound κ ξ π} (never : isNeverNegative op a b x y) {scope : Scope κ ξ π}
    (first : x.isNonneg → 0 ≤ a.value scope) (second : y.isNonneg → 0 ≤ b.value scope) :
    0 ≤ (binary op a b).value scope := by
  cases op with
  | maximum =>
    simp only [value, BinaryOp.apply, value_eq_neg_of_isOpposite never scope]
    exact abs_nonneg (a.value scope)
  | power => exact Real.rpow_nonneg (first never) _
  | divide =>
    have both := Bool.and_eq_true_iff.mp never
    exact div_nonneg (first both.1) (second both.2)
  | _ => cases never

/-- A comparison is zero or one. -/
private theorem comparison_mem (c : Prop) [Decidable c] :
    (0 : ℝ) ≤ (if c then 1 else 0) ∧ (if c then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

/-- **The bound of a rule holds of its value.** -/
theorem holds_of_bound {known : Known κ ξ π} {scope : X → Scope κ ξ π} (q_nonneg : ∀ p, 0 ≤ q p)
    (reads : known.Holds q scope) {e : Expression κ ξ π} {x : Bound κ ξ π}
    (bounded : e.bound known = some x) : Holds q x fun p => e.value (scope p) := by
  have near {e : Expression κ ξ π} (steady : e.isSteady) := value_near_of_isSteady reads steady
  have steadies {e : Expression κ ξ π} : ∀ t ∈ e.hidden,
      Holds q (.ofSteady t) fun p => e.value (scope p) := by
    intro t t_mem
    unfold hidden at t_mem
    split_ifs at t_mem with steady
    · obtain rfl := Option.some.inj t_mem
      refine .ofSteady (fun v => ?_) (near steady) fun K =>
        (finite_value_of_isSteady reads steady K).subset fun a ⟨p, small, eq⟩ =>
          ⟨p, fun i i_mem => small (.count i) (by simp [i_mem]), eq⟩
      cases v <;> simp
    · simp at t_mem
  have sure_steady {e : Expression κ ξ π} (sure : e.hidden.isSome) : e.isSteady := by
    by_contra none
    simp [hidden, none] at sure
  induction e generalizing x with
  | constant a => exact Option.some.inj bounded ▸ (Holds.constant a).tidy
  | signal k => exact Option.some.inj bounded ▸ (reads.signal k).tidy
  | species s => exact Option.some.inj bounded ▸ (reads.species s).tidy
  | property i => exact Option.some.inj bounded ▸ (reads.property i).tidy
  | cell terminal =>
    obtain ⟨y, y_mem, rfl⟩ := Option.map_eq_some_iff.mp bounded
    exact (reads.cell terminal y y_mem).tidy
  | unary op e step =>
    obtain ⟨y, y_eq, bounded⟩ := Option.bind_eq_some_iff.mp bounded
    obtain ⟨z, z_eq, rfl⟩ := Option.map_eq_some_iff.mp bounded
    refine Holds.tidy ?_
    have holds := step y_eq
    cases op with
    | negate => exact Option.some.inj z_eq ▸ holds.neg
    | exponential => exact Option.some.inj z_eq ▸ holds.exp q_nonneg
    | logarithm => exact .orSteady (steadies (e := .unary .logarithm e)) holds.log z_eq
  | binary op e f step step' =>
    obtain ⟨y, y_eq, bounded⟩ := Option.bind_eq_some_iff.mp bounded
    obtain ⟨y', y'_eq, bounded⟩ := Option.bind_eq_some_iff.mp bounded
    obtain ⟨z, z_eq, rfl⟩ := Option.map_eq_some_iff.mp bounded
    refine Holds.tidy ?_
    have first := step y_eq
    have second := step' y'_eq
    suffices holds : Holds q z fun p => (binary op e f).value (scope p) by
      split_ifs with never
      · exact holds.atLeastZero fun p => value_nonneg_of_isNeverNegative never
          (fun sign => first.nonneg sign p) fun sign => second.nonneg sign p
      · exact holds
    cases op with
    | add => exact Option.some.inj z_eq ▸ first.add q_nonneg second
    | subtract =>
      simp only [value, BinaryOp.apply, sub_eq_add_neg]
      exact Option.some.inj z_eq ▸ first.add q_nonneg second.neg
    | multiply => exact Option.some.inj z_eq ▸ first.mul q_nonneg second
    | divide =>
      exact .orSteady (steadies (e := .binary .divide e f)) (first.div second q_nonneg) z_eq
    | power =>
      refine .orSteady (steadies (e := .binary .power e f)) (fun eq => ?_) z_eq
      obtain ⟨a, a_eq, eq⟩ := Option.bind_eq_some_iff.mp eq
      simp only [value, BinaryOp.apply, value_of_number a_eq]
      exact first.pow q_nonneg eq
    | minimum => exact Option.some.inj z_eq ▸ first.min q_nonneg second
    | maximum => exact Option.some.inj z_eq ▸ first.max q_nonneg second
    | less | lessEqual | greater | greaterEqual | equal =>
      simp only [BinaryOp.bound] at z_eq
      split_ifs at z_eq with sure
      exact Option.some.inj z_eq ▸ .share (near (sure_steady sure)) fun p => comparison_mem _
  | select c e f _ step step' =>
    simp only [bound] at bounded
    split_ifs at bounded with sure
    have steady := (Bool.and_eq_true_iff.mp sure).1
    obtain ⟨y, y_eq, bounded⟩ := Option.bind_eq_some_iff.mp bounded
    obtain ⟨y', y'_eq, rfl⟩ := Option.map_eq_some_iff.mp bounded
    refine ((step y_eq).either q_nonneg (step' y'_eq) (.of_near fun p => ?_) fun p => ?_).tidy
    · by_cases holds : c.value (scope p) ≠ 0
      · exact ⟨_, (step y_eq).lipschitz, (near steady p).mono fun p' same =>
          ite_eq_left (by rwa [same])⟩
      · exact ⟨_, (step' y'_eq).lipschitz, (near steady p).mono fun p' same =>
          ite_eq_right (by rwa [same])⟩
    · by_cases holds : c.value (scope p) ≠ 0
      · exact .inl (ite_eq_left holds)
      · exact .inr (ite_eq_right holds)

/-- **A rule with a bound is locally Lipschitz** in all that varies between events. -/
theorem locallyLipschitz_of_bound {known : Known κ ξ π} {scope : X → Scope κ ξ π}
    (q_nonneg : ∀ p, 0 ≤ q p) (reads : known.Holds q scope) {e : Expression κ ξ π}
    (bounded : (e.bound known).isSome) : LocallyLipschitz fun p => e.value (scope p) :=
  have ⟨_, eq⟩ := Option.isSome_iff_exists.mp bounded
  (holds_of_bound q_nonneg reads eq).lipschitz

/-- **The margin of a sound condition is locally Lipschitz**, so an event has a first time. -/
theorem locallyLipschitz_margin {known : Known κ ξ π} {scope : X → Scope κ ξ π}
    (q_nonneg : ∀ p, 0 ≤ q p) (reads : known.Holds q scope) {e : Expression κ ξ π}
    (sound : e.isSoundCondition known) : LocallyLipschitz fun p => e.margin (scope p) := by
  -- what is steady has one value near a point, and so one verdict
  have verdicts {e : Expression κ ξ π} (steady : e.isSteady) :
      LocallyLipschitz fun p : X => verdict (e.value (scope p)) :=
    .of_near fun p => ⟨fun _ => verdict (e.value (scope p)), .const _,
      (value_near_of_isSteady reads steady p).mono fun _ same => congrArg verdict same⟩
  have values {e : Expression κ ξ π} (bounded : (e.bound known).isSome) :=
    locallyLipschitz_of_bound q_nonneg reads bounded
  induction e with
  | constant a => exact .const (verdict a)
  | binary op a b iha ihb =>
    cases op <;> simp only [isSoundCondition, Bool.and_eq_true, Bool.false_eq_true] at sound
    · exact (iha sound.1).min (ihb sound.2)
    · exact (iha sound.1).min (ihb sound.2)
    · exact (iha sound.1).max (ihb sound.2)
    · simp only [margin]
      split_ifs with steady
      · exact verdicts (e := binary .less a b) steady
      · exact (values sound.2).sub (values sound.1)
    · simp only [margin]
      split_ifs with steady
      · exact verdicts (e := binary .lessEqual a b) steady
      · exact (values sound.2).sub (values sound.1)
    · simp only [margin]
      split_ifs with steady
      · exact verdicts (e := binary .greater a b) steady
      · exact (values sound.1).sub (values sound.2)
    · simp only [margin]
      split_ifs with steady
      · exact verdicts (e := binary .greaterEqual a b) steady
      · exact (values sound.1).sub (values sound.2)
    · exact verdicts (e := binary .equal a b) (Bool.and_eq_true_iff.mpr sound)
  | select c a b ihc iha ihb =>
    simp only [isSoundCondition, Bool.and_eq_true] at sound
    exact ((ihc sound.1.1).min (iha sound.1.2)).max ((ihc sound.1.1).neg.min (ihb sound.2))
  | _ => simp [isSoundCondition] at sound

end Expression

end MicroSimulator
