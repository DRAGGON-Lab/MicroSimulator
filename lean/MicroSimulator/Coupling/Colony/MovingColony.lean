module

public import MicroSimulator.Foundations.Lipschitz /- IsLipschitzWithin -/
public import MicroSimulator.Transport.Signals.Positive /- Weight, smul_weigh_le -/
public import MicroSimulator.Transport.Evolution.Cutoff /- IsReactionWithin -/

/-!
# Cells that move and share signals

Between two events, each cell of a colony moves, grows, and runs its chemistry, and all of them
read, release, take up, and break down the same signals. `MovingColony` holds what it takes to state
that:

* the *numbers* of the cells, such as their places, their lengths, and the amounts of their species,
  and the rates at which these change. The rates may depend on the time, as they do where a flow
  that follows a schedule moves the cells. A place may be negative, and a length or an amount may
  not;
* the weights by which each cell reads the signals and exchanges them, and those by which its
  biomass covers the space around it. They follow the numbers, since a cell that moves takes its
  weights along (`Weight.Varies`);
* how much of each signal each cell gives, negative for what it takes, and breaks down;
* what is made of each signal without the cells, as where fresh liquid runs into a reservoir.

Every rate is a function of what a cell *senses*, the signals it reads and the numbers. So the
fields enter the rates through finitely many numbers.

The *contents* of a colony are its signals, each measured by its amount, and its numbers. At this
measure `MovingColony.reaction`, the rate at which cells change the contents, is Lipschitz wherever
the contents are bounded, `exists_reaction_sub_le`. Uptake needs the care that `Uptake` describes,
and all else is a sum of products.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-! ### Rates that depend on the time -/

/-- **A rate that depends on the time**: on each ball it is Lipschitz with one constant for all
times, it is bounded where all is zero, and it can be measured in time. It may jump. -/
structure IsTimedRate {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : ℝ → E → F) : Prop where
  /-- it is Lipschitz on each ball, at all times alike -/
  near : ∀ R : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f t x - f t y‖ ≤ K * ‖x - y‖
  /-- it is bounded where all is zero -/
  zero_le : ∃ C : ℝ, ∀ t, ‖f t 0‖ ≤ C
  /-- it can be measured in time -/
  measurable : ∀ x, StronglyMeasurable fun t => f t x

namespace IsTimedRate

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {f : ℝ → E → F}

/-- A rate that is the same at all times. -/
theorem of_locallyLipschitz [ProperSpace E] {f : E → F} (hf : LocallyLipschitz f) :
    IsTimedRate fun _ => f where
  near R := by
    obtain ⟨K, K_nonneg, le⟩ := IsLipschitzWithin.of_locallyLipschitz (R := R) hf
    exact ⟨K, K_nonneg, fun _ => le⟩
  zero_le := ⟨‖f 0‖, fun _ => le_rfl⟩
  measurable _ := stronglyMeasurable_const

/-- The same rate, from the time `a` on. -/
theorem later (timed : IsTimedRate f) (a : ℝ) : IsTimedRate fun t => f (a + t) where
  near R := (timed.near R).imp fun _ le => ⟨le.1, fun t => le.2 (a + t)⟩
  zero_le := timed.zero_le.imp fun _ le t => le (a + t)
  measurable x := (timed.measurable x).comp_measurable (measurable_const_add a)

/-- **A rate that follows another one**, such as how a cell moves in what it feels of the fluid. -/
theorem through [ProperSpace E] {W : Type*} [NormedAddCommGroup W] [ProperSpace W] {f : W × E → F}
    (hf : LocallyLipschitz f) {w : ℝ → E → W} (timed : IsTimedRate w) :
    IsTimedRate fun t x => f (w t x, x) where
  near R := by
    obtain ⟨L, L_nonneg, w_near⟩ := timed.near |R|
    obtain ⟨C, w_zero⟩ := timed.zero_le
    have w_le (t : ℝ) {x : E} (x_le : ‖x‖ ≤ |R|) : ‖w t x‖ ≤ C + L * |R| := by
      have moved := w_near t x 0 x_le (by rw [norm_zero]; exact abs_nonneg R)
      rw [sub_zero] at moved
      linarith [norm_le_norm_add_norm_sub' (w t x) (w t 0), w_zero t,
        mul_le_mul_of_nonneg_left x_le L_nonneg]
    obtain ⟨K, K_nonneg, near⟩ :=
      IsLipschitzWithin.of_locallyLipschitz (R := max (C + L * |R|) |R|) hf
    refine ⟨K * (L + 1), by positivity, fun t x y x_le y_le => ?_⟩
    replace x_le := x_le.trans (le_abs_self R)
    replace y_le := y_le.trans (le_abs_self R)
    refine (near (w t x, x) (w t y, y) (max_le_max (w_le t x_le) x_le)
      (max_le_max (w_le t y_le) y_le)).trans ?_
    rw [mul_assoc]
    have apart := norm_nonneg (x - y)
    refine mul_le_mul_of_nonneg_left (max_le ((w_near t x y x_le y_le).trans ?_) ?_) K_nonneg
    · linarith
    · change ‖x - y‖ ≤ _
      linarith [mul_nonneg L_nonneg apart]
  zero_le := by
    obtain ⟨C, w_zero⟩ := timed.zero_le
    obtain ⟨B, _, le⟩ := (IsLipschitzWithin.of_locallyLipschitz (R := max C 0) hf).exists_le
    exact ⟨B, fun t => le (w t 0, 0) (max_le_max (w_zero t) norm_zero.le)⟩
  measurable x := (hf.continuous.comp
    (continuous_id.prodMk continuous_const)).comp_stronglyMeasurable (timed.measurable x)

/-- It is Lipschitz on each ball at each time. -/
theorem isLipschitzWithin (timed : IsTimedRate f) (t R : ℝ) : IsLipschitzWithin R (f t) :=
  (timed.near R).imp fun _ le => ⟨le.1, le.2 t⟩

/-- **Along what varies continuously** it can be measured. -/
theorem along [ProperSpace E] (timed : IsTimedRate f) {x : ℝ → E} (continuous : Continuous x) :
    StronglyMeasurable fun t => f t (x t) := by
  borelize E
  have joint := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun x t => f t x) (fun t => Continuous.of_isLipschitzWithin (timed.isLipschitzWithin t))
    timed.measurable
  exact joint.comp_measurable (continuous.measurable.prodMk measurable_id)

end IsTimedRate

/-! ### Near weights -/

namespace Weight

variable {μ : Measure ℝ³} {weight weight' : Weight μ} {δ : ℝ}

/-- Near weights weigh a field alike. -/
theorem norm_weigh_sub_le (near : ∀ x, |weight'.w x - weight.w x| ≤ δ)
    (p : ENNReal) [Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    ‖weight'.weigh p f - weight.weigh p f‖ ≤ δ * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (weight'.weigh p f) (weight.weigh p f), weight'.coeFn_weigh p f,
    weight.coeFn_weigh p f] with x first second third
  rw [first, Pi.sub_apply, second, third, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (near x) (norm_nonneg _)

/-- **The norm of the field that is one**, `|Ω|` to the power `1 / p`. -/
noncomputable def _root_.MicroSimulator.normOne (p : ENNReal) (μ : Measure ℝ³) : ℝ :=
  (measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹

/-- Near weights are near as fields. -/
theorem norm_field_sub_le [IsFiniteMeasure μ] (δ_nonneg : 0 ≤ δ)
    (near : ∀ x, |weight'.w x - weight.w x| ≤ δ) (p : ENNReal) :
    ‖weight'.field (μ := μ) p - weight.field p‖ ≤ δ * normOne p μ := by
  rw [mul_comm]
  refine Lp.norm_le_of_ae_bound δ_nonneg ?_
  filter_upwards [Lp.coeFn_sub (weight'.field (μ := μ) p) (weight.field p),
    weight'.coeFn_field (p := p), weight.coeFn_field (p := p)] with x first second third
  rw [first, Pi.sub_apply, second, third]
  exact near x

end Weight

/-! ### Weights that follow the numbers -/

/-- **Weights that vary with the numbers** `z` of a colony: where the numbers are bounded, so are
the weights, and they change by at most a multiple of what the numbers change by. -/
structure Weight.Varies {J : Type*} [Fintype J] {μ : Measure ℝ³} (weight : (J → ℝ) → Weight μ) :
    Prop where
  /-- the weights are bounded where the numbers are -/
  most_le : ∀ R : ℝ, ∃ B, 0 ≤ B ∧ ∀ z, ‖z‖ ≤ R → (weight z).most ≤ B
  /-- they are Lipschitz in the numbers there -/
  near : ∀ R : ℝ, ∃ K, 0 ≤ K ∧ ∀ z z', ‖z‖ ≤ R → ‖z'‖ ≤ R →
    ∀ x, |(weight z).w x - (weight z').w x| ≤ K * ‖z - z'‖

namespace Weight.Varies

variable {J : Type*} [Fintype J] {μ : Measure ℝ³} {weight : (J → ℝ) → Weight μ}

/-- Weights that do not vary. -/
theorem const (weight : Weight μ) : Weight.Varies fun _ : J → ℝ => weight where
  most_le _ := ⟨weight.most, weight.most_nonneg, fun _ _ => le_rfl⟩
  near _ := ⟨0, le_rfl, by simp⟩

variable (varies : Weight.Varies weight)
include varies

/-- **A field that is weighed** varies with the numbers and with the field. -/
theorem isLipschitzWithin_weigh (p : ENNReal) [Fact (1 ≤ p)] (R : ℝ) :
    IsLipschitzWithin R fun q : (J → ℝ) × Lp ℝ p μ => (weight q.1).weigh p q.2 := by
  obtain ⟨B, B_nonneg, most_le⟩ := varies.most_le R
  obtain ⟨K, K_nonneg, near⟩ := varies.near R
  refine ⟨B + K * |R|, by positivity, fun x y x_le y_le => ?_⟩
  have split : (weight x.1).weigh p x.2 - (weight y.1).weigh p y.2 =
      (weight x.1).weigh p (x.2 - y.2) +
        ((weight x.1).weigh p y.2 - (weight y.1).weigh p y.2) := by
    rw [map_sub]
    abel
  have first := ((weight x.1).norm_weigh_le p (x.2 - y.2)).trans
    (mul_le_mul (most_le _ ((norm_fst_le x).trans x_le)) (norm_snd_le (x - y)) (norm_nonneg _)
      B_nonneg)
  have second := (norm_weigh_sub_le (near _ _ ((norm_fst_le x).trans x_le)
    ((norm_fst_le y).trans y_le)) p y.2).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (norm_fst_le (x - y)) K_nonneg)
        (((norm_snd_le y).trans y_le).trans (le_abs_self R)) (norm_nonneg _) (by positivity))
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add first second).trans_eq ?_)
  ring

/-- **The weights as a field** vary with the numbers. -/
theorem isLipschitzWithin_field [IsFiniteMeasure μ] (p : ENNReal) [Fact (1 ≤ p)] (R : ℝ) :
    IsLipschitzWithin R fun z => (weight z).field (μ := μ) p := by
  obtain ⟨K, K_nonneg, near⟩ := varies.near R
  have size : 0 ≤ normOne p μ := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  refine ⟨K * normOne p μ, by positivity, fun x y x_le y_le => ?_⟩
  exact (norm_field_sub_le (by positivity) (near x y x_le y_le) p).trans_eq (by ring)

/-- They vary continuously. -/
theorem continuous_weigh (p : ENNReal) [Fact (1 ≤ p)] :
    Continuous fun q : (J → ℝ) × Lp ℝ p μ => (weight q.1).weigh p q.2 :=
  .of_isLipschitzWithin (varies.isLipschitzWithin_weigh p)

/-- They vary continuously as a field. -/
theorem continuous_field [IsFiniteMeasure μ] (p : ENNReal) [Fact (1 ≤ p)] :
    Continuous fun z => (weight z).field (μ := μ) p :=
  .of_isLipschitzWithin (varies.isLipschitzWithin_field p)

end Weight.Varies

/-! ### The colony -/

/-- **What the cells sense**: each signal as each cell reads it, and the numbers of the cells. -/
abbrev Senses (κ ι J : Type*) := (ι → κ → ℝ) × (J → ℝ)

/-- **The contents** of a colony: each signal, measured by its amount, and the numbers of the
cells. -/
abbrev Contents (μ : Measure ℝ³) (κ J : Type*) := (κ → AmountField μ) × (J → ℝ)

/-- **Contents that are proper**: no signal is negative, and no number is but those that are
`signed`. -/
structure IsProper {μ : Measure ℝ³} {κ J : Type*} (signed : J → Prop) (y : Contents μ κ J) :
    Prop where
  /-- no signal is negative -/
  signals : ∀ k, 0 ≤ y.1 k
  /-- no number is negative that may not be -/
  numbers : ∀ j, ¬signed j → 0 ≤ y.2 j

/-- **A colony whose cells share signals**, with signals indexed by `κ`, cells by `ι`, and the
numbers of the cells by `J`. -/
structure MovingColony (μ : Measure ℝ³) (κ ι J : Type*) [Fintype κ] [Fintype ι] [Fintype J] where
  /-- the weights by which a cell reads and exchanges signals -/
  near : (J → ℝ) → ι → Weight μ
  /-- the weights by which the biomass of a cell covers the space around it -/
  around : (J → ℝ) → ι → Weight μ
  /-- the numbers that may be negative, such as those of a place -/
  signed : J → Prop
  /-- how fast each number changes, at each time -/
  change : ℝ → Senses κ ι J → J → ℝ
  /-- what each cell gives of each signal, negative for what it takes -/
  gives : Senses κ ι J → ι → κ → ℝ
  /-- how fast each cell breaks each signal down -/
  breaks : Senses κ ι J → ι → κ → ℝ
  /-- what is made of each signal at each place without the cells -/
  feed : κ → Weight μ
  /-- a cell reads and exchanges by weights that vary with the numbers -/
  near_varies : ∀ i, Weight.Varies fun z => near z i
  /-- so does its biomass -/
  around_varies : ∀ i, Weight.Varies fun z => around z i
  /-- the numbers change at rates that vary smoothly with what is sensed -/
  change_timed : IsTimedRate change
  /-- so do the gifts -/
  gives_lipschitz : LocallyLipschitz gives
  /-- so does the loss -/
  breaks_lipschitz : LocallyLipschitz breaks
  /-- a number that is zero does not fall, unless it may be negative -/
  change_nonneg : ∀ t s j, ¬signed j → s.2 j = 0 → 0 ≤ change t s j
  /-- a cell takes nothing of a signal of which it reads nothing -/
  gives_nonneg : ∀ s i k, s.1 i k = 0 → 0 ≤ gives s i k
  /-- a cell makes nothing by breaking down -/
  breaks_nonneg : ∀ s i k, 0 ≤ breaks s i k

namespace MovingColony

variable {μ : Measure ℝ³} {κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J]
  (colony : MovingColony μ κ ι J)

/-- **The same colony, from the time `a` on.** -/
def later (a : ℝ) : MovingColony μ κ ι J :=
  { colony with
    change := fun t => colony.change (a + t)
    change_timed := colony.change_timed.later a
    change_nonneg := fun t => colony.change_nonneg (a + t) }

/-- From the time zero on it is the colony itself. -/
theorem later_zero : colony.later 0 = colony := by
  obtain ⟨near, around, signed, change, gives, breaks, feed, _, _, _, _, _, _, _, _⟩ := colony
  simp only [later, zero_add]

/-- What the cells sense of the contents. -/
noncomputable def senses (y : Contents μ κ J) : Senses κ ι J :=
  (fun i k => ‖(colony.near y.2 i).weigh 1 (y.1 k)‖, y.2)

/-- What cell `i` releases of signal `k`. -/
noncomputable def releases (s : Senses κ ι J) (i : ι) (k : κ) : ℝ :=
  max (colony.gives s i k) 0

/-- What cell `i` takes up of signal `k`. -/
noncomputable def takes (s : Senses κ ι J) (i : ι) (k : κ) : ℝ :=
  max (-colony.gives s i k) 0

variable [IsFiniteMeasure μ]

/-- **How fast signal `k` changes at each place**, where the cells sense `s` and the signal is `f`:
what each cell releases, spread by its weights, less what it takes up, in proportion to what is
there as well, and less what its biomass breaks down, and what is made without the cells. -/
noncomputable def signalRate (p : ENNReal) [Fact (1 ≤ p)] (s : Senses κ ι J) (k : κ)
    (f : Lp ℝ p μ) : Lp ℝ p μ :=
  ∑ i, (colony.releases s i k • (colony.near s.2 i).field p -
    (colony.takes s i k / s.1 i k) • (colony.near s.2 i).weigh p f -
    colony.breaks s i k • (colony.around s.2 i).weigh p f) + (colony.feed k).field p

/-- **How fast the contents change**, at the time `t`. -/
noncomputable def reaction (t : ℝ) (y : Contents μ κ J) : Contents μ κ J :=
  (fun k => colony.signalRate 1 (colony.senses y) k (y.1 k), colony.change t (colony.senses y))

/-- The rate is the same for a signal measured by its amount. -/
theorem toAmount_signalRate (s : Senses κ ι J) (k : κ) (f : Lp ℝ 2 μ) :
    toAmount μ (colony.signalRate 2 s k f) = colony.signalRate 1 s k (toAmount μ f) := by
  simp only [signalRate, map_add, map_sum, map_sub, map_smul, Weight.toAmount_field,
    Weight.weigh_toAmount]

/-- **The signal rate against a field `φ`**: each cell in turn, as it reads `φ` and the product of
the signal with `φ`, and what is made without them. -/
theorem integral_signalRate_mul (s : Senses κ ι J) (k : κ) (f : Lp ℝ 2 μ) {φ : ℝ³ → ℝ}
    (integrable : ∀ g : Lp ℝ 2 μ, Integrable (fun x => g x * φ x) μ) :
    ∫ x, colony.signalRate 2 s k f x * φ x ∂μ =
      ∑ i, (colony.releases s i k * ∫ x, (colony.near s.2 i).w x * φ x ∂μ -
        colony.takes s i k / s.1 i k * ∫ x, (colony.near s.2 i).w x * (f x * φ x) ∂μ -
        colony.breaks s i k * ∫ x, (colony.around s.2 i).w x * (f x * φ x) ∂μ) +
          ∫ x, (colony.feed k).w x * φ x ∂μ := by
  let against : Lp ℝ 2 μ →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ x, g x * φ x ∂μ
      map_add' := fun g h => by
        rw [← integral_add (integrable g) (integrable h)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g h] with x same
        rw [same, Pi.add_apply, add_mul]
      map_smul' := fun a g => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul a g] with x same
        rw [same, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  have weighed (weight : Weight μ) :
      against (weight.weigh 2 f) = ∫ x, weight.w x * (f x * φ x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [weight.coeFn_weigh 2 f] with x same
    rw [same, mul_assoc]
  have weights (weight : Weight μ) : against (weight.field 2) = ∫ x, weight.w x * φ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [weight.coeFn_field (p := 2)] with x same
    rw [same]
  change against (colony.signalRate 2 s k f) = _
  simp only [signalRate, map_add, map_sum, map_sub, map_smul, smul_eq_mul, weighed, weights]

/-! ### It is Lipschitz -/

omit [IsFiniteMeasure μ] in
/-- A signal is at most the contents. -/
theorem norm_signal_le (y : Contents μ κ J) (k : κ) : ‖y.1 k‖ ≤ ‖y‖ :=
  (norm_le_pi_norm y.1 k).trans (norm_fst_le y)

omit [IsFiniteMeasure μ] in
/-- **A signal that is weighed** varies with the contents, by weights that follow the numbers. -/
theorem _root_.MicroSimulator.Weight.Varies.isLipschitzWithin_signal {weight : (J → ℝ) → Weight μ}
    (varies : Weight.Varies weight) (k : κ) (R : ℝ) :
    IsLipschitzWithin R fun y : Contents μ κ J => (weight y.2).weigh 1 (y.1 k) := by
  have part (y : Contents μ κ J) : ‖(y.2, y.1 k)‖ ≤ ‖y‖ :=
    max_le (norm_snd_le y) (norm_signal_le y k)
  obtain ⟨K, K_nonneg, near⟩ := varies.isLipschitzWithin_weigh 1 R
  exact ⟨K, K_nonneg, fun x y x_le y_le =>
    (near (x.2, x.1 k) (y.2, y.1 k) ((part x).trans x_le) ((part y).trans y_le)).trans
      (mul_le_mul_of_nonneg_left (part (x - y)) K_nonneg)⟩

omit [IsFiniteMeasure μ] in
/-- The numbers are part of the contents. -/
theorem isLipschitzWithin_numbers (R : ℝ) : IsLipschitzWithin R fun y : Contents μ κ J => y.2 :=
  .of_le zero_le_one fun x y => (norm_snd_le (x - y)).trans_eq (one_mul _).symm

omit [IsFiniteMeasure μ] in
/-- What the cells sense varies with the contents. -/
theorem isLipschitzWithin_senses (R : ℝ) : IsLipschitzWithin R colony.senses :=
  .prodMk (.pi fun i => .pi fun k => ((colony.near_varies i).isLipschitzWithin_signal k R).norm)
    (isLipschitzWithin_numbers R)

omit [IsFiniteMeasure μ] in
/-- So does anything that varies with what they sense. -/
theorem isLipschitzWithin_comp_senses {F : Type*} [NormedAddCommGroup F] {f : Senses κ ι J → F}
    (hf : LocallyLipschitz f) (R : ℝ) : IsLipschitzWithin R fun y => f (colony.senses y) := by
  obtain ⟨M, _, within⟩ := (colony.isLipschitzWithin_senses R).exists_le
  exact (IsLipschitzWithin.of_locallyLipschitz hf).comp (colony.isLipschitzWithin_senses R) within

/-- One component of what is Lipschitz. -/
theorem _root_.MicroSimulator.IsLipschitzWithin.apply {E A : Type*} [NormedAddCommGroup E]
    [Fintype A] {F : A → Type*} [∀ a, NormedAddCommGroup (F a)] {R : ℝ} {f : E → ∀ a, F a}
    (hf : IsLipschitzWithin R f) (a : A) : IsLipschitzWithin R fun x => f x a := by
  obtain ⟨K, K_nonneg, le⟩ := hf
  exact ⟨K, K_nonneg, fun x y x_le y_le => (norm_le_pi_norm (f x - f y) a).trans
    (le x y x_le y_le)⟩

/-- What is not negative of a rate. -/
theorem _root_.MicroSimulator.IsLipschitzWithin.max_zero {E : Type*} [NormedAddCommGroup E] {R : ℝ}
    {f : E → ℝ} (hf : IsLipschitzWithin R f) : IsLipschitzWithin R fun x => max (f x) 0 := by
  obtain ⟨K, K_nonneg, le⟩ := hf
  exact ⟨K, K_nonneg, fun x y x_le y_le => (abs_max_sub_max_le_abs _ _ _).trans
    (le x y x_le y_le)⟩

omit [IsFiniteMeasure μ] in
/-- **What a cell takes up is at most a multiple of what it reads**, whatever the cells sense below
a bound. -/
theorem exists_takes_le_read (R : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ s : Senses κ ι J, ‖s‖ ≤ R → ∀ i k,
    0 ≤ s.1 i k → colony.takes s i k ≤ L * s.1 i k := by
  classical
  obtain ⟨L, L_nonneg, near⟩ :=
    IsLipschitzWithin.of_locallyLipschitz (R := R) colony.gives_lipschitz
  refine ⟨L, L_nonneg, fun s s_le i k read_nonneg => ?_⟩
  -- the same with nothing read of this signal
  let none : Senses κ ι J := (Function.update s.1 i (Function.update (s.1 i) k 0), s.2)
  have entry (i' k') : none.1 i' k' = if i' = i ∧ k' = k then 0 else s.1 i' k' := by
    by_cases first : i' = i
    · subst first
      by_cases second : k' = k
      · subst second
        simp [none]
      · simp [none, second]
    · simp [none, first]
  have none_le : ‖none‖ ≤ R := by
    have R_nonneg := (norm_nonneg _).trans s_le
    refine max_le ((pi_norm_le_iff_of_nonneg R_nonneg).mpr fun i' =>
      (pi_norm_le_iff_of_nonneg R_nonneg).mpr fun k' => ?_) ((norm_snd_le s).trans s_le)
    rw [entry]
    split_ifs
    · simpa using R_nonneg
    · exact ((norm_le_pi_norm (s.1 i') k').trans (norm_le_pi_norm s.1 i')).trans
        ((norm_fst_le s).trans s_le)
  have distance : ‖none - s‖ ≤ s.1 i k := by
    refine max_le ((pi_norm_le_iff_of_nonneg read_nonneg).mpr fun i' =>
      (pi_norm_le_iff_of_nonneg read_nonneg).mpr fun k' => ?_) (by simpa [none] using read_nonneg)
    change ‖none.1 i' k' - s.1 i' k'‖ ≤ _
    rw [entry]
    split_ifs with same
    · obtain ⟨rfl, rfl⟩ := same
      rw [zero_sub, norm_neg, Real.norm_of_nonneg read_nonneg]
    · simpa using read_nonneg
  have least := colony.gives_nonneg none i k (by simp [entry])
  have change := (norm_le_pi_norm (colony.gives none i - colony.gives s i) k).trans
    ((norm_le_pi_norm (colony.gives none - colony.gives s) i).trans (near none s none_le s_le))
  have rises := (le_abs_self _).trans change
  simp only [Pi.sub_apply] at rises
  refine max_le ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_left distance L_nonneg]

omit [IsFiniteMeasure μ] in
/-- It is so for what cells sense of contents below a bound. -/
theorem exists_takes_le (R : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ y : Contents μ κ J, ‖y‖ ≤ R → ∀ i k,
    colony.takes (colony.senses y) i k ≤ L * ‖(colony.near y.2 i).weigh 1 (y.1 k)‖ := by
  obtain ⟨M, _, within⟩ := (colony.isLipschitzWithin_senses R).exists_le
  obtain ⟨L, L_nonneg, takes_le⟩ := colony.exists_takes_le_read M
  exact ⟨L, L_nonneg, fun y y_le i k => takes_le _ (within y y_le) i k (norm_nonneg _)⟩

/-- **The signal rates are Lipschitz** wherever the contents are bounded. -/
theorem isLipschitzWithin_signalRates (R : ℝ) :
    IsLipschitzWithin R fun y k => colony.signalRate 1 (colony.senses y) k (y.1 k) := by
  refine .pi fun k => .add (.sum fun i => .sub (.sub ?_ ?_) ?_) (.of_le le_rfl fun _ _ => by
    rw [sub_self, norm_zero, zero_mul])
  · exact (((colony.isLipschitzWithin_comp_senses colony.gives_lipschitz R).apply i).apply
      k).max_zero.smul (((colony.near_varies i).isLipschitzWithin_field 1 R).comp
        (isLipschitzWithin_numbers R) fun y y_le => (norm_snd_le y).trans y_le)
  · obtain ⟨L, L_nonneg, takes_le⟩ := colony.exists_takes_le R
    obtain ⟨W, W_nonneg, weighed⟩ := (colony.near_varies i).isLipschitzWithin_signal k R
    obtain ⟨K, K_nonneg, near⟩ := (((colony.isLipschitzWithin_comp_senses colony.gives_lipschitz
      R).apply i).apply k).neg.max_zero
    refine ⟨2 * L * W + K, by positivity, fun x y x_le y_le => ?_⟩
    refine (norm_share_sub_le L_nonneg (le_max_right _ _) (takes_le x x_le i k)).trans ?_
    rw [add_mul, mul_assoc (2 * L)]
    exact add_le_add (mul_le_mul_of_nonneg_left (weighed x y x_le y_le) (by positivity))
      (near x y x_le y_le)
  · exact .smul (((colony.isLipschitzWithin_comp_senses colony.breaks_lipschitz R).apply i).apply
      k) ((colony.around_varies i).isLipschitzWithin_signal k R)

/-- **The reaction is Lipschitz** wherever the contents are bounded, at all times alike. -/
theorem exists_reaction_sub_le (R : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
    ‖colony.reaction t x - colony.reaction t y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨K, K_nonneg, signals⟩ := colony.isLipschitzWithin_signalRates R
  obtain ⟨M, _, within⟩ := (colony.isLipschitzWithin_senses R).exists_le
  obtain ⟨L, L_nonneg, senses⟩ := colony.isLipschitzWithin_senses R
  obtain ⟨K', K'_nonneg, numbers⟩ := colony.change_timed.near M
  refine ⟨K + K' * L, by positivity, fun t x y x_le y_le => max_le ?_ ?_⟩
  · exact (signals x y x_le y_le).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
  · refine (numbers t _ _ (within x x_le) (within y y_le)).trans
      ((mul_le_mul_of_nonneg_left (senses x y x_le y_le) K'_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left K_nonneg) (norm_nonneg _)

omit [IsFiniteMeasure μ] in
/-- What the cells sense varies continuously with the contents. -/
theorem continuous_senses : Continuous colony.senses :=
  .of_isLipschitzWithin colony.isLipschitzWithin_senses

/-- **The reaction, with a shift, is one in every ball**, as `IsReactionWithin` asks. -/
theorem exists_isReactionWithin (R v : ℝ) :
    ∃ K C : ℝ, 0 ≤ K ∧ IsReactionWithin R (fun t y => v • y + colony.reaction t y) K C := by
  obtain ⟨K, K_nonneg, near⟩ := colony.exists_reaction_sub_le R
  obtain ⟨C, C_le⟩ := colony.change_timed.zero_le
  obtain ⟨K', K'_nonneg, numbers⟩ := colony.change_timed.near ‖colony.senses 0‖
  let c := ‖fun k => colony.signalRate 1 (colony.senses 0) k ((0 : Contents μ κ J).1 k)‖
  refine ⟨|v| + K, c + (C + K' * ‖colony.senses 0‖), by positivity, ?_, fun y continuous => ?_,
    fun t => ?_⟩
  · intro t x y x_le y_le
    rw [add_sub_add_comm, ← smul_sub, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (near t x y x_le y_le))
    rw [norm_smul, Real.norm_eq_abs]
  · refine (continuous.const_smul v).aestronglyMeasurable.add ?_
    exact ((Continuous.of_isLipschitzWithin colony.isLipschitzWithin_signalRates).comp
      continuous).aestronglyMeasurable.prodMk (colony.change_timed.along
        (colony.continuous_senses.comp continuous)).aestronglyMeasurable
  · rw [smul_zero, zero_add]
    have C_nonneg : 0 ≤ C := (norm_nonneg _).trans (C_le 0)
    have := numbers t (colony.senses 0) 0 le_rfl (by simp)
    rw [sub_zero] at this
    have := norm_sub_norm_le (colony.change t (colony.senses 0)) (colony.change t 0)
    have := C_le t
    exact max_le (le_add_of_nonneg_right (by positivity)) (by
      change ‖colony.change t (colony.senses 0)‖ ≤ _
      linarith [norm_nonneg fun k => colony.signalRate 1 (colony.senses 0) k
        ((0 : Contents μ κ J).1 k)])

/-! ### It makes nothing negative -/

/-- **The reaction takes at most a multiple of what is there**, wherever the contents are bounded.
So the contents that it would make negative are none. -/
theorem exists_shift (R : ℝ) : ∃ v : ℝ, 0 ≤ v ∧ ∀ (t : ℝ) (y : Contents μ κ J), ‖y‖ ≤ R →
    IsProper colony.signed y → IsProper colony.signed (v • y + colony.reaction t y) := by
  classical
  obtain ⟨L, L_nonneg, takes_le⟩ := colony.exists_takes_le R
  obtain ⟨B, B_nonneg, breaks_le⟩ :=
    (colony.isLipschitzWithin_comp_senses colony.breaks_lipschitz R).exists_le
  obtain ⟨M, _, within⟩ := (colony.isLipschitzWithin_senses R).exists_le
  obtain ⟨K, K_nonneg, near⟩ := colony.change_timed.near M
  choose N N_nonneg near_le using fun i => (colony.near_varies i).most_le R
  choose A A_nonneg around_le using fun i => (colony.around_varies i).most_le R
  let lost : ℝ := ∑ i, (L * N i + B * A i)
  have lost_nonneg : 0 ≤ lost := Finset.sum_nonneg fun i _ => add_nonneg
    (mul_nonneg L_nonneg (N_nonneg i)) (mul_nonneg B_nonneg (A_nonneg i))
  refine ⟨lost + K, by positivity, fun t y y_le proper => ⟨fun k => ?_, fun j unsigned => ?_⟩⟩
  · -- a signal
    have c_nonneg : 0 ≤ y.1 k := proper.signals k
    have part (i : ι) : -((L * N i + B * A i) • y.1 k) ≤
        colony.releases (colony.senses y) i k • (colony.near y.2 i).field 1 -
          (colony.takes (colony.senses y) i k / (colony.senses y).1 i k) •
            (colony.near y.2 i).weigh 1 (y.1 k) -
          colony.breaks (colony.senses y) i k • (colony.around y.2 i).weigh 1 (y.1 k) := by
      have read_nonneg : 0 ≤ (colony.senses y).1 i k := norm_nonneg _
      have share_le : colony.takes (colony.senses y) i k / (colony.senses y).1 i k ≤ L :=
        div_le_of_le_mul₀ read_nonneg L_nonneg (takes_le y y_le i k)
      have broken_le : colony.breaks (colony.senses y) i k ≤ B := (le_abs_self _).trans
        (((norm_le_pi_norm (colony.breaks (colony.senses y) i) k).trans
          (norm_le_pi_norm (colony.breaks (colony.senses y)) i)).trans (breaks_le y y_le))
      have first := (colony.near y.2 i).smul_weigh_le (p := 1)
        (div_nonneg (le_max_right _ _) read_nonneg) share_le c_nonneg
      have second := (colony.around y.2 i).smul_weigh_le (p := 1)
        (colony.breaks_nonneg (colony.senses y) i k) broken_le c_nonneg
      have third : 0 ≤ colony.releases (colony.senses y) i k • (colony.near y.2 i).field 1 :=
        smul_field_nonneg (le_max_right _ _) (colony.near y.2 i).field_nonneg
      have y_le' := (norm_snd_le y).trans y_le
      have more {a b : ℝ} (le : a ≤ b) : a • y.1 k ≤ b • y.1 k := by
        rw [← sub_nonneg, ← sub_smul]
        exact smul_field_nonneg (sub_nonneg.mpr le) c_nonneg
      have first' := first.trans
        (more (mul_le_mul_of_nonneg_left (near_le i y.2 y_le') L_nonneg))
      have second' := second.trans
        (more (mul_le_mul_of_nonneg_left (around_le i y.2 y_le') B_nonneg))
      rw [add_smul, neg_add, sub_sub, sub_eq_add_neg, neg_add]
      exact le_add_of_nonneg_of_le third (add_le_add (neg_le_neg first') (neg_le_neg second'))
    have all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => part i
    rw [Finset.sum_neg_distrib, ← Finset.sum_smul] at all
    have rest : 0 ≤ K • y.1 k := smul_field_nonneg K_nonneg c_nonneg
    change 0 ≤ (lost + K) • y.1 k + colony.signalRate 1 (colony.senses y) k (y.1 k)
    rw [add_smul]
    refine (add_nonneg (add_nonneg rest (neg_le_iff_add_nonneg'.mp all))
      (colony.feed k).field_nonneg).trans_eq ?_
    have sum (a b c d : AmountField μ) : a + (b + c) + d = b + a + (c + d) := by abel
    exact sum _ _ _ _
  · -- a number
    have z_nonneg : 0 ≤ y.2 j := proper.numbers j unsigned
    set s := colony.senses y
    let gone : Senses κ ι J := (s.1, Function.update s.2 j 0)
    have gone_le : ‖gone‖ ≤ M := by
      have M_nonneg := (norm_nonneg _).trans (within y y_le)
      refine max_le ((norm_fst_le s).trans (within y y_le))
        ((pi_norm_le_iff_of_nonneg M_nonneg).mpr fun j' => ?_)
      by_cases same : j' = j
      · subst same
        simpa [gone] using M_nonneg
      · simpa [gone, same] using
          (norm_le_pi_norm s.2 j').trans ((norm_snd_le s).trans (within y y_le))
    have distance : ‖gone - s‖ ≤ y.2 j := by
      refine max_le (by simpa [gone] using z_nonneg)
        ((pi_norm_le_iff_of_nonneg z_nonneg).mpr fun j' => ?_)
      by_cases same : j' = j
      · subst same
        simp [gone, s, senses, abs_of_nonneg z_nonneg]
      · simpa [gone, same] using z_nonneg
    have least := colony.change_nonneg t gone j unsigned (by simp [gone])
    have rises := (le_abs_self _).trans
      ((norm_le_pi_norm (colony.change t gone - colony.change t s) j).trans
        (near t gone s gone_le (within y y_le)))
    simp only [Pi.sub_apply] at rises
    change 0 ≤ (lost + K) * y.2 j + colony.change t s j
    nlinarith [mul_le_mul_of_nonneg_left distance K_nonneg, mul_nonneg lost_nonneg z_nonneg]

end MovingColony

end MicroSimulator
