module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd /- integral_kernel -/
public import Mathlib.Analysis.SpecialFunctions.Exp /- exp -/

/-!
# The law of a step to the first order

In a short step an event of the kind `i` comes with a probability near an amount `a i`, which is its
rate times the length of the step, and nothing comes with a probability near one less all of these.
That two events come is of the second order. So the law of what the step leaves is nearly

  `quiet + ∑ i, a i • (one i - quiet)`

where `quiet` is the law of what a step without an event leaves, and `one i` that of what a step
with the event `i` alone does. `IsNearlyLaw` says so by the expected value of every bounded
quantity, with an error `e`.

There are many ways to draw events that all have this law. An event may come by a trial of its own,
`IsNearlyLaw.trial`, with the probability `1 - exp(-a)` or `a` itself. Several may race, where the
first of them comes after one wait and is then chosen by its share of the rates,
`IsNearlyLaw.race`. A step may do one of these after the other, `IsNearlyLaw.comp`. Two steps that
have the law for the same amounts are nearly the same, `IsNearlyLaw.abs_sub_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MicroSimulator

variable {ι ι' S : Type*} [MeasurableSpace S]

/-- **A law is nearly that of a step in which the events of `J` come by the amounts `a`**: the
expected value of a quantity of a size of at most `C` is right up to `C * e`. -/
def IsNearlyLaw (μ : Measure S) (J : Finset ι) (a : ι → ℝ) (quiet : Measure S) (one : ι → Measure S)
    (e : ℝ) : Prop :=
  ∀ (g : S → ℝ) (C : ℝ), Measurable g → (∀ s, |g s| ≤ C) →
    |∫ s, g s ∂μ - (∫ s, g s ∂quiet + ∑ i ∈ J, a i * (∫ s, g s ∂one i - ∫ s, g s ∂quiet))| ≤ C * e

/-- What is measurable and has a bound can be integrated. -/
theorem integrable_of_abs_le (μ : Measure S) [IsProbabilityMeasure μ] {g : S → ℝ} {C : ℝ}
    (g_meas : Measurable g) (g_le : ∀ s, |g s| ≤ C) : Integrable g μ :=
  .of_bound g_meas.aestronglyMeasurable C (.of_forall g_le)

/-- An expected value has the bound of its quantity. -/
theorem abs_integral_le (μ : Measure S) [IsProbabilityMeasure μ] {g : S → ℝ} {C : ℝ}
    (g_le : ∀ s, |g s| ≤ C) : |∫ s, g s ∂μ| ≤ C := by
  have le : ∀ᵐ s ∂μ, ‖g s‖ ≤ C := .of_forall g_le
  simpa using norm_integral_le_of_norm_le_const le

/-- Two expected values of one quantity are no further apart than its values. -/
theorem abs_integral_sub_integral_le (μ ν : Measure S) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : S → ℝ} {C : ℝ} (g_le : ∀ s, |g s| ≤ C) :
    |∫ s, g s ∂μ - ∫ s, g s ∂ν| ≤ 2 * C := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (abs_integral_le _ g_le) (abs_integral_le _ g_le))

/-- **The law of a step in which one of some events may come**, `i` with the probability `p i`, and
`next i` is the law of what follows it. -/
noncomputable def mixture (J : Finset ι) (p : ι → ℝ) (quiet : Measure S) (next : ι → Measure S) :
    Measure S :=
  ENNReal.ofReal (1 - ∑ i ∈ J, p i) • quiet + ∑ i ∈ J, ENNReal.ofReal (p i) • next i

/-- The expected values of such a step. -/
theorem integral_mixture {J : Finset ι} {p : ι → ℝ} {quiet : Measure S} {next : ι → Measure S}
    [IsProbabilityMeasure quiet] [∀ i, IsProbabilityMeasure (next i)] (p_nonneg : ∀ i ∈ J, 0 ≤ p i)
    (sum_le : ∑ i ∈ J, p i ≤ 1) {g : S → ℝ} {C : ℝ} (g_meas : Measurable g)
    (g_le : ∀ s, |g s| ≤ C) :
    ∫ s, g s ∂mixture J p quiet next =
      (1 - ∑ i ∈ J, p i) * ∫ s, g s ∂quiet + ∑ i ∈ J, p i * ∫ s, g s ∂next i := by
  have part (i : ι) : Integrable g (ENNReal.ofReal (p i) • next i) :=
    (integrable_of_abs_le _ g_meas g_le).smul_measure ENNReal.ofReal_ne_top
  rw [mixture, integral_add_measure ((integrable_of_abs_le _ g_meas g_le).smul_measure
    ENNReal.ofReal_ne_top) (integrable_finsetSum_measure.mpr fun i _ => part i),
    integral_finsetSum_measure fun i _ => part i, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr sum_le), smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun i i_mem => ?_)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (p_nonneg i i_mem), smul_eq_mul]

/-- The probability that a wait is less than `a` is `a`, up to the second order. -/
theorem abs_one_sub_exp_sub_le {a : ℝ} (a_nonneg : 0 ≤ a) : |1 - Real.exp (-a) - a| ≤ a ^ 2 := by
  have above := Real.add_one_le_exp (-a)
  have pos : 0 < 1 + a := by linarith
  have inv : Real.exp (-a) ≤ (1 + a)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ pos (by linarith [Real.add_one_le_exp a])
  have below : (1 + a)⁻¹ ≤ 1 - a + a ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ pos]
    have := pow_nonneg a_nonneg 3
    linarith [(by ring : (1 - a + a ^ 2) * (1 + a) = 1 + a ^ 3)]
  exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg a]⟩

namespace IsNearlyLaw

variable {μ μ' quiet : Measure S} {J : Finset ι} {a : ι → ℝ} {one : ι → Measure S} {e e' : ℝ}

/-- **Two laws for the same amounts are nearly the same.** -/
theorem abs_sub_le (near : IsNearlyLaw μ J a quiet one e) (near' : IsNearlyLaw μ' J a quiet one e')
    {g : S → ℝ} {C : ℝ} (g_meas : Measurable g) (g_le : ∀ s, |g s| ≤ C) :
    |∫ s, g s ∂μ - ∫ s, g s ∂μ'| ≤ C * (e + e') := by
  have first := near g C g_meas g_le
  have second := near' g C g_meas g_le
  rw [abs_sub_comm] at second
  rw [mul_add]
  exact (_root_.abs_sub_le _ _ _).trans (add_le_add first second)

/-- **A mixture has the law** if the event `i` comes with a probability `p i` near its amount, and
what then follows hardly ever changes what it leaves. -/
theorem of_mixture [IsProbabilityMeasure quiet] [∀ i, IsProbabilityMeasure (one i)]
    {p : ι → ℝ} {next : ι → Measure S} [∀ i, IsProbabilityMeasure (next i)] {δ : ℝ}
    (p_nonneg : ∀ i ∈ J, 0 ≤ p i) (sum_le : ∑ i ∈ J, p i ≤ 1) (off : ∑ i ∈ J, |p i - a i| ≤ e)
    (stays : ∀ i ∈ J, ∀ (g : S → ℝ) (C : ℝ), Measurable g → (∀ s, |g s| ≤ C) →
      |∫ s, g s ∂next i - ∫ s, g s ∂one i| ≤ C * δ) :
    IsNearlyLaw (mixture J p quiet next) J a quiet one (2 * e + (∑ i ∈ J, p i) * δ) := by
  intro g C g_meas g_le
  have C_nonneg : 0 ≤ C := (abs_nonneg _).trans (abs_integral_le quiet g_le)
  have split : ∫ s, g s ∂mixture J p quiet next - (∫ s, g s ∂quiet +
      ∑ i ∈ J, a i * (∫ s, g s ∂one i - ∫ s, g s ∂quiet)) =
        ∑ i ∈ J, ((p i - a i) * (∫ s, g s ∂one i - ∫ s, g s ∂quiet) +
          p i * (∫ s, g s ∂next i - ∫ s, g s ∂one i)) := by
    have each (i : ι) : (p i - a i) * (∫ s, g s ∂one i - ∫ s, g s ∂quiet) +
        p i * (∫ s, g s ∂next i - ∫ s, g s ∂one i) = p i * ∫ s, g s ∂next i -
          p i * ∫ s, g s ∂quiet - a i * (∫ s, g s ∂one i - ∫ s, g s ∂quiet) := by ring
    rw [integral_mixture p_nonneg sum_le g_meas g_le, Finset.sum_congr rfl fun i _ => each i,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [split]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i i_mem =>
    (abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
      (abs_integral_sub_integral_le _ _ g_le) (abs_nonneg _))) ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (stays i i_mem g C g_meas g_le) (abs_nonneg _))))).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_congr rfl fun i i_mem => abs_of_nonneg (p_nonneg i i_mem)]
  have := mul_le_mul_of_nonneg_right off (by positivity : 0 ≤ 2 * C)
  linarith

/-- **An event that comes by a trial of its own has the law**, for a probability `p` near its
amount. -/
theorem trial [IsProbabilityMeasure quiet] {event : Measure S} [IsProbabilityMeasure event]
    {p a : ℝ} (p_nonneg : 0 ≤ p) (p_le : p ≤ 1) (off : |p - a| ≤ e) :
    IsNearlyLaw (mixture {()} (fun _ => p) quiet fun _ => event) {()} (fun _ => a) quiet
      (fun _ => event) (2 * e) := by
  have near := of_mixture (J := {()}) (a := fun _ => a) (quiet := quiet) (one := fun _ => event)
    (p := fun _ => p) (next := fun _ => event) (δ := 0) (e := e) (fun _ _ => p_nonneg)
    (by simpa using p_le) (by simpa using off) (fun _ _ g C _ _ => by simp)
  simpa using near

/-- **Events that race have the law.** The first of them comes after one wait, at the sum of their
rates, and is then chosen by its share. After the event `i` the step goes on by the law `next i`,
which hardly ever changes what the event leaves. -/
theorem race [IsProbabilityMeasure quiet] [∀ i, IsProbabilityMeasure (one i)]
    {next : ι → Measure S} [∀ i, IsProbabilityMeasure (next i)] {δ : ℝ}
    (a_nonneg : ∀ i ∈ J, 0 ≤ a i) (δ_nonneg : 0 ≤ δ)
    (stays : ∀ i ∈ J, ∀ (g : S → ℝ) (C : ℝ), Measurable g → (∀ s, |g s| ≤ C) →
      |∫ s, g s ∂next i - ∫ s, g s ∂one i| ≤ C * δ) :
    IsNearlyLaw (mixture J (fun i => (1 - Real.exp (-∑ j ∈ J, a j)) * (a i / ∑ j ∈ J, a j)) quiet
      next) J a quiet one (2 * (∑ i ∈ J, a i) ^ 2 + (∑ i ∈ J, a i) * δ) := by
  set A := ∑ j ∈ J, a j
  have A_nonneg : 0 ≤ A := Finset.sum_nonneg a_nonneg
  have early : 0 ≤ 1 - Real.exp (-A) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have early_le : 1 - Real.exp (-A) ≤ A := by linarith [Real.add_one_le_exp (-A)]
  have shares : ∑ i ∈ J, (1 - Real.exp (-A)) * (a i / A) = 1 - Real.exp (-A) := by
    rw [← Finset.mul_sum, ← Finset.sum_div]
    rcases A_nonneg.eq_or_lt with zero | A_pos
    · simp [← zero]
    · rw [div_self A_pos.ne', mul_one]
  have off : ∑ i ∈ J, |(1 - Real.exp (-A)) * (a i / A) - a i| ≤ A ^ 2 := by
    rcases A_nonneg.eq_or_lt with zero | A_pos
    · have none (i) (i_mem : i ∈ J) : a i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg a_nonneg).mp zero.symm i i_mem
      rw [Finset.sum_eq_zero fun i i_mem => by simp [none i i_mem]]
      positivity
    have each (i) (i_mem : i ∈ J) : |(1 - Real.exp (-A)) * (a i / A) - a i| =
        |1 - Real.exp (-A) - A| * (a i / A) := by
      rw [← abs_of_nonneg (div_nonneg (a_nonneg i i_mem) A_nonneg), ← abs_mul, abs_of_nonneg
        (div_nonneg (a_nonneg i i_mem) A_nonneg), sub_mul _ A, mul_div_cancel₀ _ A_pos.ne']
    rw [Finset.sum_congr rfl each, ← Finset.mul_sum, ← Finset.sum_div, div_self A_pos.ne', mul_one]
    exact abs_one_sub_exp_sub_le A_nonneg
  have near := of_mixture (quiet := quiet) (fun i i_mem => mul_nonneg early
    (div_nonneg (a_nonneg i i_mem) A_nonneg)) (shares.trans_le (by linarith [Real.exp_nonneg (-A)]))
      off stays
  rw [shares] at near
  intro g C g_meas g_le
  have C_nonneg : 0 ≤ C := (abs_nonneg _).trans (abs_integral_le quiet g_le)
  refine (near g C g_meas g_le).trans (mul_le_mul_of_nonneg_left ?_ C_nonneg)
  have := mul_le_mul_of_nonneg_right early_le δ_nonneg
  linarith

/-- **One rule after another has the law.** The first changes the state `s` by the events of `J`, if
at all. What follows it is `κ`, which has the law with the events of `J'` where the first does
nothing, and which hardly ever does more than the step `still` without an event after one of the
first. Together they have the law with the events of both. -/
theorem comp {s : S} [∀ i, IsProbabilityMeasure (one i)] {κ still : Kernel S S} [IsMarkovKernel κ]
    [IsMarkovKernel still] {J' : Finset ι'} {b : ι' → ℝ} {one' : ι' → Measure S}
    [∀ i, IsProbabilityMeasure (one' i)] {δ : ℝ} (a_nonneg : ∀ i ∈ J, 0 ≤ a i)
    (b_nonneg : ∀ i ∈ J', 0 ≤ b i) (first : IsNearlyLaw μ J a (.dirac s) one e)
    (second : IsNearlyLaw (κ s) J' b (still s) one' e')
    (calm : ∀ i ∈ J, ∀ᵐ t ∂one i, ∀ (g : S → ℝ) (C : ℝ), Measurable g → (∀ s, |g s| ≤ C) →
      |∫ s, g s ∂κ t - ∫ s, g s ∂still t| ≤ C * δ) [IsProbabilityMeasure μ] :
    IsNearlyLaw (μ.bind κ) (J.disjSum J') (Sum.elim a b) (still s)
      (Sum.elim (fun i => (one i).bind still) one')
      (e + e' + (∑ i ∈ J, a i) * (δ + e' + 2 * ∑ i ∈ J', b i)) := by
  intro g C g_meas g_le
  have h_meas (η : Kernel S S) [IsMarkovKernel η] : Measurable fun t => ∫ s, g s ∂η t :=
    (g_meas.stronglyMeasurable.integral_kernel).measurable
  have h_le (η : Kernel S S) [IsMarkovKernel η] (t : S) : |∫ s, g s ∂η t| ≤ C :=
    abs_integral_le _ g_le
  have bound (ν : Measure S) [IsProbabilityMeasure ν] (η : Kernel S S) [IsMarkovKernel η] :
      ∫ s, g s ∂ν.bind η = ∫ t, ∫ s, g s ∂η t ∂ν := by
    have same : ν.bind η = (η ∘ₖ Kernel.const Unit ν) () := by
      rw [Kernel.comp_apply, Kernel.const_apply]
    rw [same, Kernel.integral_comp (integrable_of_abs_le _ g_meas g_le), Kernel.const_apply]
  have one_first := first _ C (h_meas κ) (h_le κ)
  have one_second := second g C g_meas g_le
  rw [integral_dirac' _ _ (h_meas κ).stronglyMeasurable] at one_first
  have after (i) (i_mem : i ∈ J) : |∫ t, ∫ s, g s ∂κ t ∂one i - ∫ t, ∫ s, g s ∂still t ∂one i| ≤
      C * δ := by
    rw [← integral_sub (integrable_of_abs_le _ (h_meas κ) (h_le κ))
      (integrable_of_abs_le _ (h_meas still) (h_le still))]
    have le : ∀ᵐ t ∂one i, ‖∫ s, g s ∂κ t - ∫ s, g s ∂still t‖ ≤ C * δ :=
      (calm i i_mem).mono fun t near => near g C g_meas g_le
    simpa using norm_integral_le_of_norm_le_const le
  have others : |∑ i ∈ J', b i * (∫ s, g s ∂one' i - ∫ s, g s ∂still s)| ≤
      (∑ i ∈ J', b i) * (2 * C) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i i_mem => ?_)
    rw [abs_mul, abs_of_nonneg (b_nonneg i i_mem)]
    exact mul_le_mul_of_nonneg_left (abs_integral_sub_integral_le _ _ g_le) (b_nonneg i i_mem)
  rw [bound μ κ, Finset.sum_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, bound]
  set h := ∫ s, g s ∂κ s
  set q := ∫ s, g s ∂still s
  set Y := ∑ i ∈ J', b i * (∫ s, g s ∂one' i - q)
  have apart : |h - q| ≤ C * e' + (∑ i ∈ J', b i) * (2 * C) := by
    have split : h - q = (h - (q + Y)) + Y := by ring
    rw [split]
    exact (abs_add_le _ _).trans (add_le_add one_second others)
  have swapped : |∑ i ∈ J, a i * (∫ t, ∫ s, g s ∂κ t ∂one i - h) -
      ∑ i ∈ J, a i * (∫ t, ∫ s, g s ∂still t ∂one i - q)| ≤
        (∑ i ∈ J, a i) * (C * δ + (C * e' + (∑ i ∈ J', b i) * (2 * C))) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i i_mem => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (a_nonneg i i_mem), sub_sub_sub_comm]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (after i i_mem) apart))
      (a_nonneg i i_mem)
  have one := abs_le.mp one_first
  have two := abs_le.mp one_second
  have three := abs_le.mp swapped
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end IsNearlyLaw

end MicroSimulator
