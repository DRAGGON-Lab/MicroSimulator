module

public import MicroSimulator.Transport.Signals.Amounts /- AmountField -/

/-!
# Weights and uptake

A cell weighs the field around it by a bounded weight `w`, and `weigh` is that product `w c` for a
field `c` with a finite amount. For a field that is not negative, the amount of `w c` is what the
cell reads.

What a cell takes up at the rate `u` it takes from where the signal is, so it removes
`(u / ∫ w c) w c`. The quotient looks singular where the signal runs out. It is not, by two facts.
A cell takes up nothing where it reads nothing, so `u` is at most a multiple of `∫ w c`. And the
amount of `w c` is the divisor itself. So uptake is Lipschitz in the field and the rate together,
`norm_share_sub_le`, which says of any two vectors `x` and `y` what is needed of `w c`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- **Uptake is Lipschitz.** For two vectors and two rates, of which one is at most `L` times the
norm of its vector, the vectors scaled to the size of the rates differ by no more than the vectors
and rates do. -/
theorem norm_share_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E}
    {u v L : ℝ} (L_nonneg : 0 ≤ L) (u_nonneg : 0 ≤ u) (u_le : u ≤ L * ‖x‖) :
    ‖(u / ‖x‖) • x - (v / ‖y‖) • y‖ ≤ 2 * L * ‖x - y‖ + |u - v| := by
  have share_le : u / ‖x‖ ≤ L := div_le_of_le_mul₀ (norm_nonneg _) L_nonneg u_le
  have share_nonneg : 0 ≤ u / ‖x‖ := by positivity
  have split : (u / ‖x‖) • x - (v / ‖y‖) • y =
      (u / ‖x‖) • (x - y) + (u / ‖x‖ - v / ‖y‖) • y := by module
  have first : ‖(u / ‖x‖) • (x - y)‖ ≤ L * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg share_nonneg]
    exact mul_le_mul_of_nonneg_right share_le (norm_nonneg _)
  have second : ‖(u / ‖x‖ - v / ‖y‖) • y‖ ≤ L * ‖x - y‖ + |u - v| := by
    rcases eq_or_ne y 0 with rfl | y_ne
    · rw [smul_zero, norm_zero]
      positivity
    have y_pos := norm_pos_iff.mpr y_ne
    have whole : u / ‖x‖ * ‖x‖ = u := by
      rcases eq_or_ne x 0 with rfl | x_ne
      · rw [norm_zero, mul_zero] at u_le ⊢
        exact le_antisymm u_nonneg u_le
      · exact div_mul_cancel₀ _ (norm_pos_iff.mpr x_ne).ne'
    have same : (u / ‖x‖ - v / ‖y‖) * ‖y‖ = u / ‖x‖ * (‖y‖ - ‖x‖) + (u - v) := by
      rw [sub_mul, div_mul_cancel₀ _ y_pos.ne', mul_sub, whole]
      ring
    rw [norm_smul, Real.norm_eq_abs, ← abs_of_pos y_pos, ← abs_mul, abs_of_pos y_pos, same]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul, abs_of_nonneg share_nonneg, abs_sub_comm]
    exact mul_le_mul share_le (abs_norm_sub_norm_le _ _) (abs_nonneg _) L_nonneg
  rw [split]
  linarith [norm_add_le ((u / ‖x‖) • (x - y)) ((u / ‖x‖ - v / ‖y‖) • y)]

variable {μ : Measure ℝ³}

/-- **Weights** in a device of the volume `μ`: bounded, and not negative. -/
structure Weight (μ : Measure ℝ³) where
  /-- the weight at a point -/
  w : ℝ³ → ℝ
  /-- a number above all weights -/
  most : ℝ
  /-- the weights can be integrated -/
  measurable : AEStronglyMeasurable w μ
  /-- no weight is negative -/
  nonneg : ∀ x, 0 ≤ w x
  /-- none is above the number -/
  le_most : ∀ x, w x ≤ most

namespace Weight

variable (weight : Weight μ)

/-- The number above all weights is not negative. -/
theorem most_nonneg : 0 ≤ weight.most :=
  (weight.nonneg 0).trans (weight.le_most 0)

variable (p : ENNReal) [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- A field times a weight is as integrable as the field. -/
theorem memLp_mul (f : Lp ℝ p μ) :
    MemLp (fun x => weight.w x * f x) p μ := by
  refine (Lp.memLp f).of_le_mul (c := weight.most)
    (weight.measurable.mul (Lp.aestronglyMeasurable f)) (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (weight.nonneg x)]
  exact mul_le_mul_of_nonneg_right (weight.le_most x) (norm_nonneg _)

/-- **A field times a weight.** -/
noncomputable def weigh : Lp ℝ p μ →L[ℝ]
    Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (weight.memLp_mul p f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x same
        simp only [same, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x same
        simp only [same, Pi.smul_apply, smul_eq_mul, mul_left_comm] } weight.most fun f => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(weight.memLp_mul p f).coeFn_toLp] with x same
    change ‖(weight.memLp_mul p f).toLp _ x‖ ≤ _
    rw [same, norm_mul, Real.norm_of_nonneg (weight.nonneg x)]
    exact mul_le_mul_of_nonneg_right (weight.le_most x) (norm_nonneg _)

/-- What it is at a point. -/
theorem coeFn_weigh (f : Lp ℝ p μ) :
    weight.weigh p f =ᵐ[μ]
      fun x => weight.w x * f x :=
  (weight.memLp_mul p f).coeFn_toLp

/-- It is at most the greatest weight times as large. -/
theorem norm_weigh_le (f : Lp ℝ p μ) :
    ‖weight.weigh p f‖ ≤ weight.most * ‖f‖ :=
  (weight.weigh p).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ weight.most_nonneg _) f

/-- Weighing keeps a field that is not negative so. -/
theorem weigh_nonneg {f : Lp ℝ p μ}
    (f_nonneg : 0 ≤ f) : 0 ≤ weight.weigh p f := by
  refine (Lp.coeFn_nonneg _).mp ?_
  filter_upwards [weight.coeFn_weigh p f, (Lp.coeFn_nonneg f).mpr f_nonneg] with x same x_nonneg
  rw [same]
  exact mul_nonneg (weight.nonneg x) x_nonneg

/-- Weighing is the same for a field measured by its amount. -/
theorem weigh_toAmount [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    weight.weigh 1 (toAmount μ f) = toAmount μ (weight.weigh 2 f) := by
  refine Lp.ext ?_
  filter_upwards [weight.coeFn_weigh 1 (toAmount μ f), weight.coeFn_weigh 2 f,
    coeFn_toAmount f, coeFn_toAmount (weight.weigh 2 f)] with x first second third fourth
  rw [first, fourth, second, third]

/-- **What a cell reads** of a field that is not negative is the amount of the weighed field. -/
theorem norm_weigh {f : AmountField μ} (f_nonneg : 0 ≤ f) :
    ‖weight.weigh 1 f‖ = ∫ x, weight.w x * f x ∂μ := by
  rw [norm_amountField]
  refine integral_congr_ae ?_
  filter_upwards [weight.coeFn_weigh 1 f, (Lp.coeFn_nonneg f).mpr f_nonneg] with x same x_nonneg
  rw [same, abs_of_nonneg (mul_nonneg (weight.nonneg x) x_nonneg)]

end Weight

end MicroSimulator
