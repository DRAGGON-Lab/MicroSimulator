module

public import MicroSimulator.Transport.Uptake /- Weight -/
public import Mathlib.Analysis.Convex.Integral /- Convex.integral_mem -/

/-!
# Fields that are not negative

Concentrations are not negative, and this file collects what follows for sums, multiples, and
integrals over time of such fields. An order of fields holds at almost every place, so each fact is
one about numbers.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

variable {μ : Measure ℝ³} {p : ENNReal}

/-- A multiple of a field that is not negative is not negative. -/
theorem smul_field_nonneg {a : ℝ} {f : Lp ℝ p μ} (a_nonneg : 0 ≤ a) (f_nonneg : 0 ≤ f) :
    0 ≤ a • f := by
  refine (Lp.coeFn_nonneg _).mp ?_
  filter_upwards [Lp.coeFn_smul a f, (Lp.coeFn_nonneg f).mpr f_nonneg] with x same x_nonneg
  rw [same]
  exact mul_nonneg a_nonneg x_nonneg

variable [Fact (1 ≤ p)]

/-- **What is made at a rate that is not negative** is not negative. -/
theorem integral_field_nonneg {g : ℝ → Lp ℝ p μ} {t : ℝ} (t_nonneg : 0 ≤ t)
    (integrable : IntervalIntegrable g volume 0 t) (g_nonneg : ∀ s ∈ Ioc 0 t, 0 ≤ g s) :
    0 ≤ ∫ s in 0..t, g s := by
  rcases t_nonneg.eq_or_lt with rfl | t_pos
  · simp
  have convex : Convex ℝ {f : Lp ℝ p μ | 0 ≤ f} := fun f f_mem h h_mem a b a_nonneg b_nonneg _ =>
    add_nonneg (smul_field_nonneg a_nonneg f_mem) (smul_field_nonneg b_nonneg h_mem)
  have mean : ⨍ s in Ioc 0 t, g s ∈ {f : Lp ℝ p μ | 0 ≤ f} :=
    convex.set_average_mem isClosed_Ici (by simpa using t_pos) (by simp)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall g_nonneg))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le t_nonneg).mp integrable)
  rw [setAverage_eq] at mean
  have scaled := smul_field_nonneg t_nonneg mean
  rwa [smul_smul, Real.volume_real_Ioc_of_le t_nonneg, sub_zero, mul_inv_cancel₀ t_pos.ne',
    one_smul, ← intervalIntegral.integral_of_le t_nonneg] at scaled

namespace Weight

variable (weight : Weight μ)

/-- **The weights as a field.** -/
noncomputable def field (p : ENNReal) [IsFiniteMeasure μ] : Lp ℝ p μ :=
  (MemLp.of_bound weight.measurable weight.most (.of_forall fun x => by
    rw [Real.norm_of_nonneg (weight.nonneg x)]
    exact weight.le_most x)).toLp weight.w

omit [Fact (1 ≤ p)] in
/-- What it is at a point. -/
theorem coeFn_field [IsFiniteMeasure μ] : weight.field p =ᵐ[μ] weight.w :=
  MemLp.coeFn_toLp _

omit [Fact (1 ≤ p)] in
/-- It is not negative. -/
theorem field_nonneg [IsFiniteMeasure μ] : 0 ≤ weight.field p := by
  refine (Lp.coeFn_nonneg _).mp ?_
  filter_upwards [weight.coeFn_field (p := p)] with x same
  rw [same]
  exact weight.nonneg x

/-- It is the same measured by its amount. -/
theorem toAmount_field [IsFiniteMeasure μ] : toAmount μ (weight.field 2) = weight.field 1 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toAmount (weight.field 2), weight.coeFn_field (p := 2),
    weight.coeFn_field (p := 1)] with x first second third
  rw [first, second, third]

/-- **A loss is at most a multiple of what is there.** -/
theorem smul_weigh_le {a A : ℝ} {f : Lp ℝ p μ} (a_nonneg : 0 ≤ a) (a_le : a ≤ A)
    (f_nonneg : 0 ≤ f) : a • weight.weigh p f ≤ (A * weight.most) • f := by
  refine (Lp.coeFn_le _ _).mp ?_
  filter_upwards [Lp.coeFn_smul a (weight.weigh p f), Lp.coeFn_smul (A * weight.most) f,
    weight.coeFn_weigh p f, (Lp.coeFn_nonneg f).mpr f_nonneg] with x first second third x_nonneg
  rw [first, second, Pi.smul_apply, Pi.smul_apply, third, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul a_le (weight.le_most x) (weight.nonneg x)
    (a_nonneg.trans a_le)) x_nonneg

end Weight

end MicroSimulator
