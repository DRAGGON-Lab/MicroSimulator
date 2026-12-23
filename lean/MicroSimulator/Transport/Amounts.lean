module

public import MicroSimulator.Transport.Signal /- diffuseLosing -/
public import Mathlib.Analysis.Normed.Operator.Extend /- extendOfNorm -/

/-!
# Signals by their amount

What a cell reads of a signal is a weighted amount of it, `∫ w c`, and what it takes up is a rate
times `w c / ∫ w c`. Where the signal is all but gone, both parts of that fraction are small, and
the size in which it stays under control is the amount `∫ |c|`, not the root of `∫ c²`.
`AmountField` is the space of fields with a finite amount. The square-integrable fields are among
them, by `toAmount`, and come near all of them.

Diffusion increases no amount, so what it makes of a square-integrable field says what it makes of
any field with a finite amount: `diffuseAmount`. It is a way of spreading, and keeps a field that is
not negative so.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace MicroSimulator

variable {a b : Fin 3 → ℝ}

/-- **The fields with a finite amount** in a box. -/
noncomputable abbrev AmountField (a b : Fin 3 → ℝ) :=
  Lp ℝ 1 ((volume : Measure ℝ³).restrict (boxRegion a b))

/-- The amount of a field. -/
theorem norm_amountField (f : AmountField a b) : ‖f‖ = ∫ x in boxRegion a b, |f x| :=
  L1.norm_eq_integral_norm f

/-- A square-integrable field has a finite amount. -/
theorem memLp_one (f : BoxField a b) :
    MemLp f 1 ((volume : Measure ℝ³).restrict (boxRegion a b)) :=
  (Lp.memLp f).mono_exponent one_le_two

/-- The amount of a square-integrable field. -/
theorem norm_toLp_one (f : BoxField a b) :
    ‖(memLp_one f).toLp f‖ = ∫ x in boxRegion a b, |f x| := by
  rw [norm_amountField]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_one f).coeFn_toLp] with x same
  rw [same]

/-- **A square-integrable field as one with a finite amount.** -/
noncomputable def toAmount (a b : Fin 3 → ℝ) : BoxField a b →L[ℝ] AmountField a b :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_one f).toLp f
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_add f g)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f) }
    ‖(memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ)) (p := 2)
      (μ := (volume : Measure ℝ³).restrict (boxRegion a b))‖ fun f => by
    change ‖(memLp_one f).toLp f‖ ≤ _
    rw [norm_toLp_one]
    have pair : ∫ x in boxRegion a b, |f x| =
        ⟪(memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ)) (p := 2)
          (μ := (volume : Measure ℝ³).restrict (boxRegion a b)), |f|⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp (p := 2)
        (μ := (volume : Measure ℝ³).restrict (boxRegion a b)), Lp.coeFn_abs f] with x one same
      rw [one, same]
      simp
    rw [pair]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [norm_abs_eq_norm]

/-- The same field, point by point. -/
theorem coeFn_toAmount (f : BoxField a b) :
    toAmount a b f =ᵐ[(volume : Measure ℝ³).restrict (boxRegion a b)] f :=
  (memLp_one f).coeFn_toLp

/-- The amount of a square-integrable field. -/
theorem norm_toAmount (f : BoxField a b) : ‖toAmount a b f‖ = ∫ x in boxRegion a b, |f x| :=
  norm_toLp_one f

/-- Different fields stay different. -/
theorem toAmount_injective : Function.Injective (toAmount a b) := fun f g same =>
  Lp.ext ((coeFn_toAmount f).symm.trans (same ▸ coeFn_toAmount g))

/-- **Square-integrable fields come near every field with a finite amount.** -/
theorem denseRange_toAmount : DenseRange (toAmount a b) := by
  refine (Lp.simpleFunc.denseRange (E := ℝ)
    (μ := (volume : Measure ℝ³).restrict (boxRegion a b)) ENNReal.one_ne_top).mono ?_
  rintro _ ⟨f, rfl⟩
  have square : MemLp (Lp.simpleFunc.toSimpleFunc f) 2
      ((volume : Measure ℝ³).restrict (boxRegion a b)) := SimpleFunc.memLp_of_isFiniteMeasure _ _ _
  refine ⟨square.toLp _, Lp.ext ?_⟩
  exact (coeFn_toAmount _).trans (square.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun f))

/-- A field that is not negative is so in either space. -/
theorem toAmount_nonneg {f : BoxField a b} : 0 ≤ toAmount a b f ↔ 0 ≤ f := by
  rw [← Lp.coeFn_nonneg, ← Lp.coeFn_nonneg]
  constructor <;> intro nonneg
  · filter_upwards [nonneg, coeFn_toAmount f] with x x_nonneg same
    rwa [same] at x_nonneg
  · filter_upwards [nonneg, coeFn_toAmount f] with x x_nonneg same
    rwa [same]

/-! ### Diffusion of amounts -/

variable (ordered : ∀ i, a i < b i) {D v : ℝ}

/-- Diffusion with a loss increases no amount. -/
theorem norm_toAmount_diffuseLosing_le (D_nonneg : 0 ≤ D) (v_nonneg : 0 ≤ v) (t : ℝ)
    (f : BoxField a b) : ‖toAmount a b (diffuseLosing ordered D v t f)‖ ≤ ‖toAmount a b f‖ := by
  have less : ‖toAmount a b (diffuse ordered (D * t) f)‖ ≤ ‖toAmount a b f‖ := by
    rcases le_total 0 t with after | before
    · rw [norm_toAmount, norm_toAmount]
      exact amount_diffuse_le ordered (mul_nonneg D_nonneg after) f
    · rw [diffuse_of_nonpos ordered (mul_nonpos_of_nonneg_of_nonpos D_nonneg before)]
  have small : Real.exp (-(v * max t 0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg v_nonneg (le_max_right _ _)))
  unfold diffuseLosing
  rw [_root_.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, Real.abs_exp]
  exact (mul_le_of_le_one_left (norm_nonneg _) small).trans less

/-- **What diffusion and a loss make of a field with a finite amount.** -/
noncomputable def diffuseAmount (D v t : ℝ) : AmountField a b →L[ℝ] AmountField a b :=
  ((toAmount a b).comp (diffuseLosing ordered D v t)).toLinearMap.extendOfNorm
    (toAmount a b).toLinearMap

section Laws

variable (D_nonneg : 0 ≤ D) (v_nonneg : 0 ≤ v)

include D_nonneg v_nonneg

/-- On square-integrable fields it is the same. -/
theorem diffuseAmount_toAmount (t : ℝ) (f : BoxField a b) :
    diffuseAmount ordered D v t (toAmount a b f) = toAmount a b (diffuseLosing ordered D v t f) :=
  LinearMap.extendOfNorm_eq denseRange_toAmount ⟨1, fun g => by
    rw [one_mul]
    exact norm_toAmount_diffuseLosing_le ordered D_nonneg v_nonneg t g⟩ f

/-- It increases no amount. -/
theorem norm_diffuseAmount_le (t : ℝ) (f : AmountField a b) :
    ‖diffuseAmount ordered D v t f‖ ≤ ‖f‖ := by
  refine (LinearMap.norm_extendOfNorm_apply_le denseRange_toAmount 1 (fun g => ?_) f).trans_eq
    (one_mul _)
  rw [one_mul]
  exact norm_toAmount_diffuseLosing_le ordered D_nonneg v_nonneg t g

/-- **It is a way of spreading.** -/
theorem isSpreading_diffuseAmount : IsSpreading (diffuseAmount (a := a) (b := b) ordered D v) where
  norm_le := norm_diffuseAmount_le ordered D_nonneg v_nonneg
  continuous f := by
    refine continuous_iff_continuousAt.mpr fun t => Metric.continuousAt_iff'.mpr fun ε ε_pos => ?_
    obtain ⟨g, near⟩ := denseRange_toAmount.exists_dist_lt f (show 0 < ε / 3 by positivity)
    have moving : Continuous fun t => diffuseAmount ordered D v t (toAmount a b g) := by
      simp only [diffuseAmount_toAmount ordered D_nonneg v_nonneg]
      exact (toAmount a b).continuous.comp
        ((isSpreading_diffuseLosing ordered v_nonneg).continuous g)
    filter_upwards [Metric.continuousAt_iff'.mp moving.continuousAt (ε / 3) (by positivity)]
      with s s_near
    have shift (r : ℝ) : dist (diffuseAmount ordered D v r f)
        (diffuseAmount ordered D v r (toAmount a b g)) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub]
      exact (norm_diffuseAmount_le ordered D_nonneg v_nonneg r _).trans_lt
        (by rwa [← dist_eq_norm])
    have first := shift s
    have last := shift t
    rw [dist_comm] at last
    linarith [dist_triangle4 (diffuseAmount ordered D v s f)
      (diffuseAmount ordered D v s (toAmount a b g))
      (diffuseAmount ordered D v t (toAmount a b g)) (diffuseAmount ordered D v t f)]

/-- **A field that is not negative stays so.** -/
theorem diffuseAmount_nonneg (t : ℝ) {f : AmountField a b} (f_nonneg : 0 ≤ f) :
    0 ≤ diffuseAmount ordered D v t f := by
  have closed : IsClosed {g : AmountField a b | 0 ≤ diffuseAmount ordered D v t g⁺} :=
    isClosed_le continuous_const
      ((diffuseAmount ordered D v t).continuous.comp continuous_posPart)
  have all : ∀ g : AmountField a b, 0 ≤ diffuseAmount ordered D v t g⁺ := by
    intro g
    refine closed.closure_subset_iff.mpr ?_ (denseRange_toAmount g)
    rintro _ ⟨h, rfl⟩
    have same : (toAmount a b h)⁺ = toAmount a b h⁺ := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sup (toAmount a b h) 0, Lp.coeFn_sup h 0, coeFn_toAmount h,
        coeFn_toAmount h⁺, Lp.coeFn_zero ℝ 1 ((volume : Measure ℝ³).restrict (boxRegion a b)),
        Lp.coeFn_zero ℝ 2 ((volume : Measure ℝ³).restrict (boxRegion a b))]
        with x first second third fourth none none'
      rw [posPart_def, first, fourth, posPart_def, second, Pi.sup_apply, Pi.sup_apply, third, none,
        none']
    rw [mem_ofPred_eq, same, diffuseAmount_toAmount ordered D_nonneg v_nonneg, toAmount_nonneg]
    exact diffuseLosing_nonneg ordered t (posPart_nonneg h)
  have := all f
  rwa [posPart_of_nonneg f_nonneg] at this

end Laws

end MicroSimulator
