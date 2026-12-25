module

public import MicroSimulator.Foundations.Calculus /- ℝ³ -/
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace /- volumes in space -/
public import Mathlib.MeasureTheory.Function.L2Space /- the inner product of L² -/
public import Mathlib.MeasureTheory.Function.LpOrder /- the order of the fields -/

/-!
# Signals by their amount

What a cell reads of a signal is a weighted amount of it, `∫ w c`, and what it takes up is a rate
times `w c / ∫ w c`. Where the signal is all but gone, both parts of that fraction are small, and
the size in which it stays under control is the amount `∫ |c|`, not the root of `∫ c²`.
`AmountField` is the space of fields with a finite amount. The square-integrable fields are among
them, by `toAmount`, and come near all of them.

A concentration is bounded as well, and `boundedFields` is the space of the fields that are. They
too come near all.

Each point of the device counts alike in both, so a field that is not negative is so in either
space.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace MicroSimulator

variable {μ : Measure ℝ³}

/-- **The fields with a finite amount**, by the volume `μ` of a device. -/
noncomputable abbrev AmountField (μ : Measure ℝ³) :=
  Lp ℝ 1 μ

/-- The amount of a field. -/
theorem norm_amountField (f : AmountField μ) : ‖f‖ = ∫ x, |f x| ∂μ :=
  L1.norm_eq_integral_norm f

/-- **The bounded fields.** -/
noncomputable def boundedFields (μ : Measure ℝ³) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {f | ∃ M, ∀ᵐ x ∂μ, |f x| ≤ M}
  zero_mem' := ⟨0, by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x zero
    rw [zero, Pi.zero_apply, abs_zero]⟩
  add_mem' := by
    rintro f f' ⟨M, le⟩ ⟨M', le'⟩
    refine ⟨M + M', ?_⟩
    filter_upwards [le, le', Lp.coeFn_add f f'] with x first second sum
    rw [sum]
    exact (abs_add_le _ _).trans (add_le_add first second)
  smul_mem' := by
    rintro a f ⟨M, le⟩
    refine ⟨|a| * M, ?_⟩
    filter_upwards [le, Lp.coeFn_smul a f] with x first scaled
    rw [scaled, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left first (abs_nonneg a)

/-- **They come near all fields.** -/
theorem denseRange_boundedFields (μ : Measure ℝ³) : DenseRange (boundedFields μ).subtypeL := by
  refine (Lp.simpleFunc.denseRange (E := ℝ) (p := 2) (μ := μ) ENNReal.ofNat_ne_top).mono ?_
  rintro _ ⟨f, rfl⟩
  obtain ⟨M, le⟩ := (Lp.simpleFunc.toSimpleFunc f).exists_forall_norm_le
  refine ⟨⟨f, M, ?_⟩, rfl⟩
  filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun f] with x same
  rw [← same]
  exact le x

variable [IsFiniteMeasure μ]

/-- A square-integrable field has a finite amount. -/
theorem memLp_one (f : Lp ℝ 2 μ) :
    MemLp f 1 μ :=
  (Lp.memLp f).mono_exponent one_le_two

/-- The amount of a square-integrable field. -/
theorem norm_toLp_one (f : Lp ℝ 2 μ) :
    ‖(memLp_one f).toLp f‖ = ∫ x, |f x| ∂μ := by
  rw [norm_amountField]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_one f).coeFn_toLp] with x same
  rw [same]

/-- **A square-integrable field as one with a finite amount.** -/
noncomputable def toAmount (μ : Measure ℝ³) [IsFiniteMeasure μ] : Lp ℝ 2 μ →L[ℝ] AmountField μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_one f).toLp f
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_add f g)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f) }
    ‖(memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ)) (p := 2)
      (μ := μ)‖ fun f => by
    change ‖(memLp_one f).toLp f‖ ≤ _
    rw [norm_toLp_one]
    have pair : ∫ x, |f x| ∂μ =
        ⟪(memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ)) (p := 2)
          (μ := μ), |f|⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp (p := 2)
        (μ := μ), Lp.coeFn_abs f] with x one same
      rw [one, same]
      simp
    rw [pair]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [norm_abs_eq_norm]

/-- The same field, point by point. -/
theorem coeFn_toAmount (f : Lp ℝ 2 μ) :
    toAmount μ f =ᵐ[μ] f :=
  (memLp_one f).coeFn_toLp

/-- The amount of a square-integrable field. -/
theorem norm_toAmount (f : Lp ℝ 2 μ) : ‖toAmount μ f‖ = ∫ x, |f x| ∂μ :=
  norm_toLp_one f

/-- Different fields stay different. -/
theorem toAmount_injective : Function.Injective (toAmount μ) := fun f g same =>
  Lp.ext ((coeFn_toAmount f).symm.trans (same ▸ coeFn_toAmount g))

/-- **Square-integrable fields come near every field with a finite amount.** -/
theorem denseRange_toAmount : DenseRange (toAmount μ) := by
  refine (Lp.simpleFunc.denseRange (E := ℝ)
    (μ := μ) ENNReal.one_ne_top).mono ?_
  rintro _ ⟨f, rfl⟩
  have square : MemLp (Lp.simpleFunc.toSimpleFunc f) 2
      μ := SimpleFunc.memLp_of_isFiniteMeasure _ _ _
  refine ⟨square.toLp _, Lp.ext ?_⟩
  exact (coeFn_toAmount _).trans (square.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun f))

/-- A field that is not negative is so in either space. -/
theorem toAmount_nonneg {f : Lp ℝ 2 μ} : 0 ≤ toAmount μ f ↔ 0 ≤ f := by
  rw [← Lp.coeFn_nonneg, ← Lp.coeFn_nonneg]
  constructor <;> intro nonneg
  · filter_upwards [nonneg, coeFn_toAmount f] with x x_nonneg same
    rwa [same] at x_nonneg
  · filter_upwards [nonneg, coeFn_toAmount f] with x x_nonneg same
    rwa [same]

end MicroSimulator
