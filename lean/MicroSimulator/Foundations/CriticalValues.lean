module

public import Mathlib.Analysis.Calculus.Deriv.Slope /- the slopes of a course -/
public import Mathlib.MeasureTheory.Function.Jacobian /- the image where the derivative vanishes -/

/-!
# Levels that a course passes

A course `f` that starts below a level reaches it for the first time at some `t`. Its derivative
there cannot be negative. If it is positive, `f` is above the level right after. So `f` can only
fail to pass the level if its derivative is zero where it first comes to it, and the level is then a
*critical value* of `f`. The critical values of a differentiable function have measure zero, by the
theorem of Sard. A level that is drawn from a distribution with a density is therefore passed almost
surely, `volume_critical_eq_zero`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator

/-- **The critical values of a course**: its values where its derivative is zero, after the time
zero. -/
def criticalValues (f : ℝ → ℝ) : Set ℝ := f '' {t | 0 < t ∧ HasDerivAt f 0 t}

/-- **They have measure zero.** -/
theorem volume_critical_eq_zero (f : ℝ → ℝ) : volume (criticalValues f) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
    (fun t t_mem => ?_) fun t _ => ?_
  · have := t_mem.2.hasFDerivAt.hasFDerivWithinAt (s := {t | 0 < t ∧ HasDerivAt f 0 t})
    convert this using 1
    ext
    simp
  · rw [ContinuousLinearMap.det]
    simp

/-- **A course passes a level steeply** at zero if it is above it by more than some share of the
time that has gone by, for a while. The share and the while are given by one number, so that
countably many statements make up this one. -/
def PassesSteeply (f : ℝ → ℝ) : Prop :=
  ∃ m : ℕ, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 / (m + 1) → (q : ℝ) / (m + 1) ≤ f q

/-- **Then it is above it at once**, if it is continuous. -/
theorem PassesSteeply.exists_pos {f : ℝ → ℝ} (steep : PassesSteeply f)
    (continuous : ContinuousOn f (Ioi 0)) : ∃ δ > 0, ∀ t ∈ Ioc 0 δ, 0 < f t := by
  obtain ⟨m, above⟩ := steep
  have m_pos : (0 : ℝ) < 1 / (m + 1) := by positivity
  refine ⟨1 / (m + 1) / 2, by positivity, fun t t_mem => ?_⟩
  have t_lt : t < 1 / (m + 1) := t_mem.2.trans_lt (half_lt_self m_pos)
  by_contra! low
  have less : f t < t / 2 / (m + 1) := low.trans_lt (by have := t_mem.1; positivity)
  have near : ∀ᶠ s in 𝓝 t, f s < t / 2 / (m + 1) :=
    (continuous.continuousAt (Ioi_mem_nhds t_mem.1)).eventually_lt_const less
  have here : ∀ᶠ s in 𝓝 t, t / 2 < s ∧ s < 1 / (m + 1) :=
    (lt_mem_nhds (half_lt_self t_mem.1)).and (gt_mem_nhds t_lt)
  obtain ⟨ε, ε_pos, all⟩ := Metric.eventually_nhds_iff.mp (near.and here)
  obtain ⟨q, q_gt, q_lt⟩ := exists_rat_btwn (show t < t + ε by linarith)
  obtain ⟨below, more, short⟩ := all (y := q) (by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith)
  have := above q (by linarith [t_mem.1]) short
  have : t / 2 / (m + 1) ≤ q / (m + 1) := by gcongr
  linarith

/-- **A course that first comes to a level passes it steeply or the level is critical.** -/
theorem passesSteeply_or_mem {f : ℝ → ℝ} {t v : ℝ} (t_pos : 0 < t)
    (differentiable : ∃ slope, HasDerivAt f slope t) (reaches : f t = v)
    (before : ∀ s ∈ Ico 0 t, f s ≤ v) :
    PassesSteeply (fun s => f (t + s) - v) ∨ v ∈ criticalValues f := by
  obtain ⟨slope, derivative⟩ := differentiable
  have right := derivative.hasDerivWithinAt (s := Ioi t)
  have left := derivative.hasDerivWithinAt (s := Iio t)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at right left
  have slope_nonneg : 0 ≤ slope := by
    refine ge_of_tendsto left ?_
    filter_upwards [Ioo_mem_nhdsLT t_pos] with s s_mem
    rw [slope_def_field, reaches]
    exact div_nonneg_of_nonpos (by linarith [before s ⟨s_mem.1.le, s_mem.2⟩])
      (by linarith [s_mem.2])
  rcases slope_nonneg.eq_or_lt with zero | positive
  · exact .inr ⟨t, ⟨t_pos, zero ▸ derivative⟩, reaches⟩
  refine .inl ?_
  obtain ⟨far, far_gt, above⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset).mp (right.eventually_const_lt (half_lt_self positive))
  obtain ⟨m, small⟩ := exists_nat_one_div_lt
    (lt_min (half_pos positive) (sub_pos.mpr (mem_Ioi.mp far_gt)))
  refine ⟨m, fun q q_pos q_lt => ?_⟩
  have within : t + q ∈ Ioo t far :=
    ⟨by linarith, by linarith [small.trans_le (min_le_right _ _)]⟩
  have steep : slope / 2 < _root_.slope f t (t + q) := above within
  rw [slope_def_field, reaches, add_sub_cancel_left, lt_div_iff₀ q_pos] at steep
  have : (q : ℝ) / (m + 1) = 1 / (m + 1) * q := by ring
  rw [this]
  exact (mul_le_mul_of_nonneg_right (small.trans_le (min_le_left _ _)).le q_pos.le).trans steep.le

end MicroSimulator
