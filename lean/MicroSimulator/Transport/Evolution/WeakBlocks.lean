module

public import MicroSimulator.Foundations.Windows /- windowMean -/
public import MicroSimulator.Foundations.Integrates /- Integrates -/
public import Mathlib.MeasureTheory.Integral.Prod /- integrals in either order -/

/-!
# A weak law in blocks of time

A state that obeys a law in the sense of integrals has no rate of change at a time, so its equation
cannot be read at one. This module cuts the time into finitely many blocks and finds an equation in
each,

  `(v (k + 1) - v k) / (T / N) = R k`   against each test,

where `v k` is the mean of the state over a window at the beginning of block `k`, and `R k` is one
of what drives it, `exists_isCutInto`. Both are near the state and what drives it in the mean
square over the time, and near the state at each time in the part of it that is continuous. The
states `v k` are limits of convex combinations of those of the course, so they are allowed where
those are.

A theorem about steady states then applies to each block, and there are finitely many.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace MicroSimulator

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **A law in `N` blocks of time**: states `v` that are near the course `w`, and what drives them,
`R`, near what drives the course, `r`. The rate is that of the part `P` of the state, and the tests
are those of `V`. -/
structure IsCutInto (N : ℕ) (V : Submodule ℝ X) (P : X →L[ℝ] X) (K : Set X) (T : ℝ) (w r : ℝ → X)
    (κ : ℝ) (v R : ℕ → X) : Prop where
  /-- the states are allowed -/
  mem : ∀ k ≤ N, v k ∈ K
  /-- the law of each block -/
  law : ∀ k < N, ∀ φ ∈ V, ⟪R k - (N / T) • (P (v (k + 1)) - P (v k)), φ⟫ = 0
  /-- the state at the beginning of a block is near the course -/
  near : ∑ k ∈ Finset.range N, ∫ t in (T / N * k)..(T / N * (k + 1)), ‖v k - w t‖ ^ 2 ≤ κ
  /-- so is the one at its end -/
  near_next :
    ∑ k ∈ Finset.range N, ∫ t in (T / N * k)..(T / N * (k + 1)), ‖v (k + 1) - w t‖ ^ 2 ≤ κ
  /-- what drives them is near what drives the course -/
  near_drive : ∑ k ∈ Finset.range N, ∫ t in (T / N * k)..(T / N * (k + 1)), ‖R k - r t‖ ^ 2 ≤ κ
  /-- the part that has the rate is near at each time -/
  close : ∀ k < N, ∀ t ∈ Icc (T / N * k) (T / N * (k + 1)), ‖P (v k) - P (w t)‖ ≤ κ
  /-- at the end of a block too -/
  close_next : ∀ k < N, ∀ t ∈ Icc (T / N * k) (T / N * (k + 1)), ‖P (v (k + 1)) - P (w t)‖ ≤ κ

/-- **What a law makes of the change of a mean** from a block to the next. -/
private theorem inner_windowMean_sub [CompleteSpace X] {P : X →L[ℝ] X} {T : ℝ} (T_pos : 0 < T)
    {w r : ℝ → X} (w_square : MemLp w 2 (volume.restrict (Icc 0 T)))
    (r_square : MemLp r 2 (volume.restrict (Icc 0 T))) {φ : X}
    (law : Integrates T (fun t => ⟪P (w t), φ⟫) fun t => ⟪r t, φ⟫) {N k : ℕ} (k_lt : k < N) :
    ⟪P (windowMean firstWindow T N w (k + 1)) - P (windowMean firstWindow T N w k), φ⟫ =
      windowLength T N * ⟪windowMean bothWindows T N r k, φ⟫ := by
  set ω := windowLength T N
  have before := (memLp_window firstWindow_le T_pos w_square k_lt).integrable one_le_two
  have after := (memLp_window nextWindow_le T_pos w_square k_lt).integrable one_le_two
  have drive := (memLp_window bothWindows_le T_pos r_square k_lt).integrable one_le_two
  have after' : Integrable (fun s => w (ω * (k + (1 + s)))) firstWindow := by
    rw [nextWindow, (measurableEmbedding_addLeft (1 : ℝ)).integrable_map_iff] at after
    exact after
  have change' : Integrable (fun s => w (ω * (k + (1 + s))) - w (ω * (k + s))) firstWindow :=
    after'.sub before
  have drive' : Integrable (fun p : ℝ × ℝ => r (ω * (k + (p.1 + p.2))))
      (firstWindow.prod firstWindow) :=
    (integrable_map_measure drive.aestronglyMeasurable (by fun_prop)).mp drive
  have test (a : X) : ⟪a, φ⟫ = innerSL ℝ φ a := real_inner_comm _ _
  have next : windowMean firstWindow T N w (k + 1) = ∫ s, w (ω * (k + (1 + s))) ∂firstWindow := by
    simp only [windowMean, ω, Nat.cast_add, Nat.cast_one, add_assoc]
  have mean : windowMean bothWindows T N r k =
      ∫ p, r (ω * (k + (p.1 + p.2))) ∂firstWindow.prod firstWindow :=
    integral_map (by fun_prop) drive.aestronglyMeasurable
  rw [← map_sub, next, windowMean, ← integral_sub after' before, mean, test, test,
    ← P.integral_comp_comm change',
    ← (innerSL ℝ φ).integral_comp_comm (P.integrable_comp change'),
    ← (innerSL ℝ φ).integral_comp_comm drive',
    integral_prod _ ((innerSL ℝ φ).integrable_comp drive'), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s s_mem
  have low : ω * (k + s) ∈ Icc 0 T := window_mem T_pos k_lt ⟨s_mem.1, by linarith [s_mem.2]⟩
  have high : ω * (k + (1 + s)) ∈ Icc 0 T :=
    window_mem T_pos k_lt ⟨by linarith [s_mem.1], by linarith [s_mem.2]⟩
  have change := intervalIntegral.integral_interval_sub_left (law.integrable_of_mem high)
    (law.integrable_of_mem low)
  have scaled := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (fun t => ⟪r t, φ⟫) (windowLength_pos T_pos N).ne' (ω * (k + s))
  have ends : ω * 0 + ω * (k + s) = ω * (k + s) ∧ ω * 1 + ω * (k + s) = ω * (k + (1 + s)) :=
    ⟨by ring, by ring⟩
  rw [ends.1, ends.2, smul_eq_mul] at scaled
  have cancel : ω * ω⁻¹ = 1 := mul_inv_cancel₀ (windowLength_pos T_pos N).ne'
  have turned : ∫ t in (ω * (k + s))..(ω * (k + (1 + s))), ⟪r t, φ⟫ =
      ω * ∫ u in (0 : ℝ)..1, ⟪r (ω * u + ω * (k + s)), φ⟫ := by
    refine Eq.trans ?_ (congrArg (ω * ·) scaled).symm
    change _ = ω * (ω⁻¹ * _)
    rw [← mul_assoc, cancel, one_mul]
  rw [map_sub, map_sub, ← test, ← test, law.eq _ high, law.eq _ low, add_sub_add_left_eq_sub,
    change, turned, firstWindow, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [← test]
  congr 2 with u
  ring_nf

/-- **A law in the sense of integrals can be cut into blocks of time**, with states and what drives
them as near those of the course as desired. What is allowed is closed and convex, and what drives
the blocks lies wherever what drives the course does. -/
theorem exists_isCutInto [CompleteSpace X] {V : Submodule ℝ X} {P : X →L[ℝ] X} {K : Set X} {T κ : ℝ}
    {w r : ℝ → X} (T_pos : 0 < T) (w_square : MemLp w 2 (volume.restrict (Icc 0 T)))
    (r_square : MemLp r 2 (volume.restrict (Icc 0 T)))
    (continuous : ContinuousOn (fun t => P (w t)) (Icc 0 T))
    (law : ∀ φ ∈ V, Integrates T (fun t => ⟪P (w t), φ⟫) fun t => ⟪r t, φ⟫)
    (convex : Convex ℝ K) (closed : IsClosed K) (mem : ∀ᵐ t, t ∈ Icc 0 T → w t ∈ K)
    {D : Submodule ℝ X} (D_closed : IsClosed (D : Set X)) (r_mem : ∀ᵐ t, t ∈ Icc 0 T → r t ∈ D)
    (κ_pos : 0 < κ) : ∃ N ≥ 1, ∃ v R, IsCutInto N V P K T w r κ v R ∧ ∀ k < N, R k ∈ D := by
  obtain ⟨N₁, -, near⟩ := exists_windowMean_near firstWindow_le T_pos w_square κ_pos
  obtain ⟨N₂, -, near_next⟩ := exists_windowMean_near nextWindow_le T_pos w_square κ_pos
  obtain ⟨N₃, -, near_drive⟩ := exists_windowMean_near bothWindows_le T_pos r_square
    (show 0 < κ / 4 by positivity)
  obtain ⟨δ, δ_pos, steady⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous continuous) κ κ_pos
  obtain ⟨N₄, short⟩ := exists_nat_gt (2 * T / δ)
  set C := ∫ t in 0..T, ‖r t‖ ^ 2
  have C_nonneg : 0 ≤ C := intervalIntegral.integral_nonneg T_pos.le fun _ _ => sq_nonneg _
  obtain ⟨N₅, slow⟩ := exists_nat_gt (4 * C / κ)
  let N : ℕ := N₁ + N₂ + N₃ + N₄ + N₅ + 1
  have N_pos : 0 < N := by omega
  have N_pos' : (0 : ℝ) < N := by exact_mod_cast N_pos
  let v (k : ℕ) : X := windowMean firstWindow T N w k
  let R (k : ℕ) : X := ((N : ℝ) / T * windowLength T N) • windowMean bothWindows T N r k
  have square (k : ℕ) {k' : ℕ} (k'_lt : k' < N) {μ : Measure ℝ} [IsProbabilityMeasure μ]
      (light : μ ≤ volume.restrict (Icc 0 2)) (same : v k = windowMean μ T N w k') : v k ∈ K := by
    rw [same]
    exact convex.integral_mem closed (ae_window light T_pos mem k'_lt)
      ((memLp_window light T_pos w_square k'_lt).integrable one_le_two)
  have narrow : 2 * (T / N) < δ := by
    have : 2 * T / δ < N := short.trans_le (by exact_mod_cast (by omega : N₄ ≤ N))
    rw [div_lt_iff₀ δ_pos] at this
    rw [← mul_div_assoc, div_lt_iff₀ N_pos']
    linarith
  have close {μ : Measure ℝ} [IsProbabilityMeasure μ] (light : μ ≤ volume.restrict (Icc 0 2))
      {k : ℕ} (k_lt : k < N) {t : ℝ} (t_mem : t ∈ Icc (T / N * k) (T / N * (k + 1))) :
      ‖P (windowMean μ T N w k) - P (w t)‖ ≤ κ := by
    have part := (memLp_window light T_pos w_square k_lt).integrable one_le_two
    have constant : P (w t) = ∫ _, P (w t) ∂μ := by simp
    rw [windowMean, ← P.integral_comp_comm part, constant,
      ← integral_sub (P.integrable_comp part) (integrable_const _)]
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := κ)
      (f := fun r => P (w (windowLength T N * (k + r))) - P (w t)) ?_
    · simpa using this
    · filter_upwards [(Measure.absolutelyContinuous_of_le light).ae_le
        (ae_restrict_mem measurableSet_Icc)] with r r_mem
      rw [← dist_eq_norm]
      refine (steady _ (window_mem T_pos k_lt r_mem) _ (block_mem T_pos k_lt t_mem) ?_).le
      rw [Real.dist_eq]
      exact (abs_window_sub_le T_pos k_lt r_mem t_mem).trans_lt narrow
  refine ⟨N, N_pos, v, R, ⟨fun k k_le => ?_, fun k k_lt φ φ_mem => ?_, near N (by omega), ?_, ?_,
    fun k k_lt t t_mem => close firstWindow_le k_lt t_mem, fun k k_lt t t_mem => ?_⟩,
      fun k k_lt => D.smul_mem _ (D.convex.integral_mem D_closed
        (ae_window bothWindows_le T_pos r_mem k_lt)
          ((memLp_window bothWindows_le T_pos r_square k_lt).integrable one_le_two))⟩
  · rcases k_le.lt_or_eq with k_lt | rfl
    · exact square k k_lt firstWindow_le rfl
    · refine square N (k' := N - 1) (by omega) nextWindow_le ?_
      rw [windowMean_nextWindow, Nat.sub_add_cancel N_pos]
  · rw [inner_sub_left, inner_smul_left, inner_smul_left,
      inner_windowMean_sub T_pos w_square r_square (law φ φ_mem) k_lt]
    simp only [conj_trivial]
    ring
  · have := near_next N (by omega)
    simp only [windowMean_nextWindow] at this
    exact this
  · -- the windows are a little shorter than the blocks
    have share : (N : ℝ) / T * windowLength T N = 1 - 1 / (N + 1) := by
      unfold windowLength
      field_simp
      ring
    have small : 1 / ((N : ℝ) + 1) * C ≤ κ / 4 := by
      have : 4 * C / κ < N := slow.trans_le (by exact_mod_cast (by omega : N₅ ≤ N))
      rw [div_lt_iff₀ κ_pos] at this
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    have part_mem : 1 / ((N : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    have squares : IntegrableOn (fun t => ‖r t‖ ^ 2) (Icc 0 T) :=
      r_square.integrable_norm_pow two_ne_zero
    have apart (a : X) : IntegrableOn (fun t => ‖a - r t‖ ^ 2) (Icc 0 T) :=
      ((memLp_const a).sub r_square).integrable_norm_pow two_ne_zero
    have pointwise (k : ℕ) (t : ℝ) : ‖R k - r t‖ ^ 2 ≤
        2 * ‖windowMean bothWindows T N r k - r t‖ ^ 2 + 2 * (1 / (N + 1) * ‖r t‖ ^ 2) := by
      set a := windowMean bothWindows T N r k
      set θ : ℝ := 1 / (N + 1)
      have split : R k - r t = (1 - θ) • (a - r t) - θ • r t := by
        simp only [R, share]
        module
      have le : ‖R k - r t‖ ≤ ‖a - r t‖ + θ * ‖r t‖ := by
        rw [split]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg part_mem.1,
          Real.norm_of_nonneg (by linarith [part_mem.2])]
        have := mul_nonneg part_mem.1 (norm_nonneg (a - r t))
        linarith
      have less := mul_le_mul_of_nonneg_right part_mem.2
        (mul_nonneg part_mem.1 (sq_nonneg ‖r t‖))
      refine (pow_le_pow_left₀ (norm_nonneg _) le 2).trans ?_
      nlinarith [sq_nonneg (‖a - r t‖ - θ * ‖r t‖)]
    have each (k : ℕ) (k_mem : k ∈ Finset.range N) :
        ∫ t in (T / N * k)..(T / N * (k + 1)), ‖R k - r t‖ ^ 2 ≤
          2 * (∫ t in (T / N * k)..(T / N * (k + 1)),
            ‖windowMean bothWindows T N r k - r t‖ ^ 2) +
              2 * (1 / (N + 1) * ∫ t in (T / N * k)..(T / N * (k + 1)), ‖r t‖ ^ 2) := by
      have k_lt := Finset.mem_range.mp k_mem
      have first := (intervalIntegrable_block T_pos
        (apart (windowMean bothWindows T N r k)) k_lt).const_mul 2
      have second := ((intervalIntegrable_block T_pos squares k_lt).const_mul
        (1 / ((N : ℝ) + 1))).const_mul 2
      refine (intervalIntegral.integral_mono_on (block_ordered T_pos N k)
        (intervalIntegrable_block T_pos (apart (R k)) k_lt) (first.add second)
          fun t _ => pointwise k t).trans_eq ?_
      rw [intervalIntegral.integral_add first second]
      simp only [intervalIntegral.integral_const_mul]
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    rw [sum_blocks T_pos N_pos squares]
    linarith [near_drive N (by omega)]
  · have := close nextWindow_le k_lt t_mem
    rwa [windowMean_nextWindow] at this

end MicroSimulator
