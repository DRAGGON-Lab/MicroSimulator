module

public import Mathlib.Analysis.Convex.Integral /- the square of a mean -/
public import Mathlib.Analysis.Convex.Mul /- squares are convex -/
public import Mathlib.MeasureTheory.Function.ContinuousMapDense /- continuous functions are dense -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic /- sums of integrals -/
public import Mathlib.Topology.UniformSpace.HeineCantor /- uniform continuity -/

/-!
# Means over windows of time

A quantity that is only square-integrable in time has no value at a time, but it has means. Cut the
time `T` into `N` equal blocks, and take the mean of the quantity over a window that is about as
long as a block and begins near it. The windows have the length `T / (N + 1)`, so that one that
begins at the end of the last block still ends by the time `T`.

This module proves that the means, each taken for the whole of its block, come near the quantity in
the mean square as the blocks become shorter, `exists_windowMean_near`. The mean may be weighted
in any way that is nowhere greater than one over the length of a window, by a measure `μ` on the
interval from zero to two, in units of the window. The proof compares the quantity with one that is
continuous in time, which is near its means because they are taken close by, and what is left
over has means that are no larger than it is.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E]

/-- **The length of a window**, where the time `T` is cut into `N` blocks. -/
noncomputable def windowLength (T : ℝ) (N : ℕ) : ℝ := T / (N + 1)

/-- The weight of a window that begins with the block. -/
noncomputable def firstWindow : Measure ℝ := volume.restrict (Icc 0 1)

/-- The weight of the window after it. -/
noncomputable def nextWindow : Measure ℝ := firstWindow.map (1 + ·)

/-- The weight of all the windows that begin during the first. -/
noncomputable def bothWindows : Measure ℝ :=
  (firstWindow.prod firstWindow).map fun p => p.1 + p.2

/-- **The mean over the window of block `k`**, weighted by `μ`. -/
noncomputable def windowMean [NormedSpace ℝ E] (μ : Measure ℝ) (T : ℝ) (N : ℕ)
    (f : ℝ → E) (k : ℕ) : E :=
  ∫ r, f (windowLength T N * (k + r)) ∂μ

variable {μ : Measure ℝ} {T : ℝ} {N : ℕ} {f : ℝ → E}

instance : IsProbabilityMeasure firstWindow := ⟨by simp [firstWindow]⟩

instance : IsProbabilityMeasure nextWindow :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

instance : IsProbabilityMeasure bothWindows :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- The first window is nowhere weighted more than time is. -/
theorem firstWindow_le : firstWindow ≤ volume.restrict (Icc 0 2) :=
  Measure.restrict_mono (Icc_subset_Icc le_rfl one_le_two) le_rfl

/-- Moved by a part of itself, the first window is still among the two. -/
private theorem firstWindow_preimage_le {s : ℝ} (s_mem : s ∈ Icc (0 : ℝ) 1) {B : Set ℝ}
    (measurable : MeasurableSet B) :
    firstWindow ((s + ·) ⁻¹' B) ≤ volume.restrict (Icc 0 2) B := by
  rw [firstWindow, Measure.restrict_apply (measurable_const_add s measurable),
    Measure.restrict_apply measurable,
    ← (measurePreserving_add_left volume s).measure_preimage
      (measurable.inter measurableSet_Icc).nullMeasurableSet]
  refine measure_mono fun r ⟨r_B, r_mem⟩ => ⟨r_B, ?_, ?_⟩ <;>
    linarith [s_mem.1, s_mem.2, r_mem.1, r_mem.2]

/-- Nor is the next. -/
theorem nextWindow_le : nextWindow ≤ volume.restrict (Icc 0 2) :=
  Measure.le_iff.mpr fun B measurable => by
    rw [nextWindow, Measure.map_apply (by fun_prop) measurable]
    exact firstWindow_preimage_le ⟨zero_le_one, le_rfl⟩ measurable

/-- Nor are they together. -/
theorem bothWindows_le : bothWindows ≤ volume.restrict (Icc 0 2) :=
  Measure.le_iff.mpr fun B measurable => by
    rw [bothWindows, Measure.map_apply (by fun_prop) measurable,
      Measure.prod_apply (measurable_add measurable)]
    calc ∫⁻ s, firstWindow (Prod.mk s ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' B)) ∂firstWindow
        ≤ ∫⁻ _, volume.restrict (Icc 0 2) B ∂firstWindow := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s s_mem
          exact firstWindow_preimage_le s_mem measurable
      _ = _ := by simp

/-- **The next window** is the first of the next block. -/
theorem windowMean_nextWindow [NormedSpace ℝ E] (T : ℝ) (N : ℕ) (f : ℝ → E) (k : ℕ) :
    windowMean nextWindow T N f k = windowMean firstWindow T N f (k + 1) := by
  unfold windowMean nextWindow
  rw [(measurableEmbedding_addLeft (1 : ℝ)).integral_map]
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]

/-- A window has some length. -/
theorem windowLength_pos (T_pos : 0 < T) (N : ℕ) : 0 < windowLength T N := by
  unfold windowLength
  positivity

/-- A window ends by the time `T`. -/
theorem window_mem (T_pos : 0 < T) {k : ℕ} (k_lt : k < N) {r : ℝ} (r_mem : r ∈ Icc (0 : ℝ) 2) :
    windowLength T N * (k + r) ∈ Icc 0 T := by
  have length := windowLength_pos T_pos N
  have whole : windowLength T N * (N + 1) = T := by
    unfold windowLength
    field_simp
  have last : (k : ℝ) + 1 ≤ N := by exact_mod_cast k_lt
  exact ⟨mul_nonneg length.le (add_nonneg k.cast_nonneg r_mem.1),
    (mul_le_mul_of_nonneg_left (by linarith [r_mem.2]) length.le).trans_eq whole⟩

/-- A time of a window is near each time of its block. -/
theorem abs_window_sub_le (T_pos : 0 < T) {k : ℕ} (k_lt : k < N) {r t : ℝ}
    (r_mem : r ∈ Icc (0 : ℝ) 2) (t_mem : t ∈ Icc (T / N * k) (T / N * (k + 1))) :
    |windowLength T N * (k + r) - t| ≤ 2 * (T / N) := by
  have N_pos : (0 : ℝ) < N := by exact_mod_cast k.zero_le.trans_lt k_lt
  have last : (k : ℝ) + 1 ≤ N := by exact_mod_cast k_lt
  have split : T / N = windowLength T N + windowLength T N / N := by
    unfold windowLength
    field_simp
  have length := windowLength_pos T_pos N
  have short : windowLength T N / N * k ≤ windowLength T N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ N_pos]
    exact mul_le_mul_of_nonneg_left (by linarith) length.le
  have part_nonneg : 0 ≤ windowLength T N / N := by positivity
  have short_nonneg : 0 ≤ windowLength T N / N * k := by positivity
  have low := mul_nonneg length.le r_mem.1
  have high := mul_le_mul_of_nonneg_left r_mem.2 length.le
  rw [split] at t_mem ⊢
  rw [abs_le]
  constructor <;> nlinarith [t_mem.1, t_mem.2]

/-- A time of a block is one of the times up to `T`. -/
theorem block_mem (T_pos : 0 < T) {k : ℕ} (k_lt : k < N) {t : ℝ}
    (t_mem : t ∈ Icc (T / N * k) (T / N * (k + 1))) : t ∈ Icc 0 T := by
  have N_pos : (0 : ℝ) < N := by exact_mod_cast k.zero_le.trans_lt k_lt
  have block_pos : 0 < T / N := by positivity
  have last : (k : ℝ) + 1 ≤ N := by exact_mod_cast k_lt
  exact ⟨(by positivity : 0 ≤ T / N * k).trans t_mem.1, t_mem.2.trans
    ((mul_le_mul_of_nonneg_left last block_pos.le).trans_eq (div_mul_cancel₀ _ N_pos.ne'))⟩

/-- Each time is in some block. -/
theorem exists_block (T_pos : 0 < T) (N_pos : 0 < N) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    ∃ k < N, t ∈ Icc (T / N * k) (T / N * (k + 1)) := by
  have N_pos' : (0 : ℝ) < N := by exact_mod_cast N_pos
  have block_pos : 0 < T / N := by positivity
  by_cases last : t = T
  · refine ⟨N - 1, by omega, ?_⟩
    have whole : T / N * N = T := div_mul_cancel₀ _ N_pos'.ne'
    rw [Nat.cast_sub N_pos, Nat.cast_one, sub_add_cancel, whole, mul_sub, whole, last]
    exact ⟨by linarith, le_rfl⟩
  · have part_nonneg : 0 ≤ t / (T / N) := div_nonneg t_mem.1 block_pos.le
    refine ⟨⌊t / (T / N)⌋₊, (Nat.floor_lt part_nonneg).mpr ?_, ?_, ?_⟩
    · rw [div_lt_iff₀ block_pos, mul_div_cancel₀ _ N_pos'.ne']
      exact t_mem.2.lt_of_ne last
    · rw [mul_comm, ← le_div_iff₀ block_pos]
      exact Nat.floor_le part_nonneg
    · rw [mul_comm, ← div_le_iff₀ block_pos]
      exact (Nat.lt_floor_add_one _).le

/-- A block ends after it begins. -/
theorem block_ordered (T_pos : 0 < T) (N k : ℕ) : T / N * k ≤ T / N * (k + 1) := by
  have : 0 ≤ T / N := by positivity
  linarith [mul_add (T / N) k 1]

/-- What is integrable over the time is so over a block. -/
theorem intervalIntegrable_block {q : ℝ → ℝ} (T_pos : 0 < T) (integrable : IntegrableOn q (Icc 0 T))
    {k : ℕ} (k_lt : k < N) : IntervalIntegrable q volume (T / N * k) (T / N * (k + 1)) := by
  refine (integrable.mono_set ?_).intervalIntegrable
  rw [uIcc_of_le (block_ordered T_pos N k)]
  exact fun t t_mem => block_mem T_pos k_lt t_mem

/-- **The blocks make up the time.** -/
theorem sum_blocks {q : ℝ → ℝ} (T_pos : 0 < T) (N_pos : 0 < N)
    (integrable : IntegrableOn q (Icc 0 T)) :
    ∑ k ∈ Finset.range N, ∫ t in (T / N * k)..(T / N * (k + 1)), q t = ∫ t in 0..T, q t := by
  have total := intervalIntegral.sum_integral_adjacent_intervals (f := q) (μ := volume)
    (a := fun k : ℕ => T / N * k) (n := N) fun k k_lt => by
      simpa using intervalIntegrable_block T_pos integrable k_lt
  have whole : T / N * N = T := div_mul_cancel₀ _ (by exact_mod_cast N_pos.ne')
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, whole] using total

/-- In units of a window, time is scaled. -/
private theorem map_window (T_pos : 0 < T) (N k : ℕ) :
    Measure.map (fun r : ℝ => windowLength T N * (k + r)) volume =
      ENNReal.ofReal (windowLength T N)⁻¹ • volume := by
  have length := windowLength_pos T_pos N
  have split : (fun r : ℝ => windowLength T N * (k + r)) =
      (windowLength T N * ·) ∘ ((k : ℝ) + ·) := rfl
  rw [split, ← Measure.map_map (measurable_const_mul _) (measurable_const_add _),
    (measurePreserving_add_left volume (k : ℝ)).map_eq, Real.map_volume_mul_left length.ne',
    abs_of_pos (inv_pos.mpr length)]

/-- What holds at almost every time holds at almost every time of a window. -/
theorem ae_window (light : μ ≤ volume.restrict (Icc 0 2)) (T_pos : 0 < T) {p : ℝ → Prop}
    (always : ∀ᵐ t, t ∈ Icc 0 T → p t) {k : ℕ} (k_lt : k < N) :
    ∀ᵐ r ∂μ, p (windowLength T N * (k + r)) := by
  have moved : ∀ᵐ r : ℝ, windowLength T N * (k + r) ∈ Icc 0 T → p (windowLength T N * (k + r)) := by
    refine ae_of_ae_map (by fun_prop) (p := fun t => t ∈ Icc 0 T → p t) ?_
    rw [map_window T_pos]
    exact Measure.ae_smul_measure always _
  have wide : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 2), p (windowLength T N * (k + r)) := by
    filter_upwards [ae_restrict_of_ae moved, ae_restrict_mem measurableSet_Icc]
      with r holds r_mem
    exact holds (window_mem T_pos k_lt r_mem)
  exact (Measure.absolutelyContinuous_of_le light).ae_le wide

/-- A square-integrable quantity is so over a window. -/
theorem memLp_window (light : μ ≤ volume.restrict (Icc 0 2)) (T_pos : 0 < T)
    (square : MemLp f 2 (volume.restrict (Icc 0 T))) {k : ℕ} (k_lt : k < N) :
    MemLp (fun r => f (windowLength T N * (k + r))) 2 μ := by
  have length := windowLength_pos T_pos N
  refine MemLp.mono_measure light ?_
  have whole : MemLp ((Icc 0 T).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr square
  have scaled := map_window T_pos N k
  have moved : MemLp ((Icc 0 T).indicator f ∘ fun r : ℝ => windowLength T N * (k + r)) 2
      volume := by
    refine (memLp_map_measure_iff ?_ (by fun_prop)).mp ?_
    · rw [scaled]
      exact whole.aestronglyMeasurable.smul_measure _
    · rw [scaled]
      exact whole.smul_measure ENNReal.ofReal_ne_top
  refine (memLp_congr_ae ?_).mp (moved.restrict (Icc 0 2))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r r_mem
  exact indicator_of_mem (window_mem T_pos k_lt r_mem) f

variable [IsProbabilityMeasure μ]

/-- **The square of a mean** is at most the mean of the squares, over a window or two. -/
theorem norm_windowMean_sq_le [NormedSpace ℝ E] (light : μ ≤ volume.restrict (Icc 0 2))
    (T_pos : 0 < T) (square : MemLp f 2 (volume.restrict (Icc 0 T))) {k : ℕ} (k_lt : k < N) :
    ‖windowMean μ T N f k‖ ^ 2 ≤ (windowLength T N)⁻¹ *
      ∫ t in (windowLength T N * k)..(windowLength T N * (k + 2)), ‖f t‖ ^ 2 := by
  have part := memLp_window light T_pos square k_lt
  have wide := memLp_window (μ := volume.restrict (Icc 0 2)) le_rfl T_pos square k_lt
  have length := windowLength_pos T_pos N
  calc ‖windowMean μ T N f k‖ ^ 2 ≤ (∫ r, ‖f (windowLength T N * (k + r))‖ ∂μ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
    _ ≤ ∫ r, ‖f (windowLength T N * (k + r))‖ ^ 2 ∂μ :=
        (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (by fun_prop) isClosed_univ
          (.of_forall fun _ => mem_univ _) (part.integrable one_le_two).norm
            (part.integrable_norm_pow two_ne_zero)
    _ ≤ ∫ r in Icc 0 2, ‖f (windowLength T N * (k + r))‖ ^ 2 :=
        integral_mono_measure light (.of_forall fun _ => sq_nonneg _)
          (wide.integrable_norm_pow two_ne_zero)
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_two]
      have := intervalIntegral.integral_comp_mul_add (a := 0) (b := 2)
        (fun t => ‖f t‖ ^ 2) length.ne' (windowLength T N * k)
      simp only [smul_eq_mul, mul_zero, zero_add] at this
      convert this using 3 <;> ring_nf

/-- The squares over all windows are at most twice those over the time. -/
theorem sum_window_le {q : ℝ → ℝ} (T_pos : 0 < T) (q_nonneg : ∀ t, 0 ≤ q t)
    (integrable : IntegrableOn q (Icc 0 T)) :
    ∑ k ∈ Finset.range N, ∫ t in (windowLength T N * k)..(windowLength T N * (k + 2)), q t ≤
      2 * ∫ t in 0..T, q t := by
  have length := windowLength_pos T_pos N
  let a (k : ℕ) : ℝ := windowLength T N * k
  have whole : a (N + 1) = T := by
    simp only [a, windowLength]
    push_cast
    field_simp
  have mono : Monotone a := fun i j le =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast le) length.le
  have start : a 0 = 0 := by simp [a]
  have within {i j : ℕ} (i_le : i ≤ N + 1) (j_le : j ≤ N + 1) :
      IntervalIntegrable q volume (a i) (a j) := by
    refine (integrable.mono_set ?_).intervalIntegrable
    refine uIcc_subset_Icc ⟨start ▸ mono i.zero_le, whole ▸ mono i_le⟩
      ⟨start ▸ mono j.zero_le, whole ▸ mono j_le⟩
  have single (m : ℕ) (m_le : m ≤ 1) :
      ∑ k ∈ Finset.range N, ∫ t in (a (k + m))..(a (k + m + 1)), q t ≤ ∫ t in 0..T, q t := by
    have total := intervalIntegral.sum_integral_adjacent_intervals (f := q) (μ := volume)
      (a := fun k => a (k + m)) (n := N) fun k k_lt => by
        have : k + 1 + m = k + m + 1 := by ring
        rw [this]
        exact within (by omega) (by omega)
    have again (k : ℕ) : a (k + 1 + m) = a (k + m + 1) := by congr 1; ring
    simp only [again] at total
    rw [total]
    refine intervalIntegral.integral_mono_interval (start ▸ mono (Nat.zero_le _))
      (mono (by omega)) (whole ▸ mono (by omega)) (.of_forall q_nonneg) ?_
    exact (integrable.mono_set (uIcc_of_le T_pos.le).subset).intervalIntegrable
  have each (k : ℕ) (k_mem : k ∈ Finset.range N) :
      ∫ t in (windowLength T N * k)..(windowLength T N * (k + 2)), q t =
        (∫ t in (a (k + 0))..(a (k + 0 + 1)), q t) + ∫ t in (a (k + 1))..(a (k + 1 + 1)), q t := by
    have k_lt := Finset.mem_range.mp k_mem
    rw [intervalIntegral.integral_add_adjacent_intervals (within (by omega) (by omega))
      (within (by omega) (by omega))]
    congr 1
    simp only [a]
    push_cast
    ring
  rw [Finset.sum_congr rfl each, Finset.sum_add_distrib]
  linarith [single 0 zero_le_one, single 1 le_rfl]

/-- **The means over windows come near the quantity** in the mean square, as the blocks become
short. -/
theorem exists_windowMean_near [NormedSpace ℝ E] [CompleteSpace E]
    (light : μ ≤ volume.restrict (Icc 0 2)) (T_pos : 0 < T)
    (square : MemLp f 2 (volume.restrict (Icc 0 T))) {κ : ℝ} (κ_pos : 0 < κ) :
    ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∑ k ∈ Finset.range N,
      ∫ t in (T / N * k)..(T / N * (k + 1)), ‖windowMean μ T N f k - f t‖ ^ 2 ≤ κ := by
  -- a continuous quantity that is near this one
  let e : ℝ := κ / 30
  have e_pos : 0 < e := by positivity
  obtain ⟨g, g_near, g_square⟩ := square.exists_boundedContinuous_eLpNorm_sub_le (by simp)
    (ε := ENNReal.ofReal √e) (by simpa using e_pos)
  let h (t : ℝ) : E := f t - g t
  have rest : MemLp h 2 (volume.restrict (Icc 0 T)) := square.sub g_square
  have rest_le : ∫ t in 0..T, ‖h t‖ ^ 2 ≤ e := by
    rw [intervalIntegral.integral_of_le T_pos.le, ← integral_Icc_eq_integral_Ioc]
    have := rest.eLpNorm_eq_integral_rpow_norm two_ne_zero (by simp)
    change eLpNorm h 2 _ ≤ _ at g_near
    rw [this] at g_near
    have root := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg e)).mp g_near
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at root
    rw [← one_div, ← Real.sqrt_eq_rpow] at root
    exact (Real.sqrt_le_sqrt_iff e_pos.le).mp root
  let η : ℝ := √(e / T)
  have η_pos : 0 < η := by positivity
  obtain ⟨δ, δ_pos, close⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) g.continuous.continuousOn) η
      η_pos
  obtain ⟨N₀, large⟩ := exists_nat_gt (2 * T / δ)
  refine ⟨max N₀ 1, le_max_right _ _, fun N N_ge => ?_⟩
  have N_one : 1 ≤ N := (le_max_right _ _).trans N_ge
  have N_pos : (0 : ℝ) < N := by exact_mod_cast N_one
  have short : 2 * (T / N) < δ := by
    have : 2 * T / δ < N := large.trans_le (by exact_mod_cast (le_max_left _ _).trans N_ge)
    rw [div_lt_iff₀ δ_pos] at this
    rw [← mul_div_assoc, div_lt_iff₀ N_pos]
    linarith
  have block_pos : 0 < T / N := by positivity
  have whole : T / N * N = T := div_mul_cancel₀ _ N_pos.ne'
  have length := windowLength_pos T_pos N
  let q (t : ℝ) : ℝ := ‖h t‖ ^ 2
  have q_integrable : IntegrableOn q (Icc 0 T) := rest.integrable_norm_pow two_ne_zero
  -- one block
  have one (k : ℕ) (k_mem : k ∈ Finset.range N) :
      ∫ t in (T / N * k)..(T / N * (k + 1)), ‖windowMean μ T N f k - f t‖ ^ 2 ≤
        3 * (T / N) * ((windowLength T N)⁻¹ *
          ∫ t in (windowLength T N * k)..(windowLength T N * (k + 2)), q t) +
            3 * (T / N) * η ^ 2 + 3 * ∫ t in (T / N * k)..(T / N * (k + 1)), q t := by
    have k_lt := Finset.mem_range.mp k_mem
    have mean := norm_windowMean_sq_le light T_pos rest k_lt
    set A := (windowLength T N)⁻¹ *
      ∫ t in (windowLength T N * k)..(windowLength T N * (k + 2)), q t
    have split : windowMean μ T N f k = windowMean μ T N h k + windowMean μ T N g k := by
      unfold windowMean
      rw [← integral_add ((memLp_window light T_pos rest k_lt).integrable one_le_two)
        ((memLp_window light T_pos g_square k_lt).integrable one_le_two)]
      simp [h]
    have pointwise (t : ℝ) (t_mem : t ∈ Icc (T / N * k) (T / N * (k + 1))) :
        ‖windowMean μ T N f k - f t‖ ^ 2 ≤ 3 * A + 3 * η ^ 2 + 3 * q t := by
      have near : ‖windowMean μ T N g k - g t‖ ≤ η := by
        have constant : g t = ∫ _, g t ∂μ := by rw [integral_const, probReal_univ, one_smul]
        rw [windowMean, constant, ← integral_sub
          ((memLp_window light T_pos g_square k_lt).integrable one_le_two) (integrable_const _)]
        have := norm_integral_le_of_norm_le_const (μ := μ) (C := η)
          (f := fun r => g (windowLength T N * (k + r)) - g t) ?_
        · simpa using this
        · filter_upwards [(Measure.absolutelyContinuous_of_le light).ae_le
            (ae_restrict_mem measurableSet_Icc)] with r r_mem
          rw [← dist_eq_norm]
          refine (close _ (window_mem T_pos k_lt r_mem) _ (block_mem T_pos k_lt t_mem) ?_).le
          rw [Real.dist_eq]
          exact (abs_window_sub_le T_pos k_lt r_mem t_mem).trans_lt short
      have parts : windowMean μ T N f k - f t =
          windowMean μ T N h k + (windowMean μ T N g k - g t) - h t := by
        rw [split]
        simp only [h]
        abel
      have three : ‖windowMean μ T N f k - f t‖ ≤ ‖windowMean μ T N h k‖ +
          ‖windowMean μ T N g k - g t‖ + ‖h t‖ := by
        rw [parts]
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have near_sq := pow_le_pow_left₀ (norm_nonneg _) near 2
      refine (pow_le_pow_left₀ (norm_nonneg _) three 2).trans ?_
      have : ‖windowMean μ T N h k‖ ^ 2 ≤ A := mean
      simp only [q]
      nlinarith [sq_nonneg (‖windowMean μ T N h k‖ - ‖windowMean μ T N g k - g t‖),
        sq_nonneg (‖windowMean μ T N h k‖ - ‖h t‖),
        sq_nonneg (‖windowMean μ T N g k - g t‖ - ‖h t‖)]
    have rest_part := (intervalIntegrable_block T_pos q_integrable k_lt).const_mul 3
    have bound : IntervalIntegrable (fun t => 3 * A + 3 * η ^ 2 + 3 * q t) volume
        (T / N * k) (T / N * (k + 1)) := intervalIntegrable_const.add rest_part
    have sum := intervalIntegral.integral_mono_on_of_le_Ioo (block_ordered T_pos N k) ?_ bound
      fun t t_mem => pointwise t (Ioo_subset_Icc_self t_mem)
    · refine sum.trans_eq ?_
      rw [intervalIntegral.integral_add intervalIntegrable_const rest_part,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
      ring
    · have : IntegrableOn (fun t => ‖windowMean μ T N f k - f t‖ ^ 2) (Icc 0 T) :=
        ((memLp_const _).sub square).integrable_norm_pow two_ne_zero
      exact intervalIntegrable_block T_pos this k_lt
  refine (Finset.sum_le_sum one).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  simp only [← Finset.mul_sum]
  have windows := sum_window_le (N := N) T_pos (fun t => sq_nonneg ‖h t‖) q_integrable
  have blocks : ∑ k ∈ Finset.range N, ∫ t in (T / N * k)..(T / N * (k + 1)), q t ≤ e := by
    exact (sum_blocks T_pos N_one q_integrable).trans_le rest_le
  have ratio : T / N * (windowLength T N)⁻¹ ≤ 2 := by
    unfold windowLength
    rw [inv_div, div_mul_div_comm, mul_comm (N : ℝ) T, mul_div_mul_left _ _ T_pos.ne',
      div_le_iff₀ N_pos]
    have : (1 : ℝ) ≤ N := by exact_mod_cast N_one
    linarith
  have ratio_nonneg : 0 ≤ T / N * (windowLength T N)⁻¹ := by positivity
  have sum_nonneg : 0 ≤ ∑ k ∈ Finset.range N,
      ∫ t in (windowLength T N * k)..(windowLength T N * (k + 2)), q t :=
    Finset.sum_nonneg fun k _ => intervalIntegral.integral_nonneg
      (mul_le_mul_of_nonneg_left (by linarith) length.le) fun t _ => sq_nonneg _
  have first := mul_le_mul ratio (windows.trans (mul_le_mul_of_nonneg_left rest_le zero_le_two))
    sum_nonneg zero_le_two
  have second : N * (3 * (T / N) * η ^ 2) = 3 * e := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have total : e * 30 = κ := by simp [e]
  rw [second]
  have regroup : ∀ X : ℝ, 3 * (T / N) * ((windowLength T N)⁻¹ * X) =
      3 * (T / N * (windowLength T N)⁻¹ * X) := fun X => by ring
  rw [regroup]
  linarith

end MicroSimulator
