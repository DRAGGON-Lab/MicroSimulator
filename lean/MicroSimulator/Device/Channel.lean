module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension /- a smooth cutoff -/
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct /- balls of space -/
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition /- smoothTransition -/
public import Mathlib.Geometry.Manifold.PartitionOfUnity /- smooth shares between closed sets -/
public import Mathlib.MeasureTheory.Integral.DominatedConvergence /- limits of integrals -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus /- slopes -/
public import MicroSimulator.Device.Box /- Device.box, box_divergence -/
public import MicroSimulator.Device.Fields /- solutes, IsTestSolute -/

/-!
# A box with open sides

A straight channel is a box with a port at each end. Two facts about it are used where fluid and
signals pass through it.

* **A ramp between two levels** can be smooth, constant near both ends and beyond them, and as close
  to a straight line as one likes, `exists_ramps`.
* **A concentration stands at any two levels** in the ports, `Device.nonempty_solutes_of_sides`,
  where the ports lie on two opposite faces: it goes from one level to the other between them. Ports
  on faces that meet at an edge would have none if their levels differ, since no concentration with
  a square-integrable gradient jumps at an edge.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient Manifold RealInnerProductSpace

namespace MicroSimulator

variable {a b : Fin 3 → ℝ}

/-- A coordinate as a smooth function. -/
theorem contDiff_coordinate (i : Fin 3) : ContDiff ℝ ∞ fun x : ℝ³ => x i :=
  (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff

/-- A smooth cutoff that is one near every point of a bounded set. -/
theorem exists_cutoff {s : Set ℝ³} (bounded : Bornology.IsBounded s) :
    ∃ χ : ℝ³ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ x ∈ s, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨R, inside⟩ := bounded.subset_ball 0
  let bump : ContDiffBump (0 : ℝ³) :=
    ⟨max R 1, max R 1 + 1, lt_max_of_lt_right one_pos, lt_add_one _⟩
  exact ⟨bump, bump.contDiff, bump.hasCompactSupport, fun x x_mem =>
    bump.eventuallyEq_one_of_mem_ball (Metric.ball_subset_ball (le_max_left _ _) (inside x_mem))⟩

/-- **A smooth share between two closed sets**, one near the first and zero near the second. -/
theorem exists_share_between {A B : Set ℝ³} (closed_A : IsClosed A) (closed_B : IsClosed B)
    (apart : Disjoint A B) : ∃ θ : ℝ³ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      (∀ x ∈ A, ∀ᶠ y in 𝓝 x, θ y = 1) ∧ ∀ x ∈ B, ∀ᶠ y in 𝓝 x, θ y = 0 := by
  obtain ⟨θ, zero, one, within⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ³) closed_B closed_A
      apart.symm
  exact ⟨θ, θ.contMDiff.contDiff, within, eventually_nhdsSet_iff_forall.mp one,
    eventually_nhdsSet_iff_forall.mp zero⟩

/-- **Ramps.** Between two levels goes a smooth function that is constant near both ends and beyond
them, and whose slope is bounded and tends to that of the straight line. -/
theorem exists_ramps {a b : ℝ} (ordered : a < b) (low high : ℝ) :
    ∃ h : ℕ → ℝ → ℝ, ∃ C : ℝ, (∀ n, ContDiff ℝ ∞ (h n)) ∧ (∀ n, ∀ᶠ t in 𝓝ˢ (Iic a), h n t = low) ∧
      (∀ n, ∀ᶠ t in 𝓝ˢ (Ici b), h n t = high) ∧ (∀ n t, |deriv (h n) t| ≤ C) ∧
      ∀ t ∈ Ioo a b, Tendsto (fun n => deriv (h n) t) atTop (𝓝 ((high - low) / (b - a))) := by
  have wide : 0 < b - a := sub_pos.mpr ordered
  let σ := Real.smoothTransition
  -- one between the ends, and zero near them
  let ψ (n : ℕ) (t : ℝ) : ℝ := σ ((n + 1) * (t - a) - 1) * σ ((n + 1) * (b - t) - 1)
  have ψ_smooth (n) : ContDiff ℝ ∞ (ψ n) := by
    refine (Real.smoothTransition.contDiff.comp ?_).mul (Real.smoothTransition.contDiff.comp ?_) <;>
      fun_prop
  have ψ_nonneg (n t) : 0 ≤ ψ n t :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have ψ_le (n t) : ψ n t ≤ 1 := (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
  have ψ_integrable (n s t) : IntervalIntegrable (ψ n) volume s t :=
    (ψ_smooth n).continuous.intervalIntegrable _ _
  have ψ_tendsto {t} (t_mem : t ∈ Ioo a b) : Tendsto (ψ · t) atTop (𝓝 1) := by
    have grows {d : ℝ} (d_pos : 0 < d) : ∀ᶠ n : ℕ in atTop, σ ((n + 1) * d - 1) = 1 := by
      filter_upwards [eventually_ge_atTop ⌈2 / d⌉₊] with n n_le
      refine Real.smoothTransition.one_of_one_le ?_
      have := (div_le_iff₀ d_pos).mp (Nat.ceil_le.mp n_le)
      linarith
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [grows (sub_pos.mpr t_mem.1), grows (sub_pos.mpr t_mem.2)] with n one one'
    change 1 = σ _ * σ _
    rw [one, one', mul_one]
  -- its integral tends to the width
  let J (n : ℕ) : ℝ := ∫ t in a..b, ψ n t
  have J_tendsto : Tendsto J atTop (𝓝 (b - a)) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := a) (b := b) (F := ψ) (f := fun _ => (1 : ℝ)) (l := atTop) (fun _ => 1)
      (.of_forall fun n => (ψ_smooth n).continuous.aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun t _ => by
        rw [Real.norm_of_nonneg (ψ_nonneg n t)]; exact ψ_le n t)
      intervalIntegrable_const (by
        have : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [this] with t ne t_mem
        rw [uIoc_of_le ordered.le] at t_mem
        exact ψ_tendsto ⟨t_mem.1, t_mem.2.lt_of_ne ne⟩)
    simpa using this
  obtain ⟨N, J_ge⟩ := eventually_atTop.mp
    (J_tendsto.eventually_const_le (show (b - a) / 2 < b - a by linarith))
  have J_pos (n) : 0 < J (n + N) := (half_pos wide).trans_le (J_ge _ (Nat.le_add_left _ _))
  let h (n : ℕ) (t : ℝ) : ℝ := low + (high - low) / J (n + N) * ∫ s in a..t, ψ (n + N) s
  have slope (n t) : HasDerivAt (h n) ((high - low) / J (n + N) * ψ (n + N) t) t :=
    ((intervalIntegral.integral_hasDerivAt_right (ψ_integrable _ _ _)
      ((ψ_smooth _).continuous.stronglyMeasurableAtFilter _ _)
        (ψ_smooth _).continuous.continuousAt).const_mul _).const_add _
  have slope_eq (n) : deriv (h n) = fun t => (high - low) / J (n + N) * ψ (n + N) t :=
    funext fun t => (slope n t).deriv
  -- near an end and beyond it nothing is added
  have near (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have early {n : ℕ} {d : ℝ} (small : d < 1 / ((n : ℝ) + 1)) : σ ((n + 1) * d - 1) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [lt_div_iff₀ (by positivity)] at small
    linarith
  refine ⟨h, |high - low| / ((b - a) / 2), fun n => ?_, fun n => ?_, fun n => ?_, fun n t => ?_,
    fun t t_mem => ?_⟩
  · refine contDiff_infty_iff_deriv.mpr ⟨fun t => (slope n t).differentiableAt, ?_⟩
    rw [slope_eq]
    exact contDiff_const.mul (ψ_smooth _)
  · have wider : Iic a ⊆ Iio (a + 1 / (((n + N : ℕ) : ℝ) + 1)) :=
      Iic_subset_Iio.mpr (lt_add_of_pos_right _ (near _))
    filter_upwards [isOpen_Iio.mem_nhdsSet.mpr wider] with t t_mem
    have none : ∫ s in a..t, ψ (n + N) s = 0 :=
      intervalIntegral.integral_zero_ae (.of_forall fun s s_mem => mul_eq_zero_of_left
        (early (by linarith [s_mem.2, max_lt (lt_add_of_pos_right a (near (n + N))) t_mem])) _)
    simp only [h, none, mul_zero, add_zero]
  · have wider : Ici b ⊆ Ioi (b - 1 / (((n + N : ℕ) : ℝ) + 1)) :=
      Ici_subset_Ioi.mpr (sub_lt_self _ (near _))
    filter_upwards [isOpen_Ioi.mem_nhdsSet.mpr wider] with t t_mem
    have none : ∫ s in b..t, ψ (n + N) s = 0 :=
      intervalIntegral.integral_zero_ae (.of_forall fun s s_mem => mul_eq_zero_of_right _
        (early (by linarith [s_mem.1, lt_min (sub_lt_self b (near (n + N))) t_mem])))
    simp only [h]
    rw [← intervalIntegral.integral_add_adjacent_intervals (ψ_integrable _ a b)
      (ψ_integrable _ b t), none, add_zero, div_mul_cancel₀ _ (J_pos n).ne']
    ring
  · rw [slope_eq, abs_mul, abs_div, abs_of_pos (J_pos n), abs_of_nonneg (ψ_nonneg _ _)]
    refine (mul_le_of_le_one_right (by have := J_pos n; positivity) (ψ_le _ _)).trans ?_
    exact div_le_div_of_nonneg_left (abs_nonneg _) (half_pos wide) (J_ge _ (Nat.le_add_left _ _))
  · simp only [slope_eq]
    have shift := tendsto_add_atTop_nat N
    simpa using ((tendsto_const_nhds (x := high - low)).div (J_tendsto.comp shift) wide.ne').mul
      ((ψ_tendsto t_mem).comp shift)

/-- **A ramp across a device is a test field**, where every port lies before the one end of the ramp
or beyond the other, and all ports on a side of it stand at one level, whatever reservoir is behind
them. -/
theorem Device.isTestSolute_ramp {σ : Type*} {device : Device σ} {axis : Fin 3} {a b : ℝ}
    {level : σ → ℝ} {low high : ℝ} (sides : ∀ i, ∀ x ∈ device.port i,
      x axis ≤ a ∧ level i = low ∨ b ≤ x axis ∧ level i = high) {χ : ℝ³ → ℝ}
    (χ_smooth : ContDiff ℝ ∞ χ) (χ_compact : HasCompactSupport χ)
    (χ_one : ∀ i, ∀ x ∈ device.port i, χ =ᶠ[𝓝 x] fun _ => 1) {h : ℝ → ℝ} (smooth : ContDiff ℝ ∞ h)
    (at_low : ∀ᶠ t in 𝓝ˢ (Iic a), h t = low) (at_high : ∀ᶠ t in 𝓝ˢ (Ici b), h t = high) :
    device.untied.IsTestSolute level fun x => χ x * h (x axis) := by
  refine ⟨χ_smooth.mul (smooth.comp (contDiff_coordinate axis)), χ_compact.mul_right, 0,
    fun i => eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_⟩
  have along : Tendsto (fun y : ℝ³ => y axis) (𝓝 x) (𝓝 (x axis)) :=
    (contDiff_coordinate axis).continuous.continuousAt
  rcases sides i x x_mem with ⟨side, level_eq⟩ | ⟨side, level_eq⟩
  · filter_upwards [χ_one i x x_mem,
      along.eventually (eventually_nhdsSet_iff_forall.mp at_low _ side)] with y one value
    rw [one, value, one_mul, ← level_eq]
    rfl
  · filter_upwards [χ_one i x x_mem,
      along.eventually (eventually_nhdsSet_iff_forall.mp at_high _ side)] with y one value
    rw [one, value, one_mul, ← level_eq]
    rfl

/-- **A concentration stands at the levels of the ports**, where every port lies on one of two
sides of a slab across one axis and all ports on a side stand at one level, whatever reservoir is
behind them. -/
theorem Device.nonempty_solutes_of_sides {σ : Type*} (device : Device σ) (axis : Fin 3) {a b : ℝ}
    (ordered : a < b) {level : σ → ℝ}
    (low high : ℝ) (sides : ∀ i, ∀ x ∈ device.port i,
      x axis ≤ a ∧ level i = low ∨ b ≤ x axis ∧ level i = high) {s : Set ℝ³}
    (bounded : Bornology.IsBounded s) (within : ∀ i, device.port i ⊆ s) :
    (device.untied.solutes level).Nonempty := by
  obtain ⟨χ, χ_smooth, χ_compact, χ_one⟩ := exists_cutoff bounded
  obtain ⟨h, _, smooth, at_low, at_high, _⟩ := exists_ramps ordered low high
  have test := isTestSolute_ramp sides χ_smooth χ_compact
    (fun i x x_mem => χ_one x (within i x_mem)) (smooth 0) (at_low 0) (at_high 0)
  have slope_compact : HasCompactSupport (∇ fun x => χ x * h 0 (x axis)) :=
    (test.compact.fderiv (𝕜 := ℝ)).comp_left
      (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (map_zero _)
  have slope_continuous : Continuous (∇ fun x => χ x * h 0 (x axis)) :=
    (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp
      (test.smooth.continuous_fderiv (by simp))
  have value := test.smooth.continuous.memLp_of_hasCompactSupport test.compact (p := 2)
    (μ := device.volume)
  have slope := slope_continuous.memLp_of_hasCompactSupport slope_compact (p := 2)
    (μ := device.volume)
  exact ⟨WithLp.toLp 2 (value.toLp, slope.toLp),
    subset_closure ⟨_, test, value.coeFn_toLp, slope.coeFn_toLp⟩⟩

end MicroSimulator
