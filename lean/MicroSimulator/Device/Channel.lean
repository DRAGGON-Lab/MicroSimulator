module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension /- a smooth cutoff -/
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct /- balls of space -/
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition /- smoothTransition -/
public import Mathlib.MeasureTheory.Integral.DominatedConvergence /- limits of integrals -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus /- slopes -/
public import MicroSimulator.Device.Box /- Device.box, box_divergence -/
public import MicroSimulator.Device.Fields /- solutes, IsTestSolute -/

/-!
# A box with open sides

A straight channel is a box with a port at each end. Three facts about it are used where signals are
carried through it.

* **A ramp between two levels** can be smooth, constant near both ends, and as close to a straight
  line as one likes, `exists_ramps`.
* **A concentration stands at any two levels** in the ports, `Device.nonempty_solutes_of_sides`,
  where the ports lie on two opposite faces: it goes from one level to the other between them. Ports
  on faces that meet at an edge would have none if their levels differ, since no concentration with
  a square-integrable gradient jumps at an edge.
* **A uniform flow from end to end makes nothing of a signal**, `integral_inner_gradient_box`:
  tested with a field that is zero at both ends, the rate at which it carries a uniform
  concentration is zero. What it brings in at one end it takes out at the other.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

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

/-- **Ramps.** Between two levels goes a smooth function that is constant near both ends, and whose
slope is bounded and tends to that of the straight line. -/
theorem exists_ramps {a b : ℝ} (ordered : a < b) (low high : ℝ) :
    ∃ h : ℕ → ℝ → ℝ, ∃ C : ℝ, (∀ n, ContDiff ℝ ∞ (h n)) ∧ (∀ n, ∀ᶠ t in 𝓝 a, h n t = low) ∧
      (∀ n, ∀ᶠ t in 𝓝 b, h n t = high) ∧ (∀ n t, |deriv (h n) t| ≤ C) ∧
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
  -- where it is zero nothing is added
  have flat {n : ℕ} {e : ℝ} (zero : ∀ᶠ t in 𝓝 e, ψ n t = 0) :
      ∀ᶠ t in 𝓝 e, ∫ s in e..t, ψ n s = 0 := by
    obtain ⟨ε, ε_pos, zero⟩ := Metric.eventually_nhds_iff_ball.mp zero
    filter_upwards [Metric.ball_mem_nhds e ε_pos] with t t_mem
    refine intervalIntegral.integral_zero_ae (.of_forall fun s s_mem => zero s ?_)
    exact (convex_ball e ε).ordConnected.uIcc_subset (Metric.mem_ball_self ε_pos) t_mem
      (uIoc_subset_uIcc s_mem)
  have before (n : ℕ) {d : ℝ → ℝ} {e : ℝ} (continuous : Continuous d) (zero : d e = 0) :
      ∀ᶠ t in 𝓝 e, σ ((n + 1) * d t - 1) = 0 := by
    have : Continuous fun t => (n + 1) * d t - 1 := by fun_prop
    filter_upwards [this.continuousAt.eventually_lt_const (show (n + 1) * d e - 1 < 0 by
      rw [zero]; norm_num)] with t less
    exact Real.smoothTransition.zero_of_nonpos less.le
  refine ⟨h, |high - low| / ((b - a) / 2), fun n => ?_, fun n => ?_, fun n => ?_, fun n t => ?_,
    fun t t_mem => ?_⟩
  · refine contDiff_infty_iff_deriv.mpr ⟨fun t => (slope n t).differentiableAt, ?_⟩
    rw [slope_eq]
    exact contDiff_const.mul (ψ_smooth _)
  · filter_upwards [flat (n := n + N) (e := a) (by
      filter_upwards [before (n + N) (continuous_id.sub continuous_const) (sub_self a)] with t zero
      exact mul_eq_zero_of_left zero _)] with t none
    simp only [h]
    rw [none, mul_zero, add_zero]
  · filter_upwards [flat (n := n + N) (e := b) (by
      filter_upwards [before (n + N) (continuous_const.sub continuous_id) (sub_self b)] with t zero
      exact mul_eq_zero_of_right _ zero)] with t none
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

/-- **A ramp across a device is a test field**, where every port lies in one of two planes across
one axis and all ports in a plane stand at one level. -/
theorem Device.isTestSolute_ramp {σ : Type*} {device : Device σ} {axis : Fin 3} {a b : ℝ}
    {level : σ → ℝ} {low high : ℝ} (sides : ∀ i, ∀ x ∈ device.port i,
      x axis = a ∧ level i = low ∨ x axis = b ∧ level i = high) {χ : ℝ³ → ℝ}
    (χ_smooth : ContDiff ℝ ∞ χ) (χ_compact : HasCompactSupport χ)
    (χ_one : ∀ i, ∀ x ∈ device.port i, χ =ᶠ[𝓝 x] fun _ => 1) {h : ℝ → ℝ} (smooth : ContDiff ℝ ∞ h)
    (at_low : ∀ᶠ t in 𝓝 a, h t = low) (at_high : ∀ᶠ t in 𝓝 b, h t = high) :
    device.IsTestSolute level fun x => χ x * h (x axis) := by
  refine ⟨χ_smooth.mul (smooth.comp (contDiff_coordinate axis)), χ_compact.mul_right,
    fun i => eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_⟩
  have along : Tendsto (fun y : ℝ³ => y axis) (𝓝 x) (𝓝 (x axis)) :=
    (contDiff_coordinate axis).continuous.continuousAt
  rcases sides i x x_mem with ⟨x_eq, level_eq⟩ | ⟨x_eq, level_eq⟩ <;> rw [x_eq] at along
  · filter_upwards [χ_one i x x_mem, along.eventually at_low] with y one value
    rw [one, value, one_mul, level_eq]
  · filter_upwards [χ_one i x x_mem, along.eventually at_high] with y one value
    rw [one, value, one_mul, level_eq]

/-- **A concentration stands at the levels of the ports**, where every port lies in one of two
planes across one axis and all ports in a plane stand at one level. -/
theorem Device.nonempty_solutes_of_sides {σ : Type*} (device : Device σ) (axis : Fin 3) {a b : ℝ}
    (ordered : a < b) {level : σ → ℝ} (low high : ℝ) (sides : ∀ i, ∀ x ∈ device.port i,
      x axis = a ∧ level i = low ∨ x axis = b ∧ level i = high) {s : Set ℝ³}
    (bounded : Bornology.IsBounded s) (within : ∀ i, device.port i ⊆ s) :
    (device.solutes level).Nonempty := by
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

/-- **A uniform flow through a box from end to end** brings in what it takes out: the integral of
the slope of a field along an axis is zero if the field is zero on the two faces across it. -/
theorem integral_inner_gradient_box (ordered : ∀ i, a i < b i) (axis : Fin 3) {φ : ℝ³ → ℝ}
    (smooth : ContDiff ℝ ∞ φ) (zero : ∀ x ∈ closure (boxRegion a b),
      x axis = a axis ∨ x axis = b axis → φ x = 0) (s : ℝ) :
    ∫ x in boxRegion a b, ⟪EuclideanSpace.single axis s, ∇ φ x⟫ = 0 := by
  let e : ℝ³ := EuclideanSpace.single axis s
  let F (x : ℝ³) : ℝ³ := φ x • e
  have F_smooth : ContDiff ℝ ∞ F := smooth.smul contDiff_const
  have slope (x : ℝ³) : ⟪e, ∇ φ x⟫ = div F x := by
    have differentiable := smooth.differentiable (by simp) x
    have derivative (v : ℝ³) : fderiv ℝ F x v = fderiv ℝ φ x v • e := by
      simp only [F]
      rw [fderiv_smul_const differentiable]
      rfl
    unfold div
    simp only [derivative]
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
    rw [Finset.sum_eq_single axis (fun i _ other => by simp [e, other]) (by simp)]
    have scaled : e = s • EuclideanSpace.single axis (1 : ℝ) := by
      ext i
      simp [e]
    rw [scaled, map_smul]
    simp [mul_comm]
  have compact : IsCompact (closure (boxRegion a b)) := by
    rw [closure_boxRegion ordered]
    exact toCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  have integrable : IntegrableOn (fun x => div F x) (boxRegion a b) := by
    simp only [← slope]
    refine (ContinuousOn.integrableOn_compact compact ?_).mono_set subset_closure
    exact (continuous_const.inner ((InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp
      (smooth.continuous_fderiv (by simp)))).continuousOn
  have whole := box_divergence ordered F (F_smooth.of_le (by simp)).contDiffOn
    F_smooth.continuous.continuousOn integrable
  simp only [e] at slope
  simp only [slope]
  rw [whole]
  refine Finset.sum_eq_zero fun i _ => ?_
  have face (c : ℝ) (c_mem : c ∈ Icc (a i) (b i)) (end_ : c = a i ∨ c = b i) :
      ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        F (toCoordinates.symm (i.insertNth c y)) i = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y y_mem => ?_
    change φ (facePoint i c y) * e i = 0
    by_cases same : i = axis
    · subst same
      rw [zero _ (facePoint_mem_closure ordered i c_mem y_mem)
        (by rwa [facePoint_apply_same]), zero_mul]
    · simp [e, same]
  rw [face (b i) (right_mem_Icc.mpr (ordered i).le) (.inr rfl),
    face (a i) (left_mem_Icc.mpr (ordered i).le) (.inl rfl), sub_zero]

end MicroSimulator
