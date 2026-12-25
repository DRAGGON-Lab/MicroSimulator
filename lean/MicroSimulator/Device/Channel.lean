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

A straight channel is a box with a port at each end. Four facts about it are used where signals are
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
* **The size of a box and of its faces**: the integral of a slope over a box is the difference of
  the integrals over two faces, `integral_inner_gradient_faces`, a face has the area of its
  rectangle, `boxArea_face`, and the volume is that area times the distance to the opposite face,
  `integral_one_boxRegion`.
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

/-- **The integral of a field over a face** of a box, the one across the axis `i` at the coordinate
`c`. -/
noncomputable def faceIntegral (a b : Fin 3 → ℝ) (i : Fin 3) (c : ℝ) (φ : ℝ³ → ℝ) : ℝ :=
  ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), φ (facePoint i c y)

/-- **The slope of a field along an axis** adds up, over a box, to the field on the far face less
the field on the near one. -/
theorem integral_inner_gradient_faces (ordered : ∀ i, a i < b i) (axis : Fin 3) {φ : ℝ³ → ℝ}
    (smooth : ContDiff ℝ ∞ φ) (s : ℝ) :
    ∫ x in boxRegion a b, ⟪EuclideanSpace.single axis s, ∇ φ x⟫ =
      s * (faceIntegral a b axis (b axis) φ - faceIntegral a b axis (a axis) φ) := by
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
  have integrable : IntegrableOn (fun x => div F x) (boxRegion a b) := by
    simp only [← slope]
    refine (ContinuousOn.integrableOn_compact (isBounded_boxRegion a b).isCompact_closure
      ?_).mono_set subset_closure
    exact (continuous_const.inner ((InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp
      (smooth.continuous_fderiv (by simp)))).continuousOn
  have whole := box_divergence ordered F (F_smooth.of_le (by simp)).contDiffOn
    F_smooth.continuous.continuousOn integrable
  simp only [e] at slope
  simp only [slope]
  rw [whole]
  have face (i : Fin 3) (c : ℝ) : ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      F (toCoordinates.symm (i.insertNth c y)) i = e i * faceIntegral a b i c φ := by
    rw [faceIntegral, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => mul_comm _ _)
  simp only [face]
  rw [Finset.sum_eq_single axis (fun i _ other => by simp [e, other]) (by simp)]
  simp only [e, PiLp.single_eq_same]
  ring

/-- **A uniform flow through a box from end to end** brings in what it takes out: the integral of
the slope of a field along an axis is zero if the field is zero on the two faces across it. -/
theorem integral_inner_gradient_box (ordered : ∀ i, a i < b i) (axis : Fin 3) {φ : ℝ³ → ℝ}
    (smooth : ContDiff ℝ ∞ φ) (zero : ∀ x ∈ closure (boxRegion a b),
      x axis = a axis ∨ x axis = b axis → φ x = 0) (s : ℝ) :
    ∫ x in boxRegion a b, ⟪EuclideanSpace.single axis s, ∇ φ x⟫ = 0 := by
  have face (c : ℝ) (c_mem : c ∈ Icc (a axis) (b axis)) (end_ : c = a axis ∨ c = b axis) :
      faceIntegral a b axis c φ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y y_mem =>
      zero _ (facePoint_mem_closure ordered axis c_mem y_mem) (by rwa [facePoint_apply_same])
  rw [integral_inner_gradient_faces ordered axis smooth,
    face _ (right_mem_Icc.mpr (ordered axis).le) (.inr rfl),
    face _ (left_mem_Icc.mpr (ordered axis).le) (.inl rfl), sub_zero, mul_zero]

/-- **The same for a slope that grows along its axis**, from zero at the coordinate `c`: what the
faces give, less the field within the box. -/
theorem integral_coordinate_mul_gradient (ordered : ∀ i, a i < b i) (i : Fin 3) {φ : ℝ³ → ℝ}
    (smooth : ContDiff ℝ ∞ φ) (c : ℝ) :
    ∫ x in boxRegion a b, (x i - c) * ⟪EuclideanSpace.single i 1, ∇ φ x⟫ =
      (b i - c) * faceIntegral a b i (b i) φ - (a i - c) * faceIntegral a b i (a i) φ -
        ∫ x in boxRegion a b, φ x := by
  let ψ (x : ℝ³) : ℝ := (x i - c) * φ x
  have ψ_smooth : ContDiff ℝ ∞ ψ := ((contDiff_coordinate i).sub contDiff_const).mul smooth
  have continuous_slope {χ : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ χ) :
      Continuous fun x => ⟪(EuclideanSpace.single i 1 : ℝ³), ∇ χ x⟫ :=
    continuous_const.inner ((InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp
      (smooth.continuous_fderiv (by simp)))
  have product (x : ℝ³) : (x i - c) * ⟪(EuclideanSpace.single i 1 : ℝ³), ∇ φ x⟫ =
      ⟪(EuclideanSpace.single i 1 : ℝ³), ∇ ψ x⟫ - φ x := by
    have along : HasFDerivAt (fun x : ℝ³ => x i - c) (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.sub_const c
    have both := along.mul (smooth.differentiable (by simp) x).hasFDerivAt
    have pairs (L : ℝ³ →L[ℝ] ℝ) : ⟪(EuclideanSpace.single i 1 : ℝ³),
        (InnerProductSpace.toDual ℝ ℝ³).symm L⟫ = L (EuclideanSpace.single i 1) := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rw [gradient, gradient, pairs, pairs, show fderiv ℝ ψ x = _ from both.fderiv]
    simp
  have integrable {f : ℝ³ → ℝ} (continuous : Continuous f) : IntegrableOn f (boxRegion a b) :=
    (continuous.continuousOn.integrableOn_compact
      (isBounded_boxRegion a b).isCompact_closure).mono_set subset_closure
  have face (d : ℝ) : faceIntegral a b i d ψ = (d - c) * faceIntegral a b i d φ := by
    rw [faceIntegral, faceIntegral, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [ψ, facePoint_apply_same]
  simp only [product]
  rw [integral_sub (integrable (continuous_slope ψ_smooth)) (integrable smooth.continuous),
    integral_inner_gradient_faces ordered i ψ_smooth, face, face, one_mul]

/-- **The volume of a box** is the area of a face times the distance to the opposite one. -/
theorem integral_one_boxRegion (ordered : ∀ i, a i < b i) (i : Fin 3) :
    ∫ _ in boxRegion a b, (1 : ℝ) =
      (b i - a i) * ∏ j, (b (i.succAbove j) - a (i.succAbove j)) := by
  have face (c : ℝ) : faceIntegral a b i c (fun _ => 1) =
      ∏ j, (b (i.succAbove j) - a (i.succAbove j)) := by
    have size := Real.volume_Icc_pi_toReal (a := a ∘ i.succAbove) (b := b ∘ i.succAbove)
      fun j => (ordered _).le
    rw [faceIntegral, setIntegral_const, measureReal_def, size, smul_eq_mul, mul_one]
    rfl
  have parts := integral_coordinate_mul_gradient ordered i (φ := fun _ => 1) contDiff_const (a i)
  have flat (x : ℝ³) : ∇ (fun _ : ℝ³ => (1 : ℝ)) x = 0 := gradient_const x 1
  simp only [flat, inner_zero_right, mul_zero, integral_zero, face, sub_self, zero_mul,
    sub_zero] at parts
  linarith

/-- **The area of a face of a box**, with its edges. -/
theorem boxArea_face (ordered : ∀ i, a i < b i) (i : Fin 3) (upper : Bool) :
    (boxArea a b {x ∈ closure (boxRegion a b) | x i = if upper then b i else a i}).toReal =
      ∏ j, (b (i.succAbove j) - a (i.succAbove j)) := by
  set face : Set ℝ³ := {x ∈ closure (boxRegion a b) | x i = if upper then b i else a i} with face_eq
  have size (k : Fin 3) (c : ℝ) :
      Measure.map (facePoint k c) (volume.restrict (openFace a b k)) face =
        volume (facePoint k c ⁻¹' face ∩ openFace a b k) := by
    rw [(measurableEmbedding_facePoint k c).map_apply, Measure.restrict_apply' ?_]
    exact .univ_pi fun _ => measurableSet_Ioo
  -- the open face across another axis has no point on this one
  have other {k : Fin 3} (ne : i ≠ k) (c : ℝ) : facePoint k c ⁻¹' face ∩ openFace a b k = ∅ := by
    refine eq_empty_of_forall_notMem fun y ⟨on, inside⟩ => ?_
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ne
    have between := inside j (mem_univ j)
    have on := on.2
    rw [facePoint_apply_succAbove] at on
    split_ifs at on
    exacts [between.2.ne on, between.1.ne' on]
  have opposite {c : ℝ} (ne : c ≠ if upper then b i else a i) :
      facePoint i c ⁻¹' face ∩ openFace a b i = ∅ := by
    refine eq_empty_of_forall_notMem fun y ⟨on, _⟩ => ne ?_
    rw [← on.2, facePoint_apply_same]
  have same {c : ℝ} (eq : c = if upper then b i else a i) (c_mem : c ∈ Icc (a i) (b i)) :
      facePoint i c ⁻¹' face ∩ openFace a b i = openFace a b i := by
    refine inter_eq_right.mpr fun y inside => ⟨facePoint_mem_closure ordered i c_mem
      ⟨fun j => (inside j (mem_univ j)).1.le, fun j => (inside j (mem_univ j)).2.le⟩, ?_⟩
    rw [facePoint_apply_same, eq]
  have area : volume (openFace a b i) =
      ∏ j, ENNReal.ofReal (b (i.succAbove j) - a (i.succAbove j)) := Real.volume_pi_Ioo
  rw [boxArea, Measure.finsetSum_apply, Finset.sum_eq_single i (fun k _ ne => by
    rw [Measure.add_apply, size, size, other ne.symm, other ne.symm, measure_empty, add_zero])
      (by simp), Measure.add_apply, size, size]
  have value : (∏ j, ENNReal.ofReal (b (i.succAbove j) - a (i.succAbove j))).toReal =
      ∏ j, (b (i.succAbove j) - a (i.succAbove j)) := by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ => ENNReal.toReal_ofReal (sub_pos.mpr (ordered _)).le
  cases upper
  · rw [opposite (by simpa using (ordered i).ne'), measure_empty, zero_add,
      same (by simp) (left_mem_Icc.mpr (ordered i).le), area, value]
  · rw [opposite (c := a i) (by simpa using (ordered i).ne), measure_empty, add_zero,
      same (by simp) (right_mem_Icc.mpr (ordered i).le), area, value]

end MicroSimulator
