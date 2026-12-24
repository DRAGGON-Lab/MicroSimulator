module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension /- a smooth cutoff -/
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct /- balls of space -/
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition /- smoothTransition -/
public import MicroSimulator.Device.Box /- Device.box, box_divergence -/
public import MicroSimulator.Device.Fields /- solutes, IsTestSolute -/

/-!
# A box with open sides

A straight channel is a box with a port at each end. Two facts about it are used where signals are
carried through it.

* **A concentration stands at any two levels** in the ports, `Device.nonempty_solutes_box`, where
  the ports lie on two opposite faces: it goes from one level to the other between them. Ports on
  faces that meet at an edge would have none if their levels differ, since no concentration with a
  square-integrable gradient jumps at an edge.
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

/-- **A concentration stands at the levels of the ports**, where every port lies on one of the two
faces across one axis and all ports on a face stand at one level. -/
theorem Device.nonempty_solutes_box {σ : Type*} (ordered : ∀ i, a i < b i) {port : σ → Set ℝ³}
    {port_subset : ∀ i, port i ⊆ frontier (boxRegion a b)} (axis : Fin 3) {level : σ → ℝ}
    (low high : ℝ) (sides : ∀ i, ∀ x ∈ port i,
      x axis = a axis ∧ level i = low ∨ x axis = b axis ∧ level i = high)
    (bounded : Bornology.IsBounded (closure (boxRegion a b))) :
    ((Device.box a b port port_subset).solutes level).Nonempty := by
  obtain ⟨χ, χ_smooth, χ_compact, χ_one⟩ := exists_cutoff bounded
  have wide : 0 < b axis - a axis := sub_pos.mpr (ordered axis)
  -- how far along the axis a point is, from `-1` on the lower face to `2` on the upper
  let along (x : ℝ³) : ℝ := 3 * (b axis - a axis)⁻¹ * (x axis - a axis) - 1
  have along_smooth : ContDiff ℝ ∞ along :=
    (contDiff_const.mul ((contDiff_coordinate axis).sub contDiff_const)).sub contDiff_const
  let φ (x : ℝ³) : ℝ := χ x * (low + (high - low) * Real.smoothTransition (along x))
  have smooth : ContDiff ℝ ∞ φ :=
    χ_smooth.mul (contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp along_smooth)))
  have compact : HasCompactSupport φ := χ_compact.mul_right
  have test : (Device.box a b port port_subset).IsTestSolute level φ := by
    refine ⟨smooth, compact, fun i => eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_⟩
    have near := χ_one x (frontier_subset_closure (port_subset i x_mem))
    rcases sides i x x_mem with ⟨at_low, level_eq⟩ | ⟨at_high, level_eq⟩
    · have before : along x < 0 := by simp [along, at_low]
      filter_upwards [near, along_smooth.continuous.continuousAt.eventually_lt_const before]
        with y one before
      simp only [φ]
      rw [one, Real.smoothTransition.zero_of_nonpos before.le, level_eq]
      ring
    · have after : 1 < along x := by
        simp only [along]
        rw [at_high, mul_assoc, inv_mul_cancel₀ wide.ne']
        norm_num
      filter_upwards [near, along_smooth.continuous.continuousAt.eventually_const_lt after]
        with y one after
      simp only [φ]
      rw [one, Real.smoothTransition.one_of_one_le after.le, level_eq]
      ring
  have slope_compact : HasCompactSupport (∇ φ) := (compact.fderiv (𝕜 := ℝ)).comp_left
    (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (map_zero _)
  have slope_continuous : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp (smooth.continuous_fderiv (by simp))
  have value := smooth.continuous.memLp_of_hasCompactSupport compact (p := 2)
    (μ := (Device.box a b port port_subset).volume)
  have slope := slope_continuous.memLp_of_hasCompactSupport slope_compact (p := 2)
    (μ := (Device.box a b port port_subset).volume)
  exact ⟨WithLp.toLp 2 (value.toLp, slope.toLp),
    subset_closure ⟨φ, test, value.coeFn_toLp, slope.coeFn_toLp⟩⟩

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
