module

public import MicroSimulator.Flow.Resolved.Convergence /- FluidGrid.converges -/
public import MicroSimulator.Transport.Scheme.Stability /- SiteNorm.meanSquare -/

/-!
# The solved flow carries the signals

The flow solver finds the velocity on each face of its grid, and transport takes the outward
velocities on the six sides of each fluid site from it, `FluidGrid.sideVelocity`. Two facts about
these velocities are what the convergence of transport asks of a flow.

What the sides of a site carry adds up to the divergence of the flow there, which the solver makes
zero: `FluidGrid.sum_sideVelocity_div`.

The velocities are near those of the exact flow at the centers of the sites, in the mean square over
the sites: `FluidGrid.exists_sideVelocity_near`. The solve is near the means of the exact flow over
the faces, and a mean over a face is near the velocity at the center of the site beside it, since
the flow is continuous. The drag and the force of a solve may be off by an error `e`, as they are
where cells hold back the fluid from places that are off. The velocities are then off by at most `F`
times as much, where `F` does not depend on the grid.
-/

@[expose] public section

open MeasureTheory Set Matrix
open MicroSimulator.Lattice (Direction)
open scoped unitInterval

namespace MicroSimulator.FluidGrid

variable {g : FluidGrid ℝ} {o : ℝ³} {K : Set ℝ³}

/-- **A fluid site.** -/
abbrev FluidSite (g : FluidGrid ℝ) : Type := {t : g.shape.Sites // g.fluid t}

/-- **The face on a side** of a site. -/
def sideFace (g : FluidGrid ℝ) (t : g.FluidSite) (d : Direction) : g.shape.Face :=
  ⟨d.1, if d.2 then g.shape.upperFace d.1 t else g.shape.lowerFace d.1 t⟩

/-- **The outward velocity on a side** of a site, for the velocities `U` on the faces. -/
noncomputable def sideVelocity (g : FluidGrid ℝ) (U : g.shape.Face → ℝ) (t : g.FluidSite)
    (d : Direction) : ℝ :=
  Difference.sign d * U (g.sideFace t d)

/-- **What the sides of a site carry out of it** is the divergence there. -/
theorem sum_sideVelocity_div {U : g.shape.Face → ℝ} (idle : ∀ x, g.carries x = false → U x = 0)
    (t : g.FluidSite) : ∑ d, g.sideVelocity U t d / g.h d.1 = (g.D *ᵥ U) t := by
  rw [D_mulVec idle t.2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun axis _ => ?_
  simp only [Fintype.sum_bool, sideVelocity, sideFace, Difference.sign, ↓reduceIte,
    Bool.false_eq_true]
  ring

/-- Each face is on at most two sides. -/
theorem sum_sideFace_le {f : g.shape.Face → ℝ} (f_nonneg : ∀ x, 0 ≤ f x) :
    ∑ t : g.FluidSite, ∑ d, f (g.sideFace t d) ≤ 2 * ∑ x, f x := by
  have once (axis : Fin 3) (up : Bool) :
      Function.Injective fun t : g.FluidSite =>
        if up then g.shape.upperFace axis t else g.shape.lowerFace axis t := by
    intro t t' same
    apply Subtype.ext
    cases up
    · have := g.shape.upperSite_lowerFace axis t
      rw [show g.shape.lowerFace axis t = g.shape.lowerFace axis t' from same,
        Shape.upperSite_lowerFace] at this
      exact (Option.some.inj this).symm
    · have := g.shape.lowerSite_upperFace axis t
      rw [show g.shape.upperFace axis t = g.shape.upperFace axis t' from same,
        Shape.lowerSite_upperFace] at this
      exact (Option.some.inj this).symm
  have side (axis : Fin 3) (up : Bool) :
      ∑ t : g.FluidSite, f (g.sideFace t (axis, up)) ≤ ∑ i, f ⟨axis, i⟩ := by
    change ∑ t : g.FluidSite, f ⟨axis, if up then _ else _⟩ ≤ _
    rw [← Finset.sum_image (f := fun i => f ⟨axis, i⟩) fun t _ t' _ same => once axis up same]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => f_nonneg _
  rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun axis _ => ?_
  rw [Fintype.sum_bool]
  linarith [side axis true, side axis false]

/-- **The mean over a side of a site** is near the velocity at its center, for a flow that changes
by at most `ω` over the site. -/
theorem abs_faceMean_sub_le {u : Fin 3 → ℝ³ → ℝ} {A₀ ω : ℝ} (measurable : MeasurableSet K)
    (meets : g.Meets o K u) (continuous : ∀ axis, ContinuousOn (u axis) K)
    (u_le : ∀ axis, ∀ x ∈ K, |u axis x| ≤ A₀) (t : g.FluidSite) (d : Direction)
    (near : ∀ θ, placeIn g.h o (Lattice.coordinate t.1) θ ∈ K →
      |u d.1 (placeIn g.h o (Lattice.coordinate t.1) θ) - u d.1 (g.centerOf o t)| ≤ ω) :
    |g.faceMean o u (g.sideFace t d) - u d.1 (g.centerOf o t)| ≤ ω := by
  let P (θ : Fin 3 → I) : ℝ³ :=
    placeIn g.h o (Lattice.coordinate t.1) (Function.update θ d.1 (if d.2 then 1 else 0))
  have mean : g.faceMean o u (g.sideFace t d) = ∫ θ, u d.1 (P θ) := by
    rcases d with ⟨axis, _ | _⟩
    · simp only [P, faceMean, sideFace, Bool.false_eq_true, ↓reduceIte, onFace_lowerFace]
      split_ifs with carries
      · rfl
      · have none := meets.below t axis t.2 (by simpa using carries)
        simp only [onFace_lowerFace] at none
        exact (integral_eq_zero_of_ae none).symm
    · simp only [P, faceMean, sideFace, ↓reduceIte, onFace_upperFace]
      split_ifs with carries
      · rfl
      · have none := meets.above t axis t.2 (by simpa using carries)
        simp only [onFace_upperFace] at none
        exact (integral_eq_zero_of_ae none).symm
  have inside : ∀ᵐ θ, P θ ∈ K := (meets.inside t t.2 d.1).mono fun θ all => all _
  have integrable : Integrable fun θ => u d.1 (P θ) :=
    Cube.integrable_of_le measurable (continuous d.1)
      ((continuous_placeIn _ _ _).comp (by fun_prop)) inside (u_le d.1)
  have constant : u d.1 (g.centerOf o t) = ∫ _ : Fin 3 → I, u d.1 (g.centerOf o t) := by simp
  rw [mean, constant, ← integral_sub integrable (integrable_const _)]
  exact Cube.abs_integral_le (inside.mono fun θ θ_mem => near _ θ_mem)

/-- **The mean square over the fluid sites**, by volume. -/
noncomputable def meanSquare (g : FluidGrid ℝ) : SiteNorm g.FluidSite :=
  .meanSquare _ (∏ axis, g.h axis).toNNReal

/-- **The error on the sides of the sites** in the mean square, for the error on the faces, and a
flow that changes by at most `ω` over a site. -/
theorem size_sideVelocity_sub_le {u : Fin 3 → ℝ³ → ℝ} {U : g.shape.Face → ℝ} {ω : ℝ}
    (h_pos : ∀ axis, 0 < g.h axis) (ω_nonneg : 0 ≤ ω)
    (near : ∀ (t : g.FluidSite) (d : Direction),
      |g.faceMean o u (g.sideFace t d) - u d.1 (g.centerOf o t)| ≤ ω) :
    g.meanSquare.size (fun t =>
      ∑ d, |g.sideVelocity U t d - Difference.sign d * u d.1 (g.centerOf o t)|) ≤
        √(12 * ((∏ axis, g.h axis) * ∑ x, (U x - g.faceMean o u x) ^ 2)) +
          6 * ω * g.meanSquare.size 1 := by
  have volume_nonneg : 0 ≤ ∏ axis, g.h axis := Finset.prod_nonneg fun a _ => (h_pos a).le
  let e (x : g.shape.Face) : ℝ := U x - g.faceMean o u x
  have sign_abs (d : Direction) : |Difference.sign d| = 1 := by
    rcases d with ⟨axis, _ | _⟩ <;> simp [Difference.sign]
  have six : ((Finset.univ : Finset Direction).card : ℝ) = 6 := by
    simp [Direction, Fintype.card_prod]
  refine (g.meanSquare.size_le (g := fun t => ∑ d, |e (g.sideFace t d)|) zero_le_one
    (by positivity : 0 ≤ 6 * ω) fun t => ?_).trans ?_
  · rw [one_mul, abs_of_nonneg (Finset.sum_nonneg fun d _ => abs_nonneg _),
      abs_of_nonneg (Finset.sum_nonneg fun d _ => abs_nonneg _)]
    have total : ∑ d : Direction, (|e (g.sideFace t d)| + ω) =
        ∑ d, |e (g.sideFace t d)| + 6 * ω := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, six]
    rw [← total]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [sideVelocity, ← mul_sub, abs_mul, sign_abs, one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add_right (near t d) _)
  · rw [one_mul]
    refine add_le_add_left ?_ _
    rw [meanSquare, SiteNorm.size_meanSquare, Real.coe_toNNReal _ volume_nonneg]
    refine Real.sqrt_le_sqrt ?_
    have squares : ∑ t : g.FluidSite, (∑ d, |e (g.sideFace t d)|) ^ 2 ≤ 12 * ∑ x, e x ^ 2 := by
      have each (t : g.FluidSite) :
          (∑ d, |e (g.sideFace t d)|) ^ 2 ≤ 6 * ∑ d, e (g.sideFace t d) ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun d => |e (g.sideFace t d)|)
        rw [six] at this
        simpa only [sq_abs] using this
      refine (Finset.sum_le_sum fun t _ => each t).trans ?_
      rw [← Finset.mul_sum]
      have := sum_sideFace_le (g := g) (f := fun x => e x ^ 2) fun x => sq_nonneg _
      linarith
    have := mul_le_mul_of_nonneg_left squares volume_nonneg
    linarith

/-- **The solved flow is near the exact one on the sides of the sites.** For every `ε` there is a
`d` such that on any grid with a spacing of at most `d` the velocities of a solve, with errors of at
most `e` in its drag, its force, and its balance, are within `ε + F e` of those of the flow at the
centers of the sites, in the mean square. One `d` serves for the flow at any time from zero to
`T`. -/
theorem exists_sideVelocity_near {flow : ℝ → SmoothFlow K} {T : ℝ}
    (continuous : SmoothFlow.IsContinuous flow T) (compact : IsCompact K) {H V R : ℝ}
    (H_pos : 0 < H) (V_nonneg : 0 ≤ V) (R_nonneg : 0 ≤ R) :
    ∃ F ≥ 0, ∀ ε > 0, ∃ d > 0, ∀ t ∈ Icc 0 T, ∀ {g : FluidGrid ℝ} {o : ℝ³} {e : ℝ}
      {drag held : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ}
      {U : g.shape.Face → ℝ} {P : g.shape.Sites → ℝ}, 0 ≤ e →
        g.IsSolve o (flow t) drag held pushes H V d e U P → g.meanSquare.size 1 ≤ R →
          g.meanSquare.size (fun i => ∑ a, |g.sideVelocity U i a -
            Difference.sign a * (flow t).u a.1 (g.centerOf o i)|) ≤ ε + F * e := by
  have whole : IsCompact (Icc 0 T ×ˢ K) := isCompact_Icc.prod compact
  obtain ⟨B₀, B₀_nonneg, u_le⟩ := exists_forall_abs_le whole continuous.u
  obtain ⟨F, F_nonneg, solved⟩ := converges continuous compact H_pos V_nonneg
  refine ⟨√(12 * F), Real.sqrt_nonneg _, fun ε ε_pos => ?_⟩
  obtain ⟨d₁, d₁_pos, close⟩ := solved ((ε / 2) ^ 2 / 12) (by positivity)
  let ω : ℝ := ε / (12 * (R + 1))
  have ω_pos : 0 < ω := by positivity
  obtain ⟨d₂, d₂_pos, u_near⟩ := exists_forall_abs_sub_le whole continuous.u ω_pos
  refine ⟨min d₁ d₂, by positivity, fun t t_mem {g o e drag held pushes U P} e_nonneg solve
    one_le => ?_⟩
  have near (i : g.FluidSite) (a : Direction) :
      |g.faceMean o (flow t).u (g.sideFace i a) - (flow t).u a.1 (g.centerOf o i)| ≤ ω := by
    have center : g.centerOf o i ∈ K := by
      simpa [centerOf] using solve.fits.core i i.2 a.1 (middle a.1)
    refine abs_faceMean_sub_le (flow t).measurable solve.fits.toMeets (flow t).continuous_u
      (fun axis y y_mem => u_le axis (t, y) ⟨t_mem, y_mem⟩) i a fun θ θ_mem => ?_
    refine u_near a.1 (t, placeIn g.h o (Lattice.coordinate i.1) θ) ⟨t_mem, θ_mem⟩
      (t, g.centerOf o i) ⟨t_mem, center⟩ (dist_prod_same_left.trans_le ?_)
    exact (dist_placeIn_le solve.h_pos o _ _ _).trans (solve.h_le.trans (min_le_right _ _))
  have error := close t t_mem e_nonneg { solve with
    h_le := solve.h_le.trans (min_le_left _ _)
    layer_le := solve.layer_le.trans (min_le_left _ _) }
  refine (size_sideVelocity_sub_le solve.h_pos ω_pos.le near).trans ?_
  have root : √(12 * ((∏ axis, g.h axis) * ∑ x, (U x - g.faceMean o (flow t).u x) ^ 2)) ≤
      ε / 2 + √(12 * F) * e := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have square := Real.sq_sqrt (by positivity : 0 ≤ 12 * F)
    have cross : 0 ≤ ε / 2 * (√(12 * F) * e) := by positivity
    calc _ ≤ 12 * ((ε / 2) ^ 2 / 12 + F * e ^ 2) := by gcongr
      _ = (ε / 2) ^ 2 + √(12 * F) ^ 2 * e ^ 2 := by
        rw [square]
        ring
      _ ≤ _ := by linarith
  have small : 6 * ω * g.meanSquare.size 1 ≤ ε / 2 := by
    calc _ ≤ 6 * ω * (R + 1) := by gcongr; linarith
      _ = ε / 2 := by
        simp only [ω]
        field_simp
        norm_num
  linarith

end MicroSimulator.FluidGrid
