module

public import MicroSimulator.Device.Fields /- IsTestVelocity -/
public import MicroSimulator.Flow.Resolved.Tiles /- tile, sideOf -/
public import MicroSimulator.Flow.Stokes.Smoothed /- IsTestVelocity.eq_zero -/

/-!
# A grid that fills a device

A solver computes on a grid of boxes, and the model is posed on a device. `FluidGrid.Fills` says
when the two agree: the boxes of the fluid sites fill the device, the faces between a fluid site and
none lie in the ports, and those that carry no flow lie on the walls. Nothing is asked of the number
of sites, so a grid may have one layer of them.

A smooth velocity that is nothing at the walls is told to such a grid by its means over the faces.
What these carry out of a site is the integral of the divergence over the site,
`Fills.D_mulVec_faceMean_apply`, so the means of a test velocity have no divergence,
`Fills.D_mulVec_faceMean`.
-/

@[expose] public section

open MeasureTheory Set Matrix
open scoped ContDiff

/-- The unit interval. -/
local notation "I" => unitInterval

namespace MicroSimulator

/-- **A coordinate of the unit cube is one half in the mean.** -/
theorem Cube.integral_coordinate (b : Fin 3) : ∫ θ : Fin 3 → I, (θ b : ℝ) = 1 / 2 := by
  have half : ∫ s : I, (s : ℝ) = 1 / 2 := by
    have := Cube.integral_deriv_eq_sub (f := fun s => s ^ 2 / 2) (f' := fun s => s)
      (fun s _ => by simpa using ((hasDerivWithinAt_id s (Icc 0 1)).fun_pow 2).div_const 2)
      continuousOn_id
    rw [this]
    norm_num
  have integrable : Integrable fun θ : Fin 3 → I => (θ b : ℝ) :=
    .of_bound (continuous_subtype_val.comp (continuous_apply b)).aestronglyMeasurable 1
      (.of_forall fun θ => by
      rw [Real.norm_of_nonneg (θ b).2.1]
      exact (θ b).2.2)
  rw [← Cube.integral_integral_update b integrable]
  simp [half]

namespace FluidGrid

variable {σ : Type*} {device : Device σ} {P : σ → ℝ} {g : FluidGrid ℝ} {o : ℝ³}
  {held : g.shape.Face → ℝ}

/-- **A face beyond which there is no other has no site there.** -/
theorem side_eq_none {x : g.shape.Face} {up : Bool} (none : Shape.step x (x.1, up) = none) :
    (if up then g.shape.upperSite x.1 x.2 else g.shape.lowerSite x.1 x.2) = Option.none := by
  obtain ⟨a, i⟩ := x
  simp only [Shape.step, Option.map_eq_none_iff] at none
  have last : if up then ¬Lattice.coordinate i a < g.shape.dim a else
      ¬0 < Lattice.coordinate i a := by
    cases up <;> fin_cases a <;> simp only [Lattice.shift, Option.map_eq_none_iff, finShift]
      at none <;> split_ifs at none <;> simp_all [Lattice.coordinate, Shape.faceDim, Shape.dim]
  cases up
  · exact ite_eq_right last
  · exact ite_eq_right last

/-- **A grid fills a device**: its fluid sites lie in the device and cover it, its open faces at the
edge of the grid lie in the ports, and its closed faces lie on the walls. -/
structure Fills (g : FluidGrid ℝ) (o : ℝ³) (device : Device σ) (P : σ → ℝ)
    (held : g.shape.Face → ℝ) : Prop where
  /-- no solid stands beside a face that carries flow -/
  clear : ∀ x, g.carries x → g.isClear x
  /-- the fluid sites lie in the device -/
  inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω
  /-- they cover it -/
  covers : ∀ x ∈ device.Ω, ∃ t, g.fluid t ∧ x ∈ closure (g.tile o t)
  /-- a closed side of a fluid site is a wall -/
  closed : ∀ t d, g.fluid t → g.carries (g.sideOf t d) = false →
    ∀ θ, g.onFace o (g.sideOf t d) θ ∈ closure device.wall
  /-- an open face with no site beyond it lies in a port, whose pressure is held there -/
  port : ∀ x (up : Bool), g.carries x →
    (if up then g.shape.upperSite x.1 x.2 else g.shape.lowerSite x.1 x.2) = none →
      ∃ i, held x = P i ∧ ∀ θ, g.onFace o x θ ∈ device.port i

namespace Fills

variable (fills : g.Fills o device P held)
include fills

/-- The places of a fluid site lie in the device or in its boundary. -/
theorem placeIn_mem (h_pos : ∀ a, 0 < g.h a) {t : g.shape.Sites} (fluid : g.fluid t)
    (θ : Fin 3 → I) : placeIn g.h o (Lattice.coordinate t) θ ∈ closure device.Ω :=
  closure_mono (fills.inside t fluid) (placeIn_mem_closure_tile h_pos t θ)

/-- **A velocity that is nothing at the walls meets the grid**: it crosses no closed face. -/
theorem meets (h_pos : ∀ a, 0 < g.h a) {φ : ℝ³ → ℝ³}
    (still : ∀ x ∈ closure device.wall, φ x = 0) :
    g.Meets o (closure device.Ω) fun a x => φ x a :=
  {
    inside := fun _ fluid _ => .of_forall fun _ _ => fills.placeIn_mem h_pos fluid _
    below := fun t a fluid idle => .of_forall fun θ =>
      congrArg (fun v : ℝ³ => v a) (still _ (fills.closed t (a, false) fluid idle θ))
    above := fun t a fluid idle => .of_forall fun θ =>
      congrArg (fun v : ℝ³ => v a) (still _ (fills.closed t (a, true) fluid idle θ)) }

/-- **The divergence of the means over the faces** of a fluid site is the mean of the divergence
over the site, for a smooth velocity that is nothing at the walls. -/
theorem D_mulVec_faceMean_apply (h_pos : ∀ a, 0 < g.h a) {φ : ℝ³ → ℝ³} (smooth : ContDiff ℝ 1 φ)
    (compact : HasCompactSupport φ) (still : ∀ x ∈ closure device.wall, φ x = 0)
    {t : g.shape.Sites} (fluid : g.fluid t) : (g.D *ᵥ g.faceMean o fun a x => φ x a) t =
      ∫ θ, div φ (placeIn g.h o (Lattice.coordinate t) θ) := by
  have φ_continuous : Continuous φ := smooth.continuous
  have slope_continuous : Continuous (velocityGradient φ) := continuous_velocityGradient smooth
  obtain ⟨A₀, le₀⟩ := compact.exists_bound_of_continuous smooth.continuous
  obtain ⟨A₁, le₁⟩ := (hasCompactSupport_velocityGradient compact).exists_bound_of_continuous
    slope_continuous
  refine FluidGrid.D_mulVec_faceMean_apply (slope := fun a x => velocityGradient φ x a a) (A₀ := A₀)
    (A₁ := A₁) isClosed_closure.measurableSet h_pos (fills.meets h_pos still)
    (fun a x _ => ?_) (fun a => by fun_prop) (fun a => by fun_prop)
    (fun a x _ => (PiLp.norm_apply_le (φ x) a).trans (le₀ x))
    (fun a x _ => (PiLp.norm_apply_le (velocityGradient φ x a) a).trans
      ((PiLp.norm_apply_le (velocityGradient φ x) a).trans (le₁ x))) fluid
  have line : HasDerivAt (fun r : ℝ => x + r • unitAxis a) (unitAxis a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitAxis a)).const_add x
  have outer : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • unitAxis a) := by
    simpa using (smooth.differentiable one_ne_zero x).hasFDerivAt
  have whole := outer.comp_hasDerivAt (0 : ℝ) line
  exact ((EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    whole).hasDerivWithinAt

/-- **The means of a test velocity over the faces have no divergence on the grid.** -/
theorem D_mulVec_faceMean (h_pos : ∀ a, 0 < g.h a) {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ) :
    g.D *ᵥ g.faceMean o (fun a x => φ x a) = 0 := by
  have smooth : ContDiff ℝ 1 φ := test.smooth.of_le (by simp)
  funext t
  by_cases fluid : g.fluid t
  · rw [fills.D_mulVec_faceMean_apply h_pos smooth test.compact (fun _ => test.eq_zero) fluid]
    -- there is none in the device, and so none on its boundary
    have slope_continuous : Continuous (velocityGradient φ) := continuous_velocityGradient smooth
    have none : Continuous fun x => ∑ a, velocityGradient φ x a a := by fun_prop
    exact integral_eq_zero_of_ae (.of_forall fun θ => closure_minimal (s := device.Ω)
      (t := {x | ∑ a, velocityGradient φ x a a = 0}) (fun y y_mem => test.incompressible y y_mem)
        (isClosed_eq none continuous_const) (fills.placeIn_mem h_pos fluid θ))
  · change ∑ x, g.D t x * _ = 0
    exact Finset.sum_eq_zero fun x _ => by simp [D, fluid]

/-- **The fluid sites make up the device**, up to their edges. -/
theorem iUnion_tile_ae_eq : (⋃ t ∈ Finset.univ.filter (g.fluid ·), g.tile o t : Set ℝ³) =ᵐ[volume]
    device.Ω := by
  refine Filter.EventuallyLE.antisymm (Filter.Eventually.of_forall
    (iUnion₂_subset fun t t_mem => fills.inside t (Finset.mem_filter.mp t_mem).2)) ?_
  have edges : (⋃ t ∈ Finset.univ.filter (g.fluid ·), closure (g.tile o t) : Set ℝ³) =ᵐ[volume]
      ⋃ t ∈ Finset.univ.filter (g.fluid ·), g.tile o t :=
    Filter.EventuallyEqSet.countable_bUnion (Finset.countable_toSet _) fun t _ =>
      closure_ae_eq_of_null_frontier volume_frontier_boxRegion
  refine Filter.EventuallyLE.trans (.of_forall fun x x_mem => ?_) edges.le
  obtain ⟨t, fluid, near⟩ := fills.covers x x_mem
  exact mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, fluid⟩, near⟩

end Fills

end FluidGrid

end MicroSimulator
