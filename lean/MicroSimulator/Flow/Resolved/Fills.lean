module

public import MicroSimulator.Device.Fields /- IsTestVelocity -/
public import MicroSimulator.Flow.Resolved.Tiles /- tile, sideOf -/
public import MicroSimulator.Flow.Stokes.Blend /- IsTestFamily, exists_near_wall -/

/-!
# A grid that fills a device

A solver computes on a grid of boxes, and the model is posed on a device. `FluidGrid.Fills` says
when the two agree: the boxes of the fluid sites lie in the device and fill it but for places near a
wall, the open faces at the edge of the grid lie in the ports, and those that carry no flow are near
a wall. Nothing is asked of the number of sites, so a grid may have one layer of them.

Near means within two spacings, `IsNearWall`. So a round wall may be followed by stairs, and what
the stairs leave out is a thin layer along the wall. A test velocity vanishes within some distance
of the walls, so on every fine grid it is still where the grid and the device differ,
`exists_isStillBeside`.

Such a velocity is told to the grid by its means over the faces.
What these carry out of a site is the integral of the divergence over the site,
`Fills.D_mulVec_faceMean_apply`, so the means of a test velocity have no divergence,
`Fills.D_mulVec_faceMean`.
-/

@[expose] public section

open MeasureTheory Set Matrix Filter Topology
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

/-- **A place is near a wall**, within two spacings. -/
def IsNearWall (g : FluidGrid ℝ) (device : Device σ) (x : ℝ³) : Prop :=
  ∃ w ∈ closure device.wall, dist x w ≤ 2 * ∑ axis, g.h axis

/-- **A grid fills a device** up to its walls: its fluid sites lie in the device and cover it but
for places near a wall, its open faces at the edge of the grid lie in the ports, and its closed
faces are near a wall. -/
structure Fills (g : FluidGrid ℝ) (o : ℝ³) (device : Device σ) (P : σ → ℝ)
    (held : g.shape.Face → ℝ) : Prop where
  /-- no solid stands beside a face that carries flow -/
  clear : ∀ x, g.carries x → g.isClear x
  /-- the fluid sites lie in the device -/
  inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω
  /-- they cover it up to its walls -/
  covers : ∀ x ∈ device.Ω, (∃ t, g.fluid t ∧ x ∈ closure (g.tile o t)) ∨ g.IsNearWall device x
  /-- a closed side of a fluid site is near a wall -/
  closed : ∀ t d, g.fluid t → g.carries (g.sideOf t d) = false →
    ∀ θ, g.IsNearWall device (g.onFace o (g.sideOf t d) θ)
  /-- an open face with no site beyond it lies in a port, whose pressure is held there -/
  port : ∀ x (up : Bool), g.carries x →
    (if up then g.shape.upperSite x.1 x.2 else g.shape.lowerSite x.1 x.2) = none →
      ∃ i, held x = P i ∧ ∀ θ, g.onFace o x θ ∈ device.port i

/-- **Few places of a device are near its walls** on a fine grid, by volume. -/
theorem exists_volume_near_wall_le (bounded : Bornology.IsBounded device.Ω) {d : ℝ}
    (d_pos : 0 < d) : ∃ δ > 0, ∀ g : FluidGrid ℝ, ∑ a, g.h a ≤ δ →
      volume.real (device.Ω ∩ {x | g.IsNearWall device x}) ≤ d := by
  have finite : IsFiniteMeasure (volume.restrict device.Ω) :=
    ⟨by simpa using bounded.measure_lt_top⟩
  have outside : closure device.wall ⊆ device.Ωᶜ := by
    refine (closure_minimal sdiff_subset isClosed_frontier).trans fun x x_mem inside => ?_
    exact x_mem.2 (device.open_Ω.interior_eq.symm ▸ inside)
  have none : volume.restrict device.Ω (closure device.wall) = 0 := by
    rw [Measure.restrict_apply isClosed_closure.measurableSet,
      (disjoint_compl_left.mono_left outside).inter_eq, measure_empty]
  have falls := tendsto_measure_cthickening_of_isClosed (μ := volume.restrict device.Ω)
    ⟨1, one_pos, measure_ne_top _ _⟩ (isClosed_closure (s := device.wall))
  rw [none] at falls
  obtain ⟨r, less, r_pos⟩ := ((falls.mono_left nhdsWithin_le_nhds).eventually_lt_const
    (ENNReal.ofReal_pos.mpr d_pos) |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  replace r_pos : 0 < r := r_pos
  refine ⟨r / 2, by positivity, fun g h_le => ENNReal.toReal_le_of_le_ofReal d_pos.le ?_⟩
  rw [inter_comm]
  refine ((Measure.le_restrict_apply _ _).trans (measure_mono ?_)).trans less.le
  rintro x ⟨w, w_mem, near⟩
  exact Metric.mem_cthickening_of_dist_le x w r _ w_mem (by linarith)

/-- **A velocity is still beside the walls** of a grid: it is zero at each place near one, and so
is its derivative. -/
def IsStillBeside (g : FluidGrid ℝ) (device : Device σ) (φ : ℝ³ → ℝ³) : Prop :=
  ∀ x, g.IsNearWall device x → φ x = 0 ∧ fderiv ℝ φ x = 0

/-- **The test velocities of a family are still beside the walls of every fine grid.** -/
theorem _root_.MicroSimulator.Device.IsTestFamily.exists_isStillBeside {Φ : Set (ℝ³ → ℝ³)}
    (family : device.IsTestFamily Φ) :
    ∃ δ > 0, ∀ φ ∈ Φ, ∀ g : FluidGrid ℝ, ∑ a, g.h a ≤ δ → g.IsStillBeside device φ := by
  obtain ⟨ρ, ρ_pos, still⟩ := family.still
  exact ⟨ρ / 3, by positivity, fun φ φ_mem g h_le x ⟨w, w_mem, near⟩ =>
    still φ φ_mem w w_mem x (by linarith)⟩

/-- **Finitely many smooth fields that vanish near the walls** are still beside the walls of all
fine grids. -/
theorem exists_isStillBeside {J : Type*} [Finite J] {w : J → ℝ³ → ℝ³}
    (compact : ∀ j, HasCompactSupport (w j))
    (apart : ∀ j, Disjoint (tsupport (w j)) (closure device.wall)) :
    ∃ δ > 0, ∀ g : FluidGrid ℝ, ∑ a, g.h a ≤ δ → ∀ j, g.IsStillBeside device (w j) := by
  choose δ δ_pos far using fun j => (apart j).exists_thickenings (compact j) isClosed_closure
  have all : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, r ≤ δ j := eventually_all.mpr fun j =>
    (eventually_le_nhds (δ_pos j)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, r_le, r_pos⟩ := (all.and self_mem_nhdsWithin).exists
  replace r_pos : 0 < r := r_pos
  refine ⟨r / 3, by positivity, fun g h_le j x ⟨w', w'_mem, near⟩ => ?_⟩
  have outside : x ∉ tsupport (w j) := fun x_mem =>
    disjoint_left.mp (far j) (Metric.self_subset_thickening (δ_pos j) _ x_mem)
      (Metric.mem_thickening_iff.mpr ⟨w', w'_mem, by linarith [r_le j]⟩)
  have still : w j =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp outside
  exact ⟨still.eq_of_nhds, by rw [still.fderiv_eq, fderiv_fun_const, Pi.zero_apply]⟩

namespace IsStillBeside

variable {φ : ℝ³ → ℝ³} (still : g.IsStillBeside device φ)
include still

/-- Its product with a smooth field is still beside them too. -/
theorem smul {χ : ℝ³ → ℝ} (smooth_χ : Differentiable ℝ χ) (smooth_φ : Differentiable ℝ φ) :
    g.IsStillBeside device fun x => χ x • φ x := by
  intro x near
  obtain ⟨value, slope⟩ := still x near
  refine ⟨by simp [value], ?_⟩
  rw [fderiv_fun_smul (smooth_χ x) (smooth_φ x), value, slope]
  ext
  simp

/-- It has no divergence there. -/
theorem div_eq_zero {x : ℝ³} (near : g.IsNearWall device x) : div φ x = 0 := by
  simp [div, (still x near).2]

end IsStillBeside

namespace Fills

variable (fills : g.Fills o device P held)
include fills

/-- The places of a fluid site lie in the device or in its boundary. -/
theorem placeIn_mem (h_pos : ∀ a, 0 < g.h a) {t : g.shape.Sites} (fluid : g.fluid t)
    (θ : Fin 3 → I) : placeIn g.h o (Lattice.coordinate t) θ ∈ closure device.Ω :=
  closure_mono (fills.inside t fluid) (placeIn_mem_closure_tile h_pos t θ)

/-- **A velocity that is still beside the walls meets the grid**: it crosses no closed face. -/
theorem meets (h_pos : ∀ a, 0 < g.h a) {φ : ℝ³ → ℝ³}
    (still : g.IsStillBeside device φ) :
    g.Meets o (closure device.Ω) fun a x => φ x a :=
  {
    inside := fun _ fluid _ => .of_forall fun _ _ => fills.placeIn_mem h_pos fluid _
    below := fun t a fluid idle => .of_forall fun θ =>
      congrArg (fun v : ℝ³ => v a) (still _ (fills.closed t (a, false) fluid idle θ)).1
    above := fun t a fluid idle => .of_forall fun θ =>
      congrArg (fun v : ℝ³ => v a) (still _ (fills.closed t (a, true) fluid idle θ)).1 }

/-- **The divergence of the means over the faces** of a fluid site is the mean of the divergence
over the site, for a smooth velocity that is still beside the walls. -/
theorem D_mulVec_faceMean_apply (h_pos : ∀ a, 0 < g.h a) {φ : ℝ³ → ℝ³} (smooth : ContDiff ℝ 1 φ)
    (compact : HasCompactSupport φ) (still : g.IsStillBeside device φ)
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
theorem D_mulVec_faceMean (h_pos : ∀ a, 0 < g.h a) {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ)
    (still : g.IsStillBeside device φ) : g.D *ᵥ g.faceMean o (fun a x => φ x a) = 0 := by
  have smooth : ContDiff ℝ 1 φ := test.smooth.of_le (by simp)
  funext t
  by_cases fluid : g.fluid t
  · rw [fills.D_mulVec_faceMean_apply h_pos smooth test.compact still fluid]
    -- there is none in the device, and so none on its boundary
    have slope_continuous : Continuous (velocityGradient φ) := continuous_velocityGradient smooth
    have none : Continuous fun x => ∑ a, velocityGradient φ x a a := by fun_prop
    exact integral_eq_zero_of_ae (.of_forall fun θ => closure_minimal (s := device.Ω)
      (t := {x | ∑ a, velocityGradient φ x a a = 0}) (fun y y_mem => test.incompressible y y_mem)
        (isClosed_eq none continuous_const) (fills.placeIn_mem h_pos fluid θ))
  · change ∑ x, g.D t x * _ = 0
    exact Finset.sum_eq_zero fun x _ => by simp [D, fluid]

/-- **Almost every place of the device is in a fluid site or near a wall.** -/
theorem ae_mem_tile_or_near : ∀ᵐ x ∂volume.restrict device.Ω,
    (∃ t, g.fluid t ∧ x ∈ g.tile o t) ∨ g.IsNearWall device x := by
  have edges : ∀ᵐ x : ℝ³, ∀ t : g.shape.Sites, x ∉ frontier (g.tile o t) :=
    ae_all_iff.mpr fun t => measure_eq_zero_iff_ae_notMem.mp volume_frontier_boxRegion
  filter_upwards [ae_restrict_of_ae edges, ae_restrict_mem device.open_Ω.measurableSet]
    with x off x_mem
  refine (fills.covers x x_mem).imp_left fun ⟨t, fluid, near⟩ => ⟨t, fluid, ?_⟩
  by_contra out
  refine off t ⟨near, fun inside => out (interior_subset inside)⟩

/-- **What is nothing near the walls is spread over the fluid sites.** -/
theorem setIntegral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ³ → E}
    (still : ∀ x, g.IsNearWall device x → f x = 0) :
    ∫ x in device.Ω, f x = ∫ x in ⋃ t ∈ Finset.univ.filter (g.fluid ·), g.tile o t, f x := by
  have within : ⋃ t ∈ Finset.univ.filter (g.fluid ·), g.tile o t ⊆ device.Ω :=
    iUnion₂_subset fun t t_mem => fills.inside t (Finset.mem_filter.mp t_mem).2
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero device.open_Ω.measurableSet.nullMeasurableSet
    within ?_
  filter_upwards [(ae_restrict_iff' device.open_Ω.measurableSet).mp fills.ae_mem_tile_or_near]
    with x either x_mem
  refine still x ((either x_mem.1).resolve_left fun ⟨t, fluid, there⟩ => x_mem.2 ?_)
  exact mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, fluid⟩, there⟩

end Fills

end FluidGrid

end MicroSimulator
