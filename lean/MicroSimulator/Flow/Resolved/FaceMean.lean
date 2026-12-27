module

public import MicroSimulator.Flow.Resolved.Divergence /- D -/
public import MicroSimulator.Grid.Differences /- HasSlopeOn, along -/
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- interval integrals -/
public import Mathlib.MeasureTheory.Constructions.UnitInterval /- the volume of the unit interval -/
public import Mathlib.MeasureTheory.Integral.Pi /- means over a cube -/
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace /- measurable sets in space -/

/-!
# The means of a flow over the faces of a grid

What crosses a face is the mean of the velocity over it. For a flow that is not compressed, what
crosses the faces of a site adds up to nothing, by the divergence theorem. So the means of a smooth
flow over the faces of a grid satisfy the continuity equation of the grid with no error,
`D_mulVec_faceMean`, where the values at the centers of the faces satisfy it only nearly.

A place in a site has three coordinates between zero and one, which count from the lower corner of
the site, and `placeIn` gives the point there. A face is the part of a site on which the coordinate
along the axis of the face is zero or one. A mean over a face is therefore a mean over the unit cube
of coordinates, of which the one along the axis is not used.
-/

@[expose] public section

open MeasureTheory Set Matrix
open MicroSimulator.Lattice (Direction)
open scoped unitInterval

namespace MicroSimulator

/-! ### Means over the unit cube -/

namespace Cube

/-- **A bound at almost every place bounds the mean.** -/
theorem abs_integral_le {f : (Fin 3 → I) → ℝ} {B : ℝ} (le : ∀ᵐ θ, |f θ| ≤ B) :
    |∫ θ, f θ| ≤ B := by
  have bound := norm_integral_le_of_norm_le_const (μ := (volume : Measure (Fin 3 → I)))
    (f := f) (C := B) le
  simpa using bound

/-- **A mean is at most that of what bounds it.** -/
theorem abs_integral_le_integral {f B : (Fin 3 → I) → ℝ} (integrable : Integrable B)
    (le : ∀ᵐ θ, |f θ| ≤ B θ) : |∫ θ, f θ| ≤ ∫ θ, B θ :=
  norm_integral_le_of_norm_le (f := f) integrable le

/-- A function that is continuous on a region can be measured along a path that hardly leaves it. -/
theorem aestronglyMeasurable {K : Set ℝ³} (measurable : MeasurableSet K) {f : ℝ³ → ℝ}
    (continuous : ContinuousOn f K) {P : (Fin 3 → I) → ℝ³} (path : Continuous P)
    (inside : ∀ᵐ θ, P θ ∈ K) : AEStronglyMeasurable fun θ => f (P θ) := by
  have there : MeasurableSet (P ⁻¹' K) := path.measurable measurable
  have most : (volume : Measure (Fin 3 → I)).restrict (P ⁻¹' K) = volume :=
    Measure.restrict_eq_self_of_ae_mem inside
  rw [← most]
  exact (continuous.comp path.continuousOn fun _ θ_mem => θ_mem).aestronglyMeasurable there

/-- It can be integrated where it is bounded. -/
theorem integrable_of_le {K : Set ℝ³} (measurable : MeasurableSet K) {f : ℝ³ → ℝ}
    (continuous : ContinuousOn f K) {P : (Fin 3 → I) → ℝ³} (path : Continuous P)
    (inside : ∀ᵐ θ, P θ ∈ K) {B : ℝ} (le : ∀ x ∈ K, |f x| ≤ B) : Integrable fun θ => f (P θ) :=
  .of_bound (aestronglyMeasurable measurable continuous path inside) B
    (inside.mono fun _ θ_mem => le _ θ_mem)

/-- **The mean is unchanged** where one coordinate is drawn a second time. -/
theorem integral_integral_update (axis : Fin 3) {f : (Fin 3 → I) → ℝ} (integrable : Integrable f) :
    ∫ θ, ∫ s, f (Function.update θ axis s) = ∫ θ, f θ := by
  have drawn : MeasurePreserving (fun p : (Fin 3 → I) × I => Function.update p.1 axis p.2)
      (volume.prod volume) volume := by
    refine ⟨by fun_prop, ?_⟩
    refine (Measure.pi_eq fun s s_measurable => ?_).symm
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi s_measurable)]
    have box : (fun p : (Fin 3 → I) × I => Function.update p.1 axis p.2) ⁻¹' univ.pi s =
        (univ.pi (Function.update s axis univ)) ×ˢ s axis := by
      ext ⟨θ, r⟩
      simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_prod]
      constructor
      · intro all
        refine ⟨fun i => ?_, by simpa using all axis⟩
        by_cases same : i = axis
        · subst same
          simp
        · simpa [same] using all i
      · rintro ⟨others, last⟩ i
        by_cases same : i = axis
        · subst same
          simpa using last
        · simpa [same] using others i
    rw [box, Measure.prod_prod, volume_pi, Measure.pi_pi]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ axis),
      ← Finset.mul_prod_erase _ (fun i => volume (s i)) (Finset.mem_univ axis)]
    simp only [Function.update_self, measure_univ, one_mul]
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i i_mem => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase i_mem)]
  have whole := integral_map (μ := volume.prod volume) (f := f) drawn.measurable.aemeasurable
    (drawn.map_eq.symm ▸ integrable.aestronglyMeasurable)
  have moved : Integrable (fun p : (Fin 3 → I) × I => f (Function.update p.1 axis p.2))
      (volume.prod volume) := drawn.integrable_comp_of_integrable integrable
  rw [drawn.map_eq, integral_prod _ moved] at whole
  exact whole.symm

/-- **The fundamental theorem of calculus** on the unit interval. -/
theorem integral_deriv_eq_sub {f f' : ℝ → ℝ}
    (derivative : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc 0 1) s)
    (continuous : ContinuousOn f' (Icc 0 1)) : ∫ s : I, f' s = f 1 - f 0 := by
  have whole : ∫ s : I, f' s = ∫ s in (0 : ℝ)..1, f' s := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact integral_subtype_comap measurableSet_Icc f'
  rw [whole]
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (fun s s_mem => (derivative s s_mem).continuousWithinAt) (fun s s_mem => ?_)
    (continuous.intervalIntegrable_of_Icc zero_le_one)
  exact ((derivative s (Ioo_subset_Icc_self s_mem)).hasDerivAt
    (Icc_mem_nhds s_mem.1 s_mem.2)).hasDerivWithinAt

end Cube

/-! ### Places on the grid -/

/-- **The point at the coordinates** `θ` in the site `i`, on a grid of spacing `h` whose lower
corner is at `o`. -/
noncomputable def placeIn (h : Fin 3 → ℝ) (o : ℝ³) (i : Fin 3 → ℕ) (θ : Fin 3 → I) : ℝ³ :=
  o + WithLp.toLp 2 fun b => (i b + (θ b : ℝ)) * h b

/-- A place varies continuously with its coordinates. -/
theorem continuous_placeIn (h : Fin 3 → ℝ) (o : ℝ³) (i : Fin 3 → ℕ) :
    Continuous (placeIn h o i) := by
  unfold placeIn
  fun_prop

/-- **A coordinate moves the place along its axis.** -/
theorem placeIn_update (h : Fin 3 → ℝ) (o : ℝ³) (i : Fin 3 → ℕ) (θ : Fin 3 → I) (axis : Fin 3)
    (s : I) : placeIn h o i (Function.update θ axis s) =
      along (placeIn h o i (Function.update θ axis 0)) (axis, true) (s * h axis) := by
  ext b
  by_cases same : b = axis
  · subst same
    simp [placeIn, along, Difference.sign]
    ring
  · simp [placeIn, along, Difference.sign, same]

/-- **The last place of a site along an axis is the first of the next.** -/
theorem placeIn_update_one (h : Fin 3 → ℝ) (o : ℝ³) (i : Fin 3 → ℕ) (θ : Fin 3 → I)
    (axis : Fin 3) : placeIn h o i (Function.update θ axis 1) =
      placeIn h o (fun b => i b + if b = axis then 1 else 0) (Function.update θ axis 0) := by
  ext b
  by_cases same : b = axis
  · subst same
    simp [placeIn]
  · simp [placeIn, same]

namespace FluidGrid

variable (g : FluidGrid ℝ) (o : ℝ³)

/-- **A place on a face.** The coordinate along the axis of the face is not used. -/
noncomputable def onFace (x : g.shape.Face) (θ : Fin 3 → I) : ℝ³ :=
  placeIn g.h o (Lattice.coordinate x.2) (Function.update θ x.1 0)

/-- **The mean of a velocity over each face** that carries flow, of its component along the axis of
the face. -/
noncomputable def faceMean (u : Fin 3 → ℝ³ → ℝ) (x : g.shape.Face) : ℝ :=
  if g.carries x then ∫ θ, u x.1 (g.onFace o x θ) else 0

/-- **A flow meets the grid** in a region: the region holds the fluid sites, but perhaps their
edges, and nothing crosses their faces that carry no flow. -/
structure Meets (K : Set ℝ³) (u : Fin 3 → ℝ³ → ℝ) : Prop where
  /-- almost every line across a fluid site is in the region -/
  inside : ∀ t, g.fluid t → ∀ axis, ∀ᵐ θ, ∀ s,
    placeIn g.h o (Lattice.coordinate t) (Function.update θ axis s) ∈ K
  /-- nothing crosses a closed face below a fluid site -/
  below : ∀ t axis, g.fluid t → g.carries ⟨axis, g.shape.lowerFace axis t⟩ = false →
    ∀ᵐ θ, u axis (g.onFace o ⟨axis, g.shape.lowerFace axis t⟩ θ) = 0
  /-- nor one above it -/
  above : ∀ t axis, g.fluid t → g.carries ⟨axis, g.shape.upperFace axis t⟩ = false →
    ∀ᵐ θ, u axis (g.onFace o ⟨axis, g.shape.upperFace axis t⟩ θ) = 0

variable {g o}

/-- The place on the lower face of a site. -/
theorem onFace_lowerFace (axis : Fin 3) (t : g.shape.Sites) (θ : Fin 3 → I) :
    g.onFace o ⟨axis, g.shape.lowerFace axis t⟩ θ =
      placeIn g.h o (Lattice.coordinate t) (Function.update θ axis 0) := rfl

/-- The place on its upper face. -/
theorem onFace_upperFace (axis : Fin 3) (t : g.shape.Sites) (θ : Fin 3 → I) :
    g.onFace o ⟨axis, g.shape.upperFace axis t⟩ θ =
      placeIn g.h o (Lattice.coordinate t) (Function.update θ axis 1) := by
  rw [placeIn_update_one]
  unfold onFace
  congr 1
  funext b
  obtain ⟨a, c, e⟩ := t
  fin_cases b <;> simp [Shape.upperFace, Lattice.coordinate]

/-- **The divergence at a fluid site** is what its upper faces carry less what its lower faces
do. -/
theorem D_mulVec {v : g.shape.Face → ℝ} (idle : ∀ x, g.carries x = false → v x = 0)
    {t : g.shape.Sites} (fluid : g.fluid t) : (g.D *ᵥ v) t = ∑ axis,
      (v ⟨axis, g.shape.upperFace axis t⟩ - v ⟨axis, g.shape.lowerFace axis t⟩) / g.h axis := by
  change ∑ x, g.D t x * v x = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun axis _ => ?_
  have each (i : g.shape.Faces axis) : g.D t ⟨axis, i⟩ * v ⟨axis, i⟩ =
      (if i = g.shape.upperFace axis t then v ⟨axis, i⟩ / g.h axis else 0) -
        if i = g.shape.lowerFace axis t then v ⟨axis, i⟩ / g.h axis else 0 := by
    by_cases carries : g.carries ⟨axis, i⟩
    · simp only [D, fluid, carries, and_self, ↓reduceIte]
      split_ifs <;> ring
    · rw [idle _ (by simpa using carries)]
      simp
  simp only [each, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- **The divergence of the means over the faces** of a fluid site is the mean over the site of that
of the velocity, where nothing crosses the faces that carry no flow. The velocity and its slopes are
bounded. -/
theorem D_mulVec_faceMean_apply {K : Set ℝ³} {u slope : Fin 3 → ℝ³ → ℝ} {A₀ A₁ : ℝ}
    (measurable : MeasurableSet K) (h_pos : ∀ axis, 0 < g.h axis) (meets : g.Meets o K u)
    (derivative : ∀ axis, HasSlopeOn K axis (u axis) (slope axis))
    (continuous_u : ∀ axis, ContinuousOn (u axis) K)
    (continuous_slope : ∀ axis, ContinuousOn (slope axis) K)
    (u_le : ∀ axis, ∀ x ∈ K, |u axis x| ≤ A₀) (slope_le : ∀ axis, ∀ x ∈ K, |slope axis x| ≤ A₁)
    {t : g.shape.Sites} (fluid : g.fluid t) : (g.D *ᵥ g.faceMean o u) t =
      ∫ θ, ∑ axis, slope axis (placeIn g.h o (Lattice.coordinate t) θ) := by
  rw [D_mulVec (fun x idle => by simp [faceMean, idle]) fluid]
  let P (θ : Fin 3 → I) : ℝ³ := placeIn g.h o (Lattice.coordinate t) θ
  have continuous_P : Continuous P := continuous_placeIn _ _ _
  have inside : ∀ᵐ θ, P θ ∈ K := (meets.inside t fluid 0).mono fun θ all => by
    simpa using all (θ 0)
  have upper (axis : Fin 3) : g.faceMean o u ⟨axis, g.shape.upperFace axis t⟩ =
      ∫ θ, u axis (P (Function.update θ axis 1)) := by
    unfold faceMean
    simp only [onFace_upperFace]
    split_ifs with carries
    · rfl
    · have none := meets.above t axis fluid (by simpa using carries)
      simp only [onFace_upperFace] at none
      exact (integral_eq_zero_of_ae none).symm
  have lower (axis : Fin 3) : g.faceMean o u ⟨axis, g.shape.lowerFace axis t⟩ =
      ∫ θ, u axis (P (Function.update θ axis 0)) := by
    unfold faceMean
    simp only [onFace_lowerFace]
    split_ifs with carries
    · rfl
    · have none := meets.below t axis fluid (by simpa using carries)
      simp only [onFace_lowerFace] at none
      exact (integral_eq_zero_of_ae none).symm
  have integrable_at (axis : Fin 3) (s : I) :
      Integrable fun θ : Fin 3 → I => u axis (P (Function.update θ axis s)) :=
    Cube.integrable_of_le measurable (continuous_u axis)
      (P := fun θ => P (Function.update θ axis s)) (continuous_P.comp (by fun_prop))
      ((meets.inside t fluid axis).mono fun θ all => all s) (u_le axis)
  have integrable_slope (axis : Fin 3) : Integrable fun θ => slope axis (P θ) :=
    Cube.integrable_of_le measurable (continuous_slope axis) continuous_P inside (slope_le axis)
  have flux (axis : Fin 3) : (g.faceMean o u ⟨axis, g.shape.upperFace axis t⟩ -
      g.faceMean o u ⟨axis, g.shape.lowerFace axis t⟩) / g.h axis =
        ∫ θ, slope axis (P θ) := by
    rw [upper, lower, ← integral_sub (integrable_at axis 1) (integrable_at axis 0),
      ← integral_div, ← Cube.integral_integral_update axis (integrable_slope axis)]
    refine integral_congr_ae ((meets.inside t fluid axis).mono fun θ all => ?_)
    -- along one line the slope adds up to the difference
    let Q : ℝ³ := P (Function.update θ axis 0)
    have on_line (s : I) : P (Function.update θ axis s) = along Q (axis, true) (s * g.h axis) :=
      placeIn_update _ _ _ _ _ _
    have line_inside (r : ℝ) (r_mem : r ∈ Icc 0 (g.h axis)) : along Q (axis, true) r ∈ K := by
      have part : r / g.h axis ∈ I :=
        ⟨div_nonneg r_mem.1 (h_pos axis).le, (div_le_one (h_pos axis)).mpr r_mem.2⟩
      have there : P (Function.update θ axis ⟨_, part⟩) ∈ K := all _
      rwa [on_line, div_mul_cancel₀ _ (h_pos axis).ne'] at there
    have scaled (s : ℝ) (s_mem : s ∈ Icc (0 : ℝ) 1) : s * g.h axis ∈ Icc 0 (g.h axis) :=
      ⟨mul_nonneg s_mem.1 (h_pos axis).le, mul_le_of_le_one_left (h_pos axis).le s_mem.2⟩
    have derivative_line (s : ℝ) (s_mem : s ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun s => u axis (along Q (axis, true) (s * g.h axis)) / g.h axis)
          (slope axis (along Q (axis, true) (s * g.h axis))) (Icc 0 1) s := by
      have outer := (derivative axis).hasDerivWithinAt (d := (axis, true)) line_inside _
        (scaled s s_mem)
      have inner : HasDerivWithinAt (fun s : ℝ => s * g.h axis) (g.h axis) (Icc 0 1) s := by
        simpa using (hasDerivWithinAt_id s (Icc 0 1)).mul_const (g.h axis)
      refine ((outer.comp s inner scaled).div_const (g.h axis)).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ (h_pos axis).ne']
      simp [Difference.sign]
    have continuous_line : ContinuousOn
        (fun s : ℝ => slope axis (along Q (axis, true) (s * g.h axis))) (Icc 0 1) :=
      (continuous_slope axis).comp (by unfold along; fun_prop) fun s s_mem =>
        line_inside _ (scaled s s_mem)
    have total := Cube.integral_deriv_eq_sub derivative_line continuous_line
    change (u axis (P (Function.update θ axis 1)) - u axis (P (Function.update θ axis 0))) /
      g.h axis = ∫ s : I, slope axis (P (Function.update θ axis s))
    simp only [on_line]
    rw [total]
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
    ring
  simp only [flux]
  rw [← integral_finsetSum _ fun axis _ => integrable_slope axis]

/-- **The means of a flow over the faces have no divergence on the grid**, where the flow itself has
none. -/
theorem D_mulVec_faceMean {K : Set ℝ³} {u slope : Fin 3 → ℝ³ → ℝ} {A₀ A₁ : ℝ}
    (measurable : MeasurableSet K) (h_pos : ∀ axis, 0 < g.h axis) (meets : g.Meets o K u)
    (derivative : ∀ axis, HasSlopeOn K axis (u axis) (slope axis))
    (continuous_u : ∀ axis, ContinuousOn (u axis) K)
    (continuous_slope : ∀ axis, ContinuousOn (slope axis) K)
    (u_le : ∀ axis, ∀ x ∈ K, |u axis x| ≤ A₀) (slope_le : ∀ axis, ∀ x ∈ K, |slope axis x| ≤ A₁)
    (incompressible : ∀ x ∈ K, ∑ axis, slope axis x = 0) : g.D *ᵥ g.faceMean o u = 0 := by
  funext t
  by_cases fluid : g.fluid t
  · rw [D_mulVec_faceMean_apply measurable h_pos meets derivative continuous_u continuous_slope u_le
      slope_le fluid]
    exact integral_eq_zero_of_ae ((meets.inside t fluid 0).mono fun θ all =>
      incompressible _ (by simpa using all (θ 0)))
  · change ∑ x, g.D t x * _ = 0
    exact Finset.sum_eq_zero fun x _ => by simp [D, fluid]

end FluidGrid

end MicroSimulator
