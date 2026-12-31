module

public import MicroSimulator.Flow.Resolved.Tiles /- sum_faces_le -/
public import Mathlib.Analysis.Convex.Integral /- ConvexOn.map_set_average_le -/
public import Mathlib.MeasureTheory.Function.L2Space /- MemLp.integrable_sq -/

/-!
# Means over the sites of a grid

A concentration of the model that is only square-integrable has no value at a site. The mean over
the box that the site fills, `FluidGrid.siteMean`, exists for every such field. By volume, the sum
of the squares of the means is at most the integral of the square, `sum_siteMean_sq_le`, however
rough the field is. The mean of a continuous field is near its value at each place of the site,
`abs_siteMean_sub_le`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.FluidGrid

variable {g : FluidGrid ℝ} {o : ℝ³} {Ω : Set ℝ³} {f f' : ℝ³ → ℝ}

/-- **The mean over a site.** -/
noncomputable def siteMean (g : FluidGrid ℝ) (o : ℝ³) (f : ℝ³ → ℝ) (t : g.shape.Sites) : ℝ :=
  ⨍ x in g.tile o t, f x

/-- The volume of a site is a positive number. -/
private theorem volume_tile_ne (h_pos : ∀ axis, 0 < g.h axis) (t : g.shape.Sites) :
    volume (g.tile o t) ≠ 0 ∧ volume (g.tile o t) ≠ ⊤ := by
  have positive : 0 < volume.real (g.tile o t) := by
    rw [volume_tile h_pos]
    exact Finset.prod_pos fun a _ => h_pos a
  exact ENNReal.toReal_ne_zero.mp positive.ne'

/-- The mean by the coordinates of the site. -/
theorem siteMean_eq (h_pos : ∀ axis, 0 < g.h axis) (t : g.shape.Sites) (continuous : Continuous f) :
    g.siteMean o f t = ∫ θ, f (placeIn g.h o (Lattice.coordinate t) θ) := by
  have V_pos : 0 < ∏ axis, g.h axis := Finset.prod_pos fun a _ => h_pos a
  rw [siteMean, setAverage_eq, volume_tile h_pos, ← prod_mul_integral_placeIn h_pos t continuous,
    smul_eq_mul, inv_mul_cancel_left₀ V_pos.ne']

/-- **The mean of a field that hardly changes over a site** is near its value there. -/
theorem abs_siteMean_sub_le (h_pos : ∀ axis, 0 < g.h axis) {t : g.shape.Sites}
    (continuous : Continuous f) {ω y : ℝ} (near : ∀ x ∈ closure (g.tile o t), |f x - y| ≤ ω) :
    |g.siteMean o f t - y| ≤ ω := by
  have path : Continuous fun θ => f (placeIn g.h o (Lattice.coordinate t) θ) :=
    continuous.comp (continuous_placeIn _ _ _)
  have same : g.siteMean o f t - y = ∫ θ, f (placeIn g.h o (Lattice.coordinate t) θ) - y := by
    rw [siteMean_eq h_pos t continuous, integral_sub (path.integrable_of_hasCompactSupport
      (.of_compactSpace _)) (integrable_const _)]
    simp
  rw [same]
  exact Cube.abs_integral_le (.of_forall fun θ => near _ (placeIn_mem_closure_tile h_pos t θ))

/-- The square of a mean is at most the mean of the square. -/
private theorem prod_mul_siteMean_sq_le (h_pos : ∀ axis, 0 < g.h axis) (t : g.shape.Sites)
    (square : MemLp f 2 (volume.restrict (g.tile o t))) :
    (∏ axis, g.h axis) * g.siteMean o f t ^ 2 ≤ ∫ x in g.tile o t, f x ^ 2 := by
  have V_pos : 0 < ∏ axis, g.h axis := Finset.prod_pos fun a _ => h_pos a
  have finite := (volume_tile_ne (o := o) h_pos t).2
  have : IsFiniteMeasure (volume.restrict (g.tile o t)) := ⟨by simpa using finite.lt_top⟩
  have jensen := ConvexOn.map_set_average_le (even_two.convexOn_pow (𝕜 := ℝ))
    (continuous_pow 2).continuousOn isClosed_univ (volume_tile_ne h_pos t).1 finite
      (.of_forall fun _ => mem_univ _) (square.integrable one_le_two) square.integrable_sq
  refine (mul_le_mul_of_nonneg_left jensen V_pos.le).trans_eq ?_
  rw [setAverage_eq, volume_tile h_pos, smul_eq_mul]
  exact mul_inv_cancel_left₀ V_pos.ne' _

/-- **The squares of the means over the sites** are at most those of the field. -/
theorem sum_siteMean_sq_le (h_pos : ∀ axis, 0 < g.h axis)
    (inside : ∀ t, g.fluid t → g.tile o t ⊆ Ω) (square : MemLp f 2 (volume.restrict Ω)) :
    (∏ axis, g.h axis) * ∑ t : {t // g.fluid t}, g.siteMean o f t ^ 2 ≤ ∫ x in Ω, f x ^ 2 := by
  let F : Finset g.shape.Sites := Finset.univ.filter fun t => g.fluid t
  have within (t : g.shape.Sites) (t_mem : t ∈ F) : g.tile o t ⊆ Ω :=
    inside t (Finset.mem_filter.mp t_mem).2
  have same : ∑ t : {t // g.fluid t}, g.siteMean o f t ^ 2 = ∑ t ∈ F, g.siteMean o f t ^ 2 :=
    (Finset.sum_subtype F (by simp [F]) fun t => g.siteMean o f t ^ 2).symm
  rw [same, Finset.mul_sum]
  refine (Finset.sum_le_sum fun t t_mem => prod_mul_siteMean_sq_le h_pos t
    (square.mono_measure (Measure.restrict_mono (within t t_mem) le_rfl))).trans ?_
  rw [← integral_biUnion_finset F (s := g.tile o) (fun t _ => isOpen_boxRegion.measurableSet)
    (fun t _ t' _ other => disjoint_tile h_pos other)
    fun t t_mem => IntegrableOn.mono_set square.integrable_sq (within t t_mem)]
  exact setIntegral_mono_set square.integrable_sq (.of_forall fun x => sq_nonneg _)
    (.of_forall (iUnion₂_subset within))

/-- Means add. -/
theorem siteMean_add (t : g.shape.Sites) (integrable : IntegrableOn f (g.tile o t))
    (integrable' : IntegrableOn f' (g.tile o t)) :
    g.siteMean o (fun x => f x + f' x) t = g.siteMean o f t + g.siteMean o f' t := by
  simp only [siteMean, setAverage_eq, integral_add integrable integrable', smul_add]

/-- So do their multiples. -/
theorem siteMean_const_mul (a : ℝ) (t : g.shape.Sites) :
    g.siteMean o (fun x => a * f x) t = a * g.siteMean o f t := by
  simp only [siteMean, setAverage_eq, integral_const_mul, smul_eq_mul]
  ring

end MicroSimulator.FluidGrid
