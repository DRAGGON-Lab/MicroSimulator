module

public import MicroSimulator.Coupling.Exchange.SideVelocity /- FluidSite -/
public import MicroSimulator.Flow.Resolved.SiteMean /- siteMean -/

/-!
# The field that a grid holds

A run holds a number at each site. The field that has this number all over the site, and is zero
where there is no site, is `FluidGrid.spread`. A sum over the sites by volume is an integral of such
fields. So what a run makes and what the model makes are compared as two fields,
`sum_abs_sub_siteMean_le`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.FluidGrid

variable {g : FluidGrid ℝ} {o : ℝ³} {Ω : Set ℝ³} {f : ℝ³ → ℝ} {y y' : g.FluidSite → ℝ}

/-- **All places in the sites of a grid.** -/
def filled (g : FluidGrid ℝ) (o : ℝ³) : Set ℝ³ := ⋃ i : g.FluidSite, g.tile o i

/-- **The field that a grid holds**: at each place the number of the site around it. -/
noncomputable def spread (g : FluidGrid ℝ) (o : ℝ³) (y : g.FluidSite → ℝ) (x : ℝ³) : ℝ :=
  ∑ i : g.FluidSite, (g.tile o i).indicator (fun _ => y i) x

/-- A site is a set that can be measured. -/
private theorem measurableSet_tile (t : g.shape.Sites) : MeasurableSet (g.tile o t) :=
  isOpen_boxRegion.measurableSet

/-- The sites fill a set that can be measured. -/
theorem measurableSet_filled : MeasurableSet (g.filled o) :=
  MeasurableSet.iUnion fun _ => measurableSet_tile _

/-- They lie in the device. -/
theorem filled_subset (inside : ∀ t, g.fluid t → g.tile o t ⊆ Ω) : g.filled o ⊆ Ω :=
  iUnion_subset fun i => inside i i.2

/-- In a site the field has the number of the site. -/
theorem spread_eq (h_pos : ∀ a, 0 < g.h a) {i : g.FluidSite} {x : ℝ³} (x_mem : x ∈ g.tile o i) :
    g.spread o y x = y i := by
  refine (Finset.sum_eq_single i (fun j _ other => ?_) fun none =>
    absurd (Finset.mem_univ i) none).trans (indicator_of_mem x_mem _)
  exact indicator_of_notMem (disjoint_left.mp (disjoint_tile h_pos fun same =>
    other (Subtype.ext same).symm) x_mem) _

/-- The field can be measured. -/
theorem measurable_spread : Measurable (g.spread o y) :=
  Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.indicator (measurableSet_tile _)

/-- It is bounded. -/
theorem abs_spread_le (x : ℝ³) : |g.spread o y x| ≤ ∑ i : g.FluidSite, |y i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases x_mem : x ∈ g.tile o i
  · rw [indicator_of_mem x_mem]
  · rw [indicator_of_notMem x_mem, abs_zero]
    exact abs_nonneg _

/-- **An integral over the sites** is the sum of those over each. -/
theorem integral_filled (h_pos : ∀ a, 0 < g.h a) (integrable : IntegrableOn f (g.filled o)) :
    ∫ x in g.filled o, f x = ∑ i : g.FluidSite, ∫ x in g.tile o i, f x :=
  integral_iUnion_fintype (fun _ => measurableSet_tile _)
    (fun _ _ other => disjoint_tile h_pos fun same => other (Subtype.ext same))
      fun i => integrable.mono_set (subset_iUnion (fun i : g.FluidSite => g.tile o i) i)

/-- The sites have a finite volume. -/
theorem volume_filled_ne_top (h_pos : ∀ a, 0 < g.h a) : volume (g.filled o) ≠ ⊤ := by
  refine ((measure_iUnion_le _).trans_lt ?_).ne
  rw [tsum_fintype]
  refine ENNReal.sum_lt_top.mpr fun i _ => lt_top_iff_ne_top.mpr fun top => ?_
  have positive : 0 < volume.real (g.tile o i) := by
    rw [volume_tile h_pos]
    exact Finset.prod_pos fun a _ => h_pos a
  simp [Measure.real, top] at positive

/-- The field that a grid holds is integrable over its sites. -/
theorem integrableOn_spread (h_pos : ∀ a, 0 < g.h a) : IntegrableOn (g.spread o y) (g.filled o) :=
  Measure.integrableOn_of_bounded (volume_filled_ne_top h_pos)
    measurable_spread.aestronglyMeasurable (.of_forall abs_spread_le)

/-- **By volume, the numbers of the sites add up to an integral.** -/
theorem sum_eq_integral_spread (h_pos : ∀ a, 0 < g.h a) (F : ℝ → ℝ) (continuous : Continuous F) :
    (∏ a, g.h a) * ∑ i : g.FluidSite, F (y i) = ∫ x in g.filled o, F (g.spread o y x) := by
  have integrable : IntegrableOn (fun x => F (g.spread o y x)) (g.filled o) := by
    obtain ⟨B, le⟩ := (isCompact_closedBall (0 : ℝ)
      (∑ i : g.FluidSite, |y i|)).exists_bound_of_continuousOn continuous.continuousOn
    exact Measure.integrableOn_of_bounded (M := B) (volume_filled_ne_top h_pos)
      (continuous.measurable.comp measurable_spread).aestronglyMeasurable
      (.of_forall fun x => le _ (mem_closedBall_zero_iff.mpr (abs_spread_le x)))
  rw [integral_filled h_pos integrable, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_fun (measurableSet_tile _) (g := fun _ => F (y i))
    (fun x x_mem => by simp only [spread_eq h_pos x_mem]), setIntegral_const, volume_tile h_pos,
    smul_eq_mul]

/-- **Numbers at the sites are as near the means of a field** as the field that they make is to it,
by the amount of the difference. -/
theorem sum_abs_sub_siteMean_le (h_pos : ∀ a, 0 < g.h a)
    (integrable : IntegrableOn f (g.filled o)) :
    (∏ a, g.h a) * ∑ i : g.FluidSite, |y i - g.siteMean o f i| ≤
      ∫ x in g.filled o, |g.spread o y x - f x| := by
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have difference : IntegrableOn (fun x => g.spread o y x - f x) (g.filled o) :=
    (integrableOn_spread (y := y) h_pos).sub integrable
  have size : IntegrableOn (fun x => |g.spread o y x - f x|) (g.filled o) := difference.abs
  rw [integral_filled h_pos size, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have part : IntegrableOn (fun x => g.spread o y x - f x) (g.tile o i) :=
    difference.mono_set (subset_iUnion (fun i : g.FluidSite => g.tile o i) i)
  have mean : (∏ a, g.h a) * (y i - g.siteMean o f i) =
      ∫ x in g.tile o i, (g.spread o y x - f x) := by
    have inside := subset_iUnion (fun i : g.FluidSite => g.tile o i) i
    rw [integral_sub ((integrableOn_spread h_pos).mono_set inside) (integrable.mono_set inside),
      setIntegral_congr_fun (measurableSet_tile _) (g := fun _ => y i)
        (fun x x_mem => spread_eq h_pos x_mem), setIntegral_const, siteMean, setAverage_eq,
      volume_tile h_pos, smul_eq_mul, smul_eq_mul, mul_sub, mul_inv_cancel_left₀ V_pos.ne']
  rw [← abs_of_pos V_pos, ← abs_mul, mean]
  exact abs_integral_le_integral_abs

end MicroSimulator.FluidGrid
