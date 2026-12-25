module

public import MicroSimulator.Device.Channel /- integral_inner_gradient_faces -/
public import MicroSimulator.Flow.Shallow.Straight /- uniformVelocity, exists_cutoff -/

/-!
# A way through for the fluid

Walls may close a channel. Then nothing flows, whatever drives the fluid, and a port cannot carry
the speed that it states. This module gives a reason by which fluid does get through.

A *face* of a box is known here by what it does to a field, its mean over the face, `faceMean`. One
face *leads* to another in a device, `Device.Leads`, where some bounded flow enters by the first and
leaves by the second: tested with the gradient of a field, it gives the mean of the field over the
second less that over the first. Two facts make it easy to find ways.

* **Within one box of fluid every face leads to every other**, `Device.Leads.box`. For the face at
  the upper end of axis `i` the field `(x_i - a_i) e_i` over the volume of the box carries one unit
  out through that face, none through the others, and draws it evenly from inside the box. The field
  of the face that fluid leaves by less that of the one it enters by is the flow.
* **Ways join**, `Device.Leads.trans`. Two boxes that share a face have the same mean over it.

Along a way from one port to another at a distance along an axis, an even force along that axis does
work, `Device.Leads.exists_inner_ne_zero`, so it drives a flow.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

variable {σ : Type*} {device : Device σ} {a b : Fin 3 → ℝ}

/-- **The mean of a field over a face** of a box, the one across the axis `i` at the coordinate
`c`. -/
noncomputable def faceMean (a b : Fin 3 → ℝ) (i : Fin 3) (c : ℝ) (φ : ℝ³ → ℝ) : ℝ :=
  (∏ j, (b (i.succAbove j) - a (i.succAbove j)))⁻¹ * faceIntegral a b i c φ

namespace Device

variable (device) in
/-- **One face leads to another**: a bounded flow enters by the first, `M`, and leaves by the
second, `M'`. -/
def Leads (M M' : (ℝ³ → ℝ) → ℝ) : Prop :=
  ∃ u : Lp ℝ³ 2 device.volume, (∃ U, ∀ᵐ x ∂device.volume, ‖u x‖ ≤ U) ∧
    ∀ φ : ℝ³ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in device.Ω, ⟪u x, ∇ φ x⟫ = M' φ - M φ

namespace Leads

variable {M M' M'' : (ℝ³ → ℝ) → ℝ}

/-- **Ways join.** -/
theorem trans (way : device.Leads M M') (way' : device.Leads M' M'') : device.Leads M M'' := by
  obtain ⟨u, ⟨U, u_le⟩, moves⟩ := way
  obtain ⟨u', ⟨U', u'_le⟩, moves'⟩ := way'
  refine ⟨u + u', ⟨U + U', ?_⟩, fun φ smooth compact => ?_⟩
  · filter_upwards [Lp.coeFn_add u u', u_le, u'_le] with x sum first second
    rw [sum]
    exact (norm_add_le _ _).trans (add_le_add first second)
  have slope : MemLp (∇ φ) 2 device.volume :=
    (contDiff_gradient smooth).continuous.memLp_of_hasCompactSupport
      ((compact.fderiv (𝕜 := ℝ)).comp_left
        (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (map_zero _))
  have integrable (v : Lp ℝ³ 2 device.volume) :
      Integrable (fun x => ⟪v x, ∇ φ x⟫) device.volume := by
    refine (L2.integrable_inner (𝕜 := ℝ) v slope.toLp).congr ?_
    filter_upwards [slope.coeFn_toLp] with x same
    rw [same]
  have parts : ∫ x in device.Ω, ⟪(u + u' : Lp ℝ³ 2 device.volume) x, ∇ φ x⟫ =
      ∫ x in device.Ω, (⟪u x, ∇ φ x⟫ + ⟪u' x, ∇ φ x⟫) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u u'] with x sum
    rw [sum, Pi.add_apply, inner_add_left]
  rw [parts, integral_add (integrable u) (integrable u'), moves φ smooth compact,
    moves' φ smooth compact]
  ring

/-- **Within one box of fluid every face leads to every other.** -/
theorem box (bounded : Bornology.IsBounded device.Ω) (ordered : ∀ i, a i < b i)
    (inside : boxRegion a b ⊆ device.Ω) (i i' : Fin 3) (upper upper' : Bool) :
    device.Leads (faceMean a b i (if upper then b i else a i))
      (faceMean a b i' (if upper' then b i' else a i')) := by
  have finite : IsFiniteMeasure device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  have compact_box : IsCompact (closure (boxRegion a b)) :=
    (isBounded_boxRegion a b).isCompact_closure
  let volume' : ℝ := ∏ j, (b j - a j)
  have volume_pos : 0 < volume' := Finset.prod_pos fun j _ => sub_pos.mpr (ordered j)
  -- what a face draws out of the box
  let draws (i : Fin 3) (upper : Bool) (x : ℝ³) : ℝ³ :=
    (volume'⁻¹ * (x i - if upper then a i else b i)) • EuclideanSpace.single i 1
  have draws_continuous (i upper) : Continuous (draws i upper) := by
    have : Continuous fun x : ℝ³ => x i := (contDiff_coordinate i).continuous
    fun_prop
  have face (i : Fin 3) (upper : Bool) {φ : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ φ) :
      ∫ x in boxRegion a b, ⟪draws i upper x, ∇ φ x⟫ =
        faceMean a b i (if upper then b i else a i) φ - volume'⁻¹ * ∫ x in boxRegion a b, φ x := by
    have whole : volume' = (b i - a i) * ∏ j, (b (i.succAbove j) - a (i.succAbove j)) :=
      Fin.prod_univ_succAbove _ i
    have rest_pos : 0 < ∏ j, (b (i.succAbove j) - a (i.succAbove j)) :=
      Finset.prod_pos fun j _ => sub_pos.mpr (ordered _)
    have wide := sub_pos.mpr (ordered i)
    have parts := integral_coordinate_mul_gradient ordered i smooth (if upper then a i else b i)
    have pull : ∀ x, ⟪draws i upper x, ∇ φ x⟫ = volume'⁻¹ *
        ((x i - if upper then a i else b i) * ⟪EuclideanSpace.single i 1, ∇ φ x⟫) := fun x => by
      simp only [draws]
      rw [real_inner_smul_left, mul_assoc]
    simp only [pull]
    rw [integral_const_mul, parts, faceMean, whole]
    cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> field_simp <;> ring
  let v (x : ℝ³) : ℝ³ := (boxRegion a b).indicator (fun x => draws i' upper' x - draws i upper x) x
  obtain ⟨U, U_le⟩ := compact_box.exists_bound_of_continuousOn
    ((draws_continuous i' upper').sub (draws_continuous i upper)).continuousOn
  have v_le (x) : ‖v x‖ ≤ max U 0 := by
    by_cases x_mem : x ∈ boxRegion a b
    · simp only [v, indicator_of_mem x_mem]
      exact (U_le x (subset_closure x_mem)).trans (le_max_left _ _)
    · simp only [v, indicator_of_notMem x_mem, norm_zero]
      exact le_max_right _ _
  have v_mem : MemLp v 2 device.volume := by
    refine MemLp.of_bound ?_ (max U 0) (.of_forall v_le)
    exact (((draws_continuous i' upper').sub
      (draws_continuous i upper)).aestronglyMeasurable).indicator isOpen_boxRegion.measurableSet
  refine ⟨v_mem.toLp, ⟨max U 0, ?_⟩, fun φ smooth _ => ?_⟩
  · filter_upwards [v_mem.coeFn_toLp] with x same
    rw [same]
    exact v_le x
  have slope := (contDiff_gradient smooth).continuous
  have integrable (i upper) : IntegrableOn (fun x => ⟪draws i upper x, ∇ φ x⟫) (boxRegion a b) :=
    (((draws_continuous i upper).inner slope).continuousOn.integrableOn_compact
      compact_box).mono_set subset_closure
  have narrowed : ∫ x in device.Ω, ⟪(v_mem.toLp : Lp ℝ³ 2 device.volume) x, ∇ φ x⟫ =
      ∫ x in boxRegion a b, (⟪draws i' upper' x, ∇ φ x⟫ - ⟪draws i upper x, ∇ φ x⟫) := by
    rw [← inter_eq_self_of_subset_right inside,
      ← setIntegral_indicator isOpen_boxRegion.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [v_mem.coeFn_toLp] with x same
    rw [same]
    by_cases x_mem : x ∈ boxRegion a b
    · simp only [v, indicator_of_mem x_mem, inner_sub_left]
    · simp only [v, indicator_of_notMem x_mem, inner_zero_left]
  rw [narrowed, integral_sub (integrable i' upper') (integrable i upper), face i' upper' smooth,
    face i upper smooth]
  ring

/-- **An even force does work on some flow** where there is a way from a port to another that lies
at another coordinate `axis`. -/
theorem exists_inner_ne_zero (bounded : Bornology.IsBounded device.Ω) (way : device.Leads M M')
    (closed : ∀ φ, device.IsTestSolute 0 φ → M φ = 0 ∧ M' φ = 0) {axis : Fin 3}
    (apart : ∀ φ : ℝ³ → ℝ, ContDiff ℝ ∞ φ → (∀ x ∈ closure device.Ω, φ x = x axis) →
      M φ ≠ M' φ) :
    ∃ w : device.Flow, ⟪device.uniformVelocity (EuclideanSpace.single axis 1), w.1⟫ ≠ 0 := by
  have finite : IsFiniteMeasure device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  obtain ⟨u, ⟨U, u_le⟩, moves⟩ := way
  have flow : u ∈ device.boundedFlows.topologicalClosure := mem_flow u_le fun φ test => by
    obtain ⟨none, none'⟩ := closed φ test
    rw [moves φ test.smooth test.compact, none, none', sub_zero]
  obtain ⟨χ, χ_smooth, χ_compact, χ_one⟩ := exists_cutoff bounded.closure
  have smooth : ContDiff ℝ ∞ fun x : ℝ³ => χ x * x axis := χ_smooth.mul (contDiff_coordinate axis)
  have moved := moves _ smooth χ_compact.mul_right
  have slope {x : ℝ³} (x_mem : x ∈ device.Ω) :
      ∇ (fun x : ℝ³ => χ x * x axis) x = EuclideanSpace.single axis 1 := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((EuclideanSpace.proj axis : ℝ³ →L[ℝ] ℝ).hasFDerivAt.congr_fderiv ?_)
      |>.congr_of_eventuallyEq ?_
    · ext v
      simp [EuclideanSpace.inner_single_left]
    · filter_upwards [χ_one x (subset_closure x_mem)] with y one
      simp [one]
  refine ⟨⟨u, flow⟩, fun zero => ?_⟩
  refine apart _ smooth (fun x x_mem => ?_) (sub_eq_zero.mp ?_).symm
  · rw [(χ_one x x_mem).self_of_nhds, one_mul]
  rw [← moved]
  change ⟪device.uniformVelocity (EuclideanSpace.single axis 1), u⟫ = 0 at zero
  rw [← zero, real_inner_comm, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [device.coeFn_uniformVelocity (EuclideanSpace.single axis 1),
    ae_restrict_mem device.open_Ω.measurableSet] with x same x_mem
  rw [same, slope x_mem]

end Leads

end Device

end MicroSimulator
