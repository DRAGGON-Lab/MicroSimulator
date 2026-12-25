module

public import MicroSimulator.Device.Channel /- integral_inner_gradient_faces -/
public import MicroSimulator.Transport.Signals.Flows /- Flow, mem_flow -/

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

Along a way from one port to another there is a flow that enters by the first and leaves by the
second, `Device.Leads.exists_flow`.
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
      ∫ x, ⟪u x, ∇ φ x⟫ ∂device.volume = M' φ - M φ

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
  have parts : ∫ x, ⟪(u + u' : Lp ℝ³ 2 device.volume) x, ∇ φ x⟫ ∂device.volume =
      ∫ x, (⟪u x, ∇ φ x⟫ + ⟪u' x, ∇ φ x⟫) ∂device.volume := by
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
  have finite : IsFiniteMeasure device.volume := device.isFiniteMeasure_volume bounded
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
  have narrowed : ∫ x, ⟪(v_mem.toLp : Lp ℝ³ 2 device.volume) x, ∇ φ x⟫ ∂device.volume =
      ∫ x in boxRegion a b, (⟪draws i' upper' x, ∇ φ x⟫ - ⟪draws i upper x, ∇ φ x⟫) := by
    rw [← inter_eq_self_of_subset_right inside,
      ← setIntegral_indicator isOpen_boxRegion.measurableSet, ← device.integral_volume
        fun x x_mem => indicator_of_notMem (fun x_in => x_mem (inside x_in)) _]
    refine integral_congr_ae ?_
    filter_upwards [v_mem.coeFn_toLp] with x same
    rw [same]
    by_cases x_mem : x ∈ boxRegion a b
    · simp only [v, indicator_of_mem x_mem, inner_sub_left]
    · simp only [v, indicator_of_notMem x_mem, inner_zero_left]
  rw [narrowed, integral_sub (integrable i' upper') (integrable i upper), face i' upper' smooth,
    face i upper smooth]
  ring

/-- **A way from one port to another is a flow** that enters by the first and leaves by the second.
It makes of a field, which stands at some level in each port, the difference of the two. -/
theorem exists_flow (way : device.Leads M M') {i j : σ} (ends : ∀ level φ,
    device.untied.IsTestSolute level φ → M φ = level i ∧ M' φ = level j) :
    ∃ w : device.Flow, ∀ level, ∀ q ∈ device.untied.solutes level,
      ⟪q.snd, w.1⟫ = level j - level i := by
  obtain ⟨u, ⟨U, u_le⟩, moves⟩ := way
  have value (level : σ → ℝ) (φ : ℝ³ → ℝ) (test : device.untied.IsTestSolute level φ) :
      ∫ x, ⟪u x, ∇ φ x⟫ ∂device.volume = level j - level i := by
    obtain ⟨first, last⟩ := ends level φ test
    rw [moves φ test.smooth test.compact, first, last]
  refine ⟨⟨u, mem_flow u_le fun φ test => by simpa using value 0 φ test⟩, fun level q q_mem => ?_⟩
  have continuous : Continuous fun q : device.SoluteField => ⟪q.snd, u⟫ :=
    (WithLp.continuous_snd 2 _ _).inner continuous_const
  refine (isClosed_eq continuous continuous_const).closure_subset_iff.mpr ?_ q_mem
  rintro c ⟨φ, test, -, slope⟩
  change ⟪c.snd, u⟫ = _
  rw [show c.snd = test.pair.snd from
    Lp.ext (slope.trans test.memLp_gradient.coeFn_toLp.symm), real_inner_comm, test.inner_slope]
  exact value level φ test

end Leads

end Device

end MicroSimulator
