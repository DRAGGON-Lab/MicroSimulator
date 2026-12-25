module

public import Mathlib.MeasureTheory.Function.Holder /- weights times velocities -/
public import MicroSimulator.Foundations.Resisted /- Resisted -/
public import MicroSimulator.Transport.Signals.Flows /- Flow -/

/-!
# What resists the fluid of a gap

Between a floor and a ceiling at the height `H` above it, a force `f` on the fluid moves it at the
velocity `H² / (12 μ) f`, averaged over the depth. So the gap resists the velocity `u` by
`(12 μ / H²) u`, at each place by the height there, `Resistance.byPlace`. Cells in the gap add to
this.

What is needed of a resistance is only that it takes energy from every motion, at least `c ‖u‖²` for
some `c > 0`. `Device.Resistance` is a resistance with such a `c`. Then every force has its flow,
`Resistance.flow`: the flow `u` through the device for which

  `∫ ⟪R u, w⟫ = ∫ ⟪f, w⟫`

against every other flow `w`. Where walls stand in the way of the force, the flow goes around them.
There is no other, `Resistance.eq_flow`, and it is linear in the force and bounded by it.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

/-! ### Weights -/

/-- **A velocity times a weight** at each place. -/
noncomputable def weigh (w : Lp ℝ ∞ device.volume) :
    Lp ℝ³ 2 device.volume →L[ℝ] Lp ℝ³ 2 device.volume :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL device.volume ∞ 2 2 w

/-- At almost every place it is the velocity there times the weight there. -/
theorem coeFn_weigh (w : Lp ℝ ∞ device.volume) (u : Lp ℝ³ 2 device.volume) :
    weigh w u =ᵐ[device.volume] fun x => w x • u x :=
  ContinuousLinearMap.coeFn_holder _ _ _

/-- Weighing one velocity or the other is the same to their product. -/
theorem inner_weigh (w : Lp ℝ ∞ device.volume) (u v : Lp ℝ³ 2 device.volume) :
    ⟪weigh w u, v⟫ = ∫ x, w x * ⟪u x, v x⟫ ∂device.volume := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_weigh w u] with x same
  rw [same, real_inner_smul_left]

/-- One weight everywhere multiplies the velocity. -/
theorem weigh_eq {w : Lp ℝ ∞ device.volume} {c : ℝ} (same : w =ᵐ[device.volume] fun _ => c)
    (u : Lp ℝ³ 2 device.volume) : weigh w u = c • u := by
  refine Lp.ext ((coeFn_weigh w u).trans ?_)
  filter_upwards [same, Lp.coeFn_smul c u] with x value scaled
  rw [scaled, Pi.smul_apply, value]

/-- Weighing by a difference is the difference of the two. -/
theorem weigh_sub (w w' : Lp ℝ ∞ device.volume) : weigh (w - w') = weigh w - weigh w' :=
  ContinuousLinearMap.map_sub _ w w'

/-- No weight adds more than its greatest value. -/
theorem norm_weigh_le (w : Lp ℝ ∞ device.volume) : ‖weigh w‖ ≤ ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  refine (ContinuousLinearMap.norm_holder_apply_apply_le (ContinuousLinearMap.lsmul ℝ ℝ)
    w u).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ContinuousLinearMap.opNorm_lsmul_le

/-! ### Resistances -/

variable (device) in
/-- **A resistance** to the fluid of a device, which takes energy from every motion. -/
structure Resistance where
  /-- `R u`, what resists the velocity `u` -/
  op : Lp ℝ³ 2 device.volume →L[ℝ] Lp ℝ³ 2 device.volume
  /-- the least that it takes from a motion, for the square of its size -/
  least : ℝ
  /-- it takes something -/
  least_pos : 0 < least
  /-- from every motion -/
  least_le : ∀ u, least * ‖u‖ ^ 2 ≤ ⟪op u, u⟫

namespace Resistance

/-- **The resistance that is `r x` at the place `x`**, between two positive bounds. -/
noncomputable def byPlace (r : ℝ³ → ℝ) (measurable : Measurable r)
    (bounds : ∃ least most, 0 < least ∧ ∀ x, r x ∈ Set.Icc least most) : Resistance device :=
  have least_pos := bounds.choose_spec.choose_spec.1
  have mem := bounds.choose_spec.choose_spec.2
  have bounded : MemLp r ∞ device.volume :=
    memLp_top_of_bound measurable.aestronglyMeasurable bounds.choose_spec.choose
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (least_pos.le.trans (mem x).1)]
        exact (mem x).2)
  { op := weigh bounded.toLp
    least := bounds.choose
    least_pos := least_pos
    least_le := fun u => by
      rw [inner_weigh, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
      have weighed : Integrable (fun x : ℝ³ => bounded.toLp r x * ⟪u x, u x⟫) device.volume := by
        refine (L2.integrable_inner (𝕜 := ℝ) (weigh bounded.toLp u) u).congr ?_
        filter_upwards [coeFn_weigh bounded.toLp u] with x same
        rw [same, real_inner_smul_left]
      refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul _) weighed ?_
      filter_upwards [bounded.coeFn_toLp] with x same
      change _ * ⟪u x, u x⟫ ≤ bounded.toLp r x * ⟪u x, u x⟫
      rw [same]
      exact mul_le_mul_of_nonneg_right (mem x).1 real_inner_self_nonneg }

/-- **A resistance that is the same at every place** multiplies the velocity. -/
theorem byPlace_eq {r : ℝ³ → ℝ} (measurable : Measurable r)
    (bounds : ∃ least most, 0 < least ∧ ∀ x, r x ∈ Set.Icc least most) {c : ℝ}
    (same : ∀ x, r x = c) (u : Lp ℝ³ 2 device.volume) :
    (byPlace (device := device) r measurable bounds).op u = c • u :=
  weigh_eq ((MemLp.coeFn_toLp _).trans (.of_forall same)) u

variable (R : Resistance device)

/-- What the resistance to one flow does to another. -/
noncomputable def form : device.Flow →L[ℝ] device.Flow →L[ℝ] ℝ :=
  let within := device.boundedFlows.topologicalClosure.subtypeL
  (innerSL ℝ).bilinearComp (R.op.comp within) within

/-- It takes energy from every flow. -/
theorem isCoercive_form : IsCoercive R.form :=
  ⟨R.least, R.least_pos, fun u => by simpa [form, pow_two, mul_assoc] using R.least_le u.1⟩

/-- **The flow that a force drives** through the device against the resistance. -/
noncomputable def flow : Lp ℝ³ 2 device.volume →L[ℝ] device.Flow :=
  (R.isCoercive_form.continuousLinearEquivOfBilin.symm : device.Flow →L[ℝ] device.Flow).comp
    device.boundedFlows.topologicalClosure.orthogonalProjectionOnto

variable {R} {f : Lp ℝ³ 2 device.volume}

/-- **The resistance does to every flow what the force does.** -/
theorem inner_flow (f : Lp ℝ³ 2 device.volume) (w : device.Flow) :
    ⟪R.op (R.flow f).1, w.1⟫ = ⟪f, w.1⟫ := by
  have value := R.isCoercive_form.continuousLinearEquivOfBilin_apply (R.flow f) w
  rw [flow, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at value
  exact value.symm.trans (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right w f)

/-- It balances the force in every way that the fluid is free to move. -/
theorem resisted_flow (f : Lp ℝ³ 2 device.volume) :
    Resisted R.op device.boundedFlows.topologicalClosure 0 f (R.flow f).1 :=
  ⟨by rw [sub_zero]; exact (R.flow f).2, fun w w_mem => inner_flow f ⟨w, w_mem⟩⟩

/-- **There is no other.** -/
theorem eq_flow {u : device.Flow} (balance : ∀ w : device.Flow, ⟪R.op u.1, w.1⟫ = ⟪f, w.1⟫) :
    u = R.flow f :=
  Subtype.ext ((existsUnique_resisted R.least_pos (fun w _ => R.least_le w) 0 f).unique
    ⟨by rw [sub_zero]; exact u.2, fun w w_mem => balance ⟨w, w_mem⟩⟩ (resisted_flow f))

/-- **It is bounded by the force.** -/
theorem norm_flow_le (f : Lp ℝ³ 2 device.volume) : ‖R.flow f‖ ≤ ‖f‖ / R.least := by
  simpa using (resisted_flow f).norm_le R.least_pos fun w _ => R.least_le w

/-- **A force that does work on some flow drives one**, and does work on it. -/
theorem inner_flow_pos {w : device.Flow} (works : ⟪f, w.1⟫ ≠ 0) : 0 < ⟪f, (R.flow f).1⟫ := by
  have moves : (R.flow f).1 ≠ 0 := fun still => works (by
    rw [← inner_flow (R := R), still, map_zero, inner_zero_left])
  rw [← inner_flow]
  exact (mul_pos R.least_pos (pow_pos (norm_pos_iff.mpr moves) 2)).trans_le (R.least_le _)

end Resistance

end MicroSimulator.Device
