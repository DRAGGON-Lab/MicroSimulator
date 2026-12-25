module

public import Mathlib.Analysis.InnerProductSpace.ProdL2 /- pairs of fields -/
public import Mathlib.MeasureTheory.Function.Holder /- weights times velocities -/
public import MicroSimulator.Foundations.Resisted /- Resisted, resistedMotion -/
public import MicroSimulator.Transport.Signals.Flows /- Flow -/

/-!
# What resists the fluid

A force on the fluid of a device moves it until something resists. In a gap between a floor and a
ceiling at the height `H` above it, a force `f` moves the fluid at the velocity `H² / (12 μ) f`,
averaged over the depth. So the gap resists the velocity `u` by `(12 μ / H²) u`, at each place by
the height there, `Resistance.byPlace`. Where the flow is resolved over the depth, viscosity resists
the gradient of the velocity instead.

One frame holds both. A *motion* is a velocity with its gradient, a `Device.VelocityField`, and
`Device.Resistance` says which motions a device admits, `free`, and what resists each, `op`. The
flow of a gap has no gradient to pay for, and there that half of a motion is zero. What is needed of
a resistance is only that it takes energy from every motion that is free, at least `c ‖U‖²` for some
`c > 0`. Then every force has its motion, `Resistance.motion`: the `U` for which

  `⟪R U, W⟫ = ∫ ⟪f, w⟫`

against every other motion `W` with the velocity `w`. Where walls stand in the way of the force, the
fluid goes around them. There is no other, `Resistance.eq_motion`, and it is linear in the force and
bounded by it.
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

/-! ### Motions -/

/-- **The velocity of a motion**, without its gradient. -/
noncomputable abbrev pace : device.VelocityField →L[ℝ] Lp ℝ³ 2 device.volume :=
  WithLp.fstL 2 ℝ (Lp ℝ³ 2 device.volume) (Lp VelocityGradient 2 device.volume)

/-- **A velocity without a gradient.** As a force it acts on the velocity of a motion alone. -/
noncomputable def bare : Lp ℝ³ 2 device.volume →L[ℝ] device.VelocityField :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ³ 2 device.volume)
    (Lp VelocityGradient 2 device.volume)).symm : Lp ℝ³ 2 device.volume ×
      Lp VelocityGradient 2 device.volume →L[ℝ] device.VelocityField).comp (.inl ℝ _ _)

/-- **The work of a force** on a motion is its work on the velocity. -/
theorem inner_bare (f : Lp ℝ³ 2 device.volume) (W : device.VelocityField) :
    ⟪bare f, W⟫ = ⟪f, W.fst⟫ := by
  change ⟪f, W.fst⟫ + ⟪(0 : Lp VelocityGradient 2 device.volume), W.snd⟫ = _
  rw [inner_zero_left, add_zero]

/-- It is as large as the velocity. -/
theorem norm_bare (f : Lp ℝ³ 2 device.volume) : ‖bare f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_bare,
    ← real_inner_self_eq_norm_sq]
  rfl

/-- A velocity is no larger than its motion. -/
theorem norm_pace_le (U : device.VelocityField) : ‖U.fst‖ ≤ ‖U‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **A weight takes at least its least value** from a velocity. -/
theorem mul_norm_sq_le_weigh {r : ℝ³ → ℝ} (bounded : MemLp r ∞ device.volume) {c : ℝ}
    (le : ∀ x, c ≤ r x) (u : Lp ℝ³ 2 device.volume) :
    c * ‖u‖ ^ 2 ≤ ⟪weigh bounded.toLp u, u⟫ := by
  rw [inner_weigh, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  have weighed : Integrable (fun x : ℝ³ => bounded.toLp r x * ⟪u x, u x⟫) device.volume := by
    refine (L2.integrable_inner (𝕜 := ℝ) (weigh bounded.toLp u) u).congr ?_
    filter_upwards [coeFn_weigh bounded.toLp u] with x same
    rw [same, real_inner_smul_left]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul _) weighed ?_
  filter_upwards [bounded.coeFn_toLp] with x same
  change _ * ⟪u x, u x⟫ ≤ bounded.toLp r x * ⟪u x, u x⟫
  rw [same]
  exact mul_le_mul_of_nonneg_right (le x) real_inner_self_nonneg

/-! ### Resistances -/

variable (device) in
/-- **A resistance** to the fluid of a device, which takes energy from every motion that is free. -/
structure Resistance where
  /-- the motions that the device admits -/
  free : Submodule ℝ device.VelocityField
  /-- limits of them are such motions -/
  isClosed_free : IsClosed (free : Set device.VelocityField)
  /-- the velocity of each is a flow -/
  flows : ∀ U ∈ free, U.fst ∈ device.boundedFlows.topologicalClosure
  /-- `R U`, what resists the motion `U` -/
  op : device.VelocityField →L[ℝ] device.VelocityField
  /-- the least that it takes from a motion, for the square of its size -/
  least : ℝ
  /-- it takes something -/
  least_pos : 0 < least
  /-- from every motion -/
  least_le : ∀ U ∈ free, least * ‖U‖ ^ 2 ≤ ⟪op U, U⟫

namespace Resistance

/-- **The resistance of a gap**, which is `r x` at the place `x`, between two positive bounds. The
motions are flows, averaged over the depth of the gap, and have no gradient to pay for. -/
noncomputable def byPlace (r : ℝ³ → ℝ) (measurable : Measurable r)
    (bounds : ∃ least most, 0 < least ∧ ∀ x, r x ∈ Set.Icc least most) : Resistance device :=
  have least_pos := bounds.choose_spec.choose_spec.1
  have mem := bounds.choose_spec.choose_spec.2
  have bounded : MemLp r ∞ device.volume :=
    memLp_top_of_bound measurable.aestronglyMeasurable bounds.choose_spec.choose
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (least_pos.le.trans (mem x).1)]
        exact (mem x).2)
  { free := device.boundedFlows.topologicalClosure.comap pace.toLinearMap ⊓
      (WithLp.sndL 2 ℝ (Lp ℝ³ 2 device.volume) (Lp VelocityGradient 2 device.volume)).ker
    isClosed_free := ((Submodule.isClosed_topologicalClosure _).preimage pace.continuous).inter
      (ContinuousLinearMap.isClosed_ker _)
    flows := fun _ U_mem => U_mem.1
    op := bare.comp ((weigh bounded.toLp).comp pace)
    least := bounds.choose
    least_pos := least_pos
    least_le := fun U U_mem => by
      have still : U.snd = 0 := U_mem.2
      have size : ‖U‖ ^ 2 = ‖U.fst‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, still, norm_zero, zero_pow two_ne_zero, add_zero]
      change _ ≤ ⟪bare (weigh bounded.toLp U.fst), U⟫
      rw [size, inner_bare]
      exact mul_norm_sq_le_weigh bounded (fun x => (mem x).1) U.fst }

/-- **A gap takes at least** the least of its resistance. -/
theorem mul_norm_sq_le_byPlace {r : ℝ³ → ℝ} (measurable : Measurable r)
    (bounds : ∃ least most, 0 < least ∧ ∀ x, r x ∈ Set.Icc least most) {c : ℝ} (le : ∀ x, c ≤ r x)
    (U : device.VelocityField) :
    c * ‖U.fst‖ ^ 2 ≤ ⟪(byPlace (device := device) r measurable bounds).op U, U⟫ := by
  change _ ≤ ⟪bare (weigh _ U.fst), U⟫
  rw [inner_bare]
  exact mul_norm_sq_le_weigh _ le U.fst

variable (R : Resistance device)

/-- The motions that are free are complete. -/
instance : CompleteSpace R.free := R.isClosed_free.completeSpace_coe

/-- **The flow of a motion** that is free. -/
noncomputable def velocity : R.free →L[ℝ] device.Flow :=
  (pace.comp R.free.subtypeL).codRestrict _ fun U => R.flows U.1 U.2

/-- **The motion that a force drives** through the device against the resistance. -/
noncomputable def motion : Lp ℝ³ 2 device.volume →L[ℝ] R.free :=
  ((resistedMotion R.op R.free R.least_pos R.least_le).comp
    ((ContinuousLinearMap.inr ℝ _ _).comp bare)).codRestrict _ fun f => by
      simpa using (resisted_resistedMotion R.least_pos R.least_le (0, bare f)).sub_mem

variable {R} {f : Lp ℝ³ 2 device.volume}

/-- It balances the force in every way that the fluid is free to move. -/
theorem resisted_motion (f : Lp ℝ³ 2 device.volume) :
    Resisted R.op R.free 0 (bare f) (R.motion f).1 :=
  resisted_resistedMotion R.least_pos R.least_le (0, bare f)

/-- **The resistance does to every motion what the force does.** -/
theorem inner_motion (f : Lp ℝ³ 2 device.volume) (W : R.free) :
    ⟪R.op (R.motion f).1, W.1⟫ = ⟪f, W.1.fst⟫ :=
  ((resisted_motion f).balance W.1 W.2).trans (inner_bare f W.1)

/-- **There is no other.** -/
theorem eq_motion {U : R.free} (balance : ∀ W : R.free, ⟪R.op U.1, W.1⟫ = ⟪f, W.1.fst⟫) :
    U = R.motion f :=
  Subtype.ext ((existsUnique_resisted R.least_pos R.least_le 0 (bare f)).unique
    ⟨by rw [sub_zero]; exact U.2, fun W W_mem => (balance ⟨W, W_mem⟩).trans
      (inner_bare f W).symm⟩ (resisted_motion f))

/-- **It is bounded by the force.** -/
theorem norm_motion_le (f : Lp ℝ³ 2 device.volume) : ‖R.motion f‖ ≤ ‖f‖ / R.least := by
  simpa [norm_bare] using (resisted_motion f).norm_le R.least_pos R.least_le

end Resistance

end MicroSimulator.Device
