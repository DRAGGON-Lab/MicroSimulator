module

public import Mathlib.LinearAlgebra.Dual.Lemmas /- mem_span_of_iInf_ker_le_ker -/
public import MicroSimulator.Flow.Steady.Balance /- IsSteady -/
public import MicroSimulator.Transport.Signals.Apart /- sum_mem_solutes, inner_slope_one -/

/-!
# Fluid that several ports drive

A device may have any number of ports. Some state the speed of the fluid and the others hold a
pressure. This module gives the flow that they drive.

Take a field that stands at one in the port `i` and at zero in all others, `Device.mark`. What a
flow brings in through that port is what it does to the slope of this field, with the sign turned,
`Device.intake`. It is the same for every such field, so it says what enters through a port without
speaking of a velocity in the port, which a flow of finite energy need not have. What enters through
all ports together is nothing, `Device.sum_intake`.

The ports that state a speed say what enters there. So the fluid moves in some way that brings this
in, and what is left free are the motions that bring in nothing through any of these ports,
`Resistance.holding`. Against those the resistance balances the pressures of the other ports. There
is one such motion, `Resistance.driven`, and it is linear in all that the ports state.

A port that states a speed takes whatever pressure that needs. So the motion is the steady one
between ports of which some hold the stated pressures, and the others some pressures that follow
from the speeds, `Resistance.exists_isSteady_driven`.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} [DecidableEq σ] {device : Device σ}

/-! ### What enters through a port -/

variable (device) in
open Classical in
/-- **A field that is one in the port `i`** and zero in all others, if there is one. -/
noncomputable def mark (i : σ) : device.SoluteField :=
  if stands : (device.untied.solutes (Pi.single i 1)).Nonempty then stands.choose else 0

/-- It stands at these levels. -/
theorem mark_mem {i : σ} (stands : (device.untied.solutes (Pi.single i 1)).Nonempty) :
    device.mark i ∈ device.untied.solutes (Pi.single i 1) := by
  rw [mark, dite_eq_left stands]
  exact stands.choose_spec

variable (device) in
/-- **What velocities bring in through the port `i`**, a volume for each unit of time. -/
noncomputable def entering (i : σ) : Lp ℝ³ 2 device.volume →L[ℝ] ℝ :=
  -innerSL ℝ (device.mark i).snd

variable (device) in
/-- **What a flow brings in through the port `i`.** -/
noncomputable def intake (i : σ) : device.Flow →L[ℝ] ℝ :=
  (device.entering i).comp device.boundedFlows.topologicalClosure.subtypeL

/-- It is what the flow does to the slope of the mark. -/
theorem intake_apply (i : σ) (w : device.Flow) :
    device.intake i w = -⟪(device.mark i).snd, w.1⟫ := rfl

section Levels

variable {F : Finset σ} (closed : ∀ i ∉ F, device.port i = ∅)
  (stands : ∀ level, (device.untied.solutes level).Nonempty)
include closed stands

/-- A combination of marks stands at any levels. -/
theorem sum_mark_mem (level : σ → ℝ) :
    ∑ i ∈ F, level i • device.mark i ∈ device.untied.solutes level := by
  refine (solutes_congr fun i some => ?_).subset (sum_mem_solutes F level fun i _ =>
    mark_mem (stands _))
  have i_mem : i ∈ F := by
    by_contra i_notMem
    exact some.ne_empty (closed i i_notMem)
  simp [Finset.sum_apply, Pi.single_apply, i_mem]

/-- **What a flow does to the slope of a field** is what it brings in at the level of each port. -/
theorem inner_slope_eq_sum {level : σ → ℝ} {q : device.SoluteField}
    (q_mem : q ∈ device.untied.solutes level) (w : device.Flow) :
    ⟪q.snd, w.1⟫ = -∑ i ∈ F, level i * device.intake i w := by
  rw [inner_slope_eq q_mem (sum_mark_mem closed stands level) w, snd_sum, sum_inner,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [WithLp.smul_snd, real_inner_smul_left, intake_apply, mul_neg, neg_neg]

/-- **As much fluid leaves as enters.** -/
theorem sum_intake (bounded : Bornology.IsBounded device.Ω) (w : device.Flow) :
    ∑ i ∈ F, device.intake i w = 0 := by
  obtain ⟨q, q_mem⟩ := stands 1
  have none := (inner_slope_eq_sum closed stands q_mem w).symm.trans
    (Flow.inner_slope_one bounded w q_mem)
  simpa using none

end Levels

/-! ### Flows that leave the stated speeds alone -/

variable (device) in
/-- **The flows that bring in nothing** through any port of `S`. -/
noncomputable def holding (S : Finset σ) : Submodule ℝ (Lp ℝ³ 2 device.volume) :=
  device.boundedFlows.topologicalClosure ⊓
    (Submodule.span ℝ ((fun i => (device.mark i).snd) '' S))ᗮ

variable {S : Finset σ}

/-- They are flows. -/
theorem holding_le : device.holding S ≤ device.boundedFlows.topologicalClosure := inf_le_left

/-- Limits of such flows are such flows. -/
theorem isClosed_holding : IsClosed (device.holding S : Set (Lp ℝ³ 2 device.volume)) :=
  (Submodule.isClosed_topologicalClosure _).inter (Submodule.isClosed_orthogonal _)

/-- A flow is one of them if it brings in nothing there. -/
theorem mem_holding_iff (w : device.Flow) :
    w.1 ∈ device.holding S ↔ ∀ i ∈ S, device.intake i w = 0 := by
  have each : w.1 ∈ (Submodule.span ℝ ((fun i => (device.mark i).snd) '' (S : Set σ)))ᗮ ↔
      ∀ i ∈ S, ⟪(device.mark i).snd, w.1⟫ = 0 := by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun none i i_mem => none _ (Submodule.subset_span ⟨i, i_mem, rfl⟩),
      fun none u u_mem => ?_⟩
    induction u_mem using Submodule.span_induction with
    | mem u u_mem =>
      obtain ⟨i, i_mem, rfl⟩ := u_mem
      exact none i i_mem
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul a u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  refine (Submodule.mem_inf.trans (and_iff_right w.2)).trans (each.trans ?_)
  simp only [intake_apply, neg_eq_zero]

namespace Resistance

variable (R : Resistance device)

/-! ### Motions that leave the stated speeds alone -/

variable (S) in
/-- **The motions that bring in nothing** through any port of `S`. -/
noncomputable def holding : Submodule ℝ device.VelocityField :=
  R.free ⊓ (device.holding S).comap pace.toLinearMap

/-- They are free. -/
theorem holding_le : R.holding S ≤ R.free := inf_le_left

/-- Limits of such motions are such motions. -/
instance : CompleteSpace (R.holding S) :=
  (R.isClosed_free.inter (isClosed_holding.preimage pace.continuous)).completeSpace_coe

/-- A motion is one of them if its flow brings in nothing there. -/
theorem mem_holding_iff (W : R.free) :
    W.1 ∈ R.holding S ↔ ∀ i ∈ S, device.intake i (R.velocity W) = 0 :=
  (and_iff_right W.2).trans (Device.mem_holding_iff (R.velocity W))

/-- **Fluid gets in through the port `i` alone**, of those in `S`. It leaves by the others. -/
def Admits (S : Finset σ) (i : σ) : Prop := ∃ W : R.free, ∀ k ∈ S,
  device.intake k (R.velocity W) = (Pi.single i 1 : σ → ℝ) k

open Classical in
/-- A motion that brings in one through the port `i` and nothing through the others of `S`, if there
is one. -/
noncomputable def carrier (S : Finset σ) (i : σ) : R.free :=
  if admits : R.Admits S i then admits.choose else 0

variable {R} in
/-- That is what it brings in. -/
theorem intake_carrier {i : σ} (admits : R.Admits S i) {k : σ} (k_mem : k ∈ S) :
    device.intake k (R.velocity (R.carrier S i)) = (Pi.single i 1 : σ → ℝ) k := by
  rw [carrier, dite_eq_left admits]
  exact admits.choose_spec k k_mem

/-- **In a gap every flow is a motion**, so what a flow brings in alone gets in. -/
theorem admits_byPlace {r : ℝ³ → ℝ} (measurable : Measurable r)
    (bounds : ∃ least most, 0 < least ∧ ∀ x, r x ∈ Icc least most) {i : σ} (w : device.Flow)
    (enters : ∀ k ∈ S, device.intake k w = (Pi.single i 1 : σ → ℝ) k) :
    (byPlace (device := device) r measurable bounds).Admits S i :=
  ⟨⟨bare w.1, w.2, rfl⟩, enters⟩

/-! ### The motion that ports drive -/

/-- **What ports do to the fluid**: a motion that brings in what the ports state that state a speed,
and the force of the pressures that the others hold. -/
abbrev Push := R.free × Lp ℝ³ 2 device.volume

variable (S) in
/-- **The motion that ports drive** against a resistance, where those in `S` state a speed. -/
noncomputable def driven : R.Push →L[ℝ] R.free :=
  ((resistedMotion R.op (R.holding S) R.least_pos fun W W_mem => R.least_le W W_mem.1).comp
    (R.free.subtypeL.prodMap bare)).codRestrict _ fun P => by
      have solves := resisted_resistedMotion (K := R.holding S) R.least_pos
        (fun W W_mem => R.least_le W W_mem.1) (P.1.1, bare P.2)
      have whole := Submodule.add_mem _ (R.holding_le solves.sub_mem) P.1.2
      rwa [sub_add_cancel] at whole

/-- It balances what the ports do. -/
theorem resisted_driven (P : R.Push) :
    Resisted R.op (R.holding S) P.1.1 (bare P.2) (R.driven S P).1 :=
  resisted_resistedMotion (K := R.holding S) R.least_pos (fun W W_mem => R.least_le W W_mem.1)
    (P.1.1, bare P.2)

/-- **It brings in what the ports state** that state a speed. -/
theorem intake_driven (P : R.Push) {i : σ} (i_mem : i ∈ S) :
    device.intake i (R.velocity (R.driven S P)) = device.intake i (R.velocity P.1) := by
  have free := (R.mem_holding_iff (R.driven S P - P.1)).mp (R.resisted_driven P).sub_mem i i_mem
  rw [map_sub, map_sub] at free
  exact sub_eq_zero.mp free

/-- **It is the steady motion** between ports at some pressures. Those that hold a pressure hold it,
and the others take the pressure that their speed needs. -/
theorem exists_isSteady_driven {F : Finset σ} (closed : ∀ i ∉ F, device.port i = ∅)
    (stands : ∀ level, (device.untied.solutes level).Nonempty) (S_subset : S ⊆ F) (P : σ → ℝ)
    (V : R.free) : ∃ P' : σ → ℝ, (∀ i ∉ S, P' i = P i) ∧
      IsSteady R P' (R.driven S (V, -∑ i ∈ F, P i • (device.mark i).snd)) := by
  set f := -∑ i ∈ F, P i • (device.mark i).snd
  set U := R.driven S (V, f)
  -- what is left over does nothing to a motion that brings in nothing through `S`
  let enters (i : σ) : R.free →L[ℝ] ℝ := (device.intake i).comp R.velocity
  let left : R.free →ₗ[ℝ] ℝ :=
    ((innerSL ℝ (R.op U.1 - bare f)).comp R.free.subtypeL).toLinearMap
  have small : ⨅ i : S, (enters i.1).toLinearMap.ker ≤ left.ker := fun W W_mem => by
    have free : W.1 ∈ R.holding S := (R.mem_holding_iff W).mpr fun i i_mem =>
      (Submodule.mem_iInf _).mp W_mem ⟨i, i_mem⟩
    change ⟪R.op U.1 - bare f, W.1⟫ = 0
    rw [inner_sub_left, (R.resisted_driven (V, f)).balance _ free, sub_self]
  obtain ⟨c, c_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker small)
  let more (i : σ) : ℝ := if i_mem : i ∈ S then c ⟨i, i_mem⟩ else 0
  refine ⟨P + more, fun i i_notMem => by simp [more, i_notMem],
    _, sum_mark_mem closed stands (P + more), fun W => ?_⟩
  set w := R.velocity W
  have work : ⟪R.op U.1 - bare f, W.1⟫ = ∑ i ∈ F, more i * device.intake i w := by
    have value := (DFunLike.congr_fun c_eq W).symm
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at value
    refine Eq.trans value ?_
    rw [← Finset.sum_subset S_subset fun i _ i_notMem => by simp [more, i_notMem],
      ← Finset.sum_attach S, Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [more, dite_eq_left i.2]
    rfl
  have force : ⟪bare f, W.1⟫ = ∑ i ∈ F, P i * device.intake i w := by
    rw [inner_bare]
    change ⟪f, w.1⟫ = _
    simp only [f, inner_neg_left, sum_inner, real_inner_smul_left, intake_apply, mul_neg,
      Finset.sum_neg_distrib]
  refine Eq.trans ?_ (congrArg Neg.neg
    (inner_slope_eq_sum closed stands (sum_mark_mem closed stands (P + more)) w)).symm
  rw [neg_neg]
  rw [inner_sub_left, force] at work
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  linarith

end Resistance

end MicroSimulator.Device
