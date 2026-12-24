module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic /- orthogonal projections -/
public import MicroSimulator.Transport.Signals.Flows /- Flow -/

/-!
# The steady shallow flow of a device

Between a floor and a ceiling at one height above it the mobility `m` of the fluid is the same
everywhere, and the velocity averaged over the depth is `u = -m ∇p` for the pressure `p`. At a
corner of a wall that stands in the way this velocity has no greatest value, so the flow is stated
here without its values at points: `u` is a flow of finite energy, `Device.Flow`, and against every
other such flow `w`

  `∫ ⟪u, w⟫ = -m ∫ ⟪∇q, w⟫`,

where `q` is any field that stands at the pressures of the ports. It does not matter which one,
since the gradient of what is zero in the ports is orthogonal to a flow. The right side is the work
of the ports on `w`, so this is the balance of work and friction, `Device.IsShallow`.

Read as geometry, the equation says that `u` is the orthogonal projection of `-m ∇q` onto the
flows. So there is exactly one, `existsUnique_isShallow`, whatever walls stand in the device and
whatever parts of its boundary the ports are, as long as some field of finite energy stands at
their pressures. It is linear in the pressures, `IsShallow.combine`, and its energy is the work that
the ports do, `IsShallow.energy`. A flow that has a pressure is this one, `isShallow_of_pressure`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {m : ℝ} {P P' : σ → ℝ} {u u' : device.Flow}

/-- **The steady shallow flow** in fluid of mobility `m` between ports at the pressures `P`. -/
def IsShallow (m : ℝ) (P : σ → ℝ) (u : device.Flow) : Prop :=
  ∃ q ∈ device.solutes P, ∀ w : device.Flow, ⟪u.1, w.1⟫ = -m * ⟪q.snd, w.1⟫

/-- **The work of the ports** on a flow depends on their pressures alone. -/
theorem inner_slope_eq {q q' : device.SoluteField} (q_mem : q ∈ device.solutes P)
    (q'_mem : q' ∈ device.solutes P) (w : device.Flow) : ⟪q.snd, w.1⟫ = ⟪q'.snd, w.1⟫ := by
  have mem : q - q' ∈ device.solutes 0 := by simpa using Device.sub_mem q_mem q'_mem
  have none := Flow.inner_slope w ⟨q - q', mem⟩
  rw [real_inner_comm, WithLp.sub_snd, inner_sub_left] at none
  exact sub_eq_zero.mp none

namespace IsShallow

/-- The balance holds for every field that stands at the pressures of the ports. -/
theorem balance (shallow : IsShallow m P u) {q : device.SoluteField}
    (q_mem : q ∈ device.solutes P) (w : device.Flow) : ⟪u.1, w.1⟫ = -m * ⟪q.snd, w.1⟫ := by
  obtain ⟨q', q'_mem, balance⟩ := shallow
  rw [balance, inner_slope_eq q'_mem q_mem]

/-- **There is at most one.** -/
theorem unique (shallow : IsShallow m P u) (shallow' : IsShallow m P u') : u = u' := by
  obtain ⟨q, q_mem, balance⟩ := shallow
  refine ext_inner_right ℝ fun w => ?_
  exact (balance w).trans (shallow'.balance q_mem w).symm

/-- **It is linear in the pressures.** -/
theorem combine (shallow : IsShallow m P u) (shallow' : IsShallow m P' u') (a b : ℝ) :
    IsShallow m (a • P + b • P') (a • u + b • u') := by
  obtain ⟨q, q_mem, balance⟩ := shallow
  obtain ⟨q', q'_mem, balance'⟩ := shallow'
  refine ⟨a • q + b • q', combine_mem q_mem q'_mem a b, fun w => ?_⟩
  simp only [Submodule.coe_add, Submodule.coe_smul, WithLp.add_snd, WithLp.smul_snd,
    inner_add_left, real_inner_smul_left, balance w, balance' w]
  ring

/-- **Its energy is the work of the ports.** -/
theorem energy (shallow : IsShallow m P u) {q : device.SoluteField}
    (q_mem : q ∈ device.solutes P) : ‖u‖ ^ 2 = -m * ⟪q.snd, u.1⟫ :=
  (real_inner_self_eq_norm_sq u).symm.trans (shallow.balance q_mem u)

end IsShallow

/-- **There is one steady shallow flow** for the pressures of the ports. -/
theorem existsUnique_isShallow (m : ℝ) (stands : (device.solutes P).Nonempty) :
    ∃! u : device.Flow, IsShallow m P u := by
  obtain ⟨q, q_mem⟩ := stands
  have complete : CompleteSpace device.Flow :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨device.boundedFlows.topologicalClosure.orthogonalProjectionOnto (-m • q.snd),
    ⟨q, q_mem, fun w => ?_⟩, fun u shallow => shallow.unique ⟨q, q_mem, fun w => ?_⟩⟩ <;>
  · rw [← real_inner_smul_left]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right w _

/-- **A flow with a pressure is the steady one**: `u = -m ∇p`, where `p` stands at the pressures of
the ports. -/
theorem isShallow_of_pressure {p : device.SoluteField} (p_mem : p ∈ device.solutes P)
    (law : u.1 = -m • p.snd) : IsShallow m P u :=
  ⟨p, p_mem, fun w => by rw [law, real_inner_smul_left]⟩

end MicroSimulator.Device
