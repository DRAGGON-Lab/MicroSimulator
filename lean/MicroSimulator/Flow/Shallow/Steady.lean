module

public import MicroSimulator.Flow.Shallow.Resistance /- Resistance -/

/-!
# The steady shallow flow of a device

Between a floor and a ceiling the velocity of the fluid, averaged over the depth, balances the slope
of the pressure `p` against what resists it, `R u = -∇p`. Where the gap has the height `H` this is
`u = -H² / (12 μ) ∇p`. At a corner of a wall that stands in the way, and at the edge of a step in
the height, this velocity has no greatest value, so the flow is stated here without its values at
points: `u` is a flow of finite energy, `Device.Flow`, and against every other such flow `w`

  `∫ ⟪R u, w⟫ = -∫ ⟪∇q, w⟫`,

where `q` is any field that stands at the pressures of the ports. It does not matter which one,
since the gradient of what is zero in the ports is orthogonal to a flow. The right side is the work
of the ports on `w`, so this is the balance of work and friction, `Device.IsShallow`.

So `u` is the flow that the force `-∇q` drives, `Resistance.flow`, and there is exactly one,
`existsUnique_isShallow`, whatever walls stand in the device, however its height steps, and whatever
parts of its boundary the ports are, as long as some field of finite energy stands at their
pressures. It is linear in the pressures, `IsShallow.combine`, and what resists it takes the energy
that the ports give, `IsShallow.energy`. A flow that has a pressure is this one,
`isShallow_of_pressure`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {R : Resistance device} {P P' : σ → ℝ}
  {u u' : device.Flow}

/-- **The steady shallow flow** against the resistance `R` between ports at the pressures `P`. -/
def IsShallow (R : Resistance device) (P : σ → ℝ) (u : device.Flow) : Prop :=
  ∃ q ∈ device.untied.solutes P, ∀ w : device.Flow, ⟪R.op u.1, w.1⟫ = -⟪q.snd, w.1⟫

/-- **The work of the ports** on a flow depends on their pressures alone. -/
theorem inner_slope_eq {q q' : device.SoluteField} (q_mem : q ∈ device.untied.solutes P)
    (q'_mem : q' ∈ device.untied.solutes P) (w : device.Flow) : ⟪q.snd, w.1⟫ = ⟪q'.snd, w.1⟫ := by
  have mem : q - q' ∈ device.untied.solutes 0 := by
    simpa using Device.sub_mem (device := device.untied) q_mem q'_mem
  have none := Flow.inner_slope w ⟨q - q', mem⟩
  rw [real_inner_comm, WithLp.sub_snd, inner_sub_left] at none
  exact sub_eq_zero.mp none

namespace IsShallow

/-- The balance holds for every field that stands at the pressures of the ports. -/
theorem balance (shallow : IsShallow R P u) {q : device.SoluteField}
    (q_mem : q ∈ device.untied.solutes P) (w : device.Flow) : ⟪R.op u.1, w.1⟫ = -⟪q.snd, w.1⟫ := by
  obtain ⟨q', q'_mem, balance⟩ := shallow
  rw [balance, inner_slope_eq q'_mem q_mem]

/-- **It is the flow that the slope of the pressure drives.** -/
theorem eq_flow (shallow : IsShallow R P u) {q : device.SoluteField}
    (q_mem : q ∈ device.untied.solutes P) : u = R.flow (-q.snd) :=
  Resistance.eq_flow fun w => by rw [shallow.balance q_mem, inner_neg_left]

/-- **There is at most one.** -/
theorem unique (shallow : IsShallow R P u) (shallow' : IsShallow R P u') : u = u' := by
  obtain ⟨q, q_mem, _⟩ := id shallow
  rw [shallow.eq_flow q_mem, shallow'.eq_flow q_mem]

/-- **It is linear in the pressures.** -/
theorem combine (shallow : IsShallow R P u) (shallow' : IsShallow R P' u') (a b : ℝ) :
    IsShallow R (a • P + b • P') (a • u + b • u') := by
  obtain ⟨q, q_mem, balance⟩ := shallow
  obtain ⟨q', q'_mem, balance'⟩ := shallow'
  refine ⟨a • q + b • q', combine_mem (device := device.untied) q_mem q'_mem a b, fun w => ?_⟩
  simp only [Submodule.coe_add, Submodule.coe_smul, WithLp.add_snd, WithLp.smul_snd, map_add,
    map_smul, inner_add_left, real_inner_smul_left, balance w, balance' w]
  ring

/-- **What resists it takes the work of the ports.** -/
theorem energy (shallow : IsShallow R P u) {q : device.SoluteField}
    (q_mem : q ∈ device.untied.solutes P) : ⟪R.op u.1, u.1⟫ = -⟪q.snd, u.1⟫ :=
  shallow.balance q_mem u

end IsShallow

/-- **There is one steady shallow flow** for the pressures of the ports. -/
theorem existsUnique_isShallow (R : Resistance device)
    (stands : (device.untied.solutes P).Nonempty) :
    ∃! u : device.Flow, IsShallow R P u := by
  obtain ⟨q, q_mem⟩ := stands
  have shallow : IsShallow R P (R.flow (-q.snd)) :=
    ⟨q, q_mem, fun w => by rw [Resistance.inner_flow, inner_neg_left]⟩
  exact ⟨_, shallow, fun u other => other.unique shallow⟩

/-- **A flow with a pressure is the steady one**: `R u = -∇p`, where `p` stands at the pressures of
the ports. -/
theorem isShallow_of_pressure {p : device.SoluteField} (p_mem : p ∈ device.untied.solutes P)
    (law : R.op u.1 = -p.snd) : IsShallow R P u :=
  ⟨p, p_mem, fun w => by rw [law, inner_neg_left]⟩

end MicroSimulator.Device
