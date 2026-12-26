module

public import MicroSimulator.Flow.Steady.Resistance /- Resistance, motion -/

/-!
# The steady flow of a device

Between a floor and a ceiling the velocity of the fluid, averaged over the depth, balances the slope
of the pressure `p` against what resists it, `R u = -∇p`. Where the gap has the height `H` this is
`u = -H² / (12 μ) ∇p`. In a flow that is resolved over the depth, viscosity balances it,
`μ Δu = ∇p`. At a corner of a wall that stands in the way the velocity or its gradient has no
greatest value, so the flow is stated here without its values at points: `U` is a motion that the
device admits, and against every other such motion `W`, with the velocity `w`,

  `⟪R U, W⟫ = -∫ ⟪∇q, w⟫`,

where `q` is any field that stands at the pressures of the ports. It does not matter which one,
since the gradient of what is zero in the ports is orthogonal to a flow. The right side is the work
of the ports on `w`, so this is the balance of work and friction, `Device.IsSteady`.

So `U` is the motion that the force `-∇q` drives, `Resistance.motion`, and there is exactly one,
`existsUnique_isSteady`, whatever walls stand in the device, however its height steps, and whatever
parts of its boundary the ports are, as long as some field of finite energy stands at their
pressures. It is linear in the pressures, `IsSteady.combine`, and what resists it takes the energy
that the ports give, `IsSteady.energy`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {R : Resistance device} {P P' : σ → ℝ} {U U' : R.free}

/-- **The steady motion** against the resistance `R` between ports at the pressures `P`. -/
def IsSteady (R : Resistance device) (P : σ → ℝ) (U : R.free) : Prop :=
  ∃ q ∈ device.untied.solutes P, ∀ W : R.free, ⟪R.op U.1, W.1⟫ = -⟪q.snd, W.1.fst⟫

/-- **The work of the ports** on a flow depends on their pressures alone. -/
theorem inner_slope_eq {q q' : device.SoluteField} (q_mem : q ∈ device.untied.solutes P)
    (q'_mem : q' ∈ device.untied.solutes P) (w : device.Flow) : ⟪q.snd, w.1⟫ = ⟪q'.snd, w.1⟫ := by
  have mem : q - q' ∈ device.untied.solutes 0 := by
    simpa using Device.sub_mem (device := device.untied) q_mem q'_mem
  have none := Flow.inner_slope w ⟨q - q', mem⟩
  rw [real_inner_comm, WithLp.sub_snd, inner_sub_left] at none
  exact sub_eq_zero.mp none

namespace IsSteady

/-- The balance holds for every field that stands at the pressures of the ports. -/
theorem balance (steady : IsSteady R P U) {q : device.SoluteField}
    (q_mem : q ∈ device.untied.solutes P) (W : R.free) :
    ⟪R.op U.1, W.1⟫ = -⟪q.snd, W.1.fst⟫ := by
  obtain ⟨q', q'_mem, balance⟩ := steady
  rw [balance]
  exact congrArg _ (inner_slope_eq q'_mem q_mem (R.velocity W))

/-- **It is the motion that the slope of the pressure drives.** -/
theorem eq_motion (steady : IsSteady R P U) {q : device.SoluteField}
    (q_mem : q ∈ device.untied.solutes P) : U = R.motion (-q.snd) :=
  Resistance.eq_motion fun W => by rw [steady.balance q_mem, inner_neg_left]

/-- **There is at most one.** -/
theorem unique (steady : IsSteady R P U) (steady' : IsSteady R P U') : U = U' := by
  obtain ⟨q, q_mem, _⟩ := id steady
  rw [steady.eq_motion q_mem, steady'.eq_motion q_mem]

/-- **It is linear in the pressures.** -/
theorem combine (steady : IsSteady R P U) (steady' : IsSteady R P' U') (a b : ℝ) :
    IsSteady R (a • P + b • P') (a • U + b • U') := by
  obtain ⟨q, q_mem, balance⟩ := steady
  obtain ⟨q', q'_mem, balance'⟩ := steady'
  refine ⟨a • q + b • q', combine_mem (device := device.untied) q_mem q'_mem a b, fun W => ?_⟩
  simp only [Submodule.coe_add, Submodule.coe_smul, WithLp.add_snd, WithLp.smul_snd, map_add,
    map_smul, inner_add_left, real_inner_smul_left, balance W, balance' W]
  ring

/-- **What resists it takes the work of the ports.** -/
theorem energy (steady : IsSteady R P U) {q : device.SoluteField}
    (q_mem : q ∈ device.untied.solutes P) : ⟪R.op U.1, U.1⟫ = -⟪q.snd, U.1.fst⟫ :=
  steady.balance q_mem U

end IsSteady

/-- **There is one steady motion** for the pressures of the ports. -/
theorem existsUnique_isSteady (R : Resistance device)
    (stands : (device.untied.solutes P).Nonempty) : ∃! U : R.free, IsSteady R P U := by
  obtain ⟨q, q_mem⟩ := stands
  have steady : IsSteady R P (R.motion (-q.snd)) :=
    ⟨q, q_mem, fun W => by rw [Resistance.inner_motion, inner_neg_left]⟩
  exact ⟨_, steady, fun U other => other.unique steady⟩

end MicroSimulator.Device
