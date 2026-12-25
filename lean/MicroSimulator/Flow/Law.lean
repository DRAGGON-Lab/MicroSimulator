module

public import MicroSimulator.Cells.Kernel /- Kernel, read -/
public import MicroSimulator.Device.Fields /- VelocityField, velocities, IsTestVelocity -/
public import Mathlib.MeasureTheory.Integral.Bochner.Basic /- integrals -/

/-!
# Laws of flow

A model chooses how its fluid moves. A *law of flow* says which velocities are solutions at a time,
given what the cells do to the fluid.

A cell acts on the fluid through its kernel `w` in two ways: a drag density `ζ w`, which resists
whatever velocity the fluid has there, and a force density `F w`. Together they are the opposite of
the fluid's force on the cell, as `CoupledModel` arranges.

Three laws are stated here.

* *Still* fluid has no velocity.
* A *given* flow is the same whatever the cells do. A flow that is solved once in an empty device,
  and then carries the cells, is one.
* The *Stokes-Brinkman* flow answers the cells at every instant. Its weak form multiplies the
  balance of momentum by a test velocity `φ` that is still at the speed ports and integrates by
  parts,

    `μ ∫ ⟪∇u, ∇φ⟫ = Σ_i P_i ∫_{port i} ⟪φ, -n⟫ - Σ_k (ζ_k ∫ w_k ⟪u, φ⟫ - ⟪F_k, ∫ w_k φ⟫)`.

  The pressure within the fluid is absent, because it does no work on an incompressible field. The
  pressures `P_i` of the ports remain.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **What a cell does to the fluid.** -/
structure Body where
  /-- the rod of the cell, whose kernel spreads what follows -/
  rod : Rod
  /-- `ζ`, the drag of the cell on the fluid's velocity -/
  ζ : ℝ
  /-- `F`, the force of the cell on the fluid besides -/
  F : ℝ³

/-- **Laws of flow.** The velocities that solve the flow at a time, among given bodies. -/
structure FlowLaw {σ : Type*} (device : Device σ) where
  /-- a velocity solves the flow at the time `t` among the bodies -/
  Solves : ℝ → ∀ {ι : Type} [Fintype ι], (ι → Body) → Lp ℝ³ 2 device.volume → Prop

namespace FlowLaw

variable {σ : Type*} {device : Device σ}

/-- **Still fluid.** -/
def still : FlowLaw device where
  Solves _ _ _ _ u := u = 0

/-- **A given flow**, the velocity `v t` at each time whatever the cells do. -/
def given (v : ℝ → Lp ℝ³ 2 device.volume) : FlowLaw device where
  Solves t _ _ _ u := u = v t

/-- **The Stokes-Brinkman flow** (Brinkman 1949) of viscosity `μ`, in its weak form. The liquid in a
reservoir is still. -/
def stokesBrinkman [Fintype σ] (μ : ℝ) (ports : ℝ → σ → PortCondition) (kernel : Kernel device) :
    FlowLaw device where
  Solves t _ _ body u := ∃ U ∈ device.velocities (ports t), U.fst = u ∧
    (∀ᵐ x ∂device.reservoirs.measure, u x = 0) ∧
    ∀ φ, device.IsTestVelocity φ → device.StillAtSpeeds (ports t) φ →
      μ * ∫ x in device.Ω, ⟪U.snd x, velocityGradient φ x⟫ =
        (∑ i, (ports t i).statedPressure * device.inflow i φ) -
          ∑ k, ((body k).ζ * (∫ x in device.Ω, kernel.w (body k).rod x * ⟪u x, φ x⟫) -
            ⟪(body k).F, kernel.read (body k).rod φ⟫)

end FlowLaw

end MicroSimulator
