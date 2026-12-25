module

public import MicroSimulator.Cells.Kernel /- Kernel, read -/
public import MicroSimulator.Device.Fields /- volume -/
public import Mathlib.MeasureTheory.Integral.Bochner.Basic /- integrals -/

/-!
# Laws of flow

A model chooses how its fluid moves. A *law of flow* says which velocities are solutions at a time,
given what the cells do to the fluid.

A cell acts on the fluid through its kernel `w` in two ways: a drag density `ζ w`, which resists
whatever velocity the fluid has there, and a force density `F w`. Together they are the opposite of
the fluid's force on the cell, as `CoupledModel` arranges.

Two laws are stated here.

* *Still* fluid has no velocity.
* A *given* flow is the same whatever the cells do. A flow that is solved once in an empty device,
  and then carries the cells, is one.

The flow that answers the cells at every instant is `FlowLaw.resisted`, in `Flow.Steady`.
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

end FlowLaw

end MicroSimulator
