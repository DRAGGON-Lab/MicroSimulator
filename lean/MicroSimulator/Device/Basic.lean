module

public import MicroSimulator.Foundations.Calculus /- ℝ³, div -/
public import Mathlib.Analysis.Calculus.ContDiff.Defs /- ContDiffOn -/
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace /- measurable sets of ℝ³ -/
public import Mathlib.MeasureTheory.Integral.Bochner.Basic /- ∫ -/
public import Mathlib.MeasureTheory.Integral.Bochner.Set /- integrals over a set -/
public import Mathlib.MeasureTheory.Integral.IntegrableOn /- IntegrableOn -/
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace /- the volume of ℝ³ -/

/-!
# Devices

A *device* is the region `Ω ⊆ ℝ³` that its fluid fills. Its boundary is made of walls and of
*ports*, the openings through which media enter and leave. A device can have any number of ports.

The *wall* is the boundary outside every port, and nothing crosses it. At every port the fluid
crosses the boundary along the normal, and the pressure is the same over the whole port. A port
either holds a stated pressure, or carries a stated mean speed, positive into the device, at
whatever pressure delivers it. The pressure of a port is the limit of the fluid's pressure as a
point of the fluid approaches the port, so a port's condition is one on the fluid.

A device carries the two things that an integral over its boundary needs: the outward normal `n`
at each point of the boundary, and the *area measure* of the boundary, against which such an
integral is taken. Two quantities then describe what a velocity field `u` carries through a port
`P`: the *area* of the port, and the *inflow*

  `∫_P ⟪u, -n⟫ dA`,

the volume that enters through it per unit time.

The area measure is part of the device, not a measure on space chosen once for all, because the
measure of a surface depends on how the surface is described. `Box` builds it for a box from the
Lebesgue measure of each face.

One description of the device serves every calculation: the same `Ω` confines the fluid, the
solutes, and the cells.

A device is *regular* when the divergence theorem holds for it, which is what turns a balance at
every point of the fluid into a balance over the device and its boundary. `Box` proves that a box
is regular.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **What a port holds**: a mean speed, positive into the device, or a pressure. -/
inductive PortCondition where
  /-- the port carries a stated mean speed -/
  | speed (v : ℝ)
  /-- the port holds a stated pressure -/
  | pressure (P : ℝ)

/-- **Devices.** The region `Ω` its fluid fills, with ports indexed by `σ` in its boundary. -/
structure Device (σ : Type*) where
  /-- `Ω`, the region the fluid fills -/
  Ω : Set ℝ³
  /-- the port `i`, an opening in the boundary -/
  port : σ → Set ℝ³
  /-- `n`, the outward normal on the boundary -/
  n : ℝ³ → ℝ³
  /-- the area measure of the boundary -/
  area : Measure ℝ³
  /-- `Ω` is open -/
  open_Ω : IsOpen Ω
  /-- every port lies in the boundary of `Ω` -/
  port_subset : ∀ i, port i ⊆ frontier Ω

namespace Device

variable {σ : Type*} (device : Device σ)

/-- **The wall**, the boundary of `Ω` outside every port. -/
def wall : Set ℝ³ :=
  frontier device.Ω \ ⋃ i, device.port i

/-- **The area** of port `i`. -/
noncomputable def portArea (i : σ) : ℝ :=
  (device.area (device.port i)).toReal

/-- **The inflow** through port `i`, `∫_P ⟪u, -n⟫ dA`: the volume that the velocity field `u`
carries into the device through the port per unit time. -/
noncomputable def inflow (i : σ) (u : ℝ³ → ℝ³) : ℝ :=
  ∫ x in device.port i, ⟪u x, -device.n x⟫ ∂device.area

/-- **A port is at the pressure `P`** where the pressure of the fluid tends to `P` at every point
of the port. -/
def AtPressure (i : σ) (p : ℝ³ → ℝ) (P : ℝ) : Prop :=
  ∀ x ∈ device.port i, Tendsto p (𝓝[device.Ω] x) (𝓝 P)

/-- **A port meets its condition.** The fluid crosses the port along the normal, with no velocity
within its plane. A pressure port is at its stated pressure, and a speed port carries its stated
mean speed and is at some one pressure. -/
def Meets (i : σ) (u : ℝ³ → ℝ³) (p : ℝ³ → ℝ) (condition : PortCondition) : Prop :=
  (∀ x ∈ device.port i, ∃ c : ℝ, u x = c • device.n x) ∧
    match condition with
    | .speed v => device.inflow i u = v * device.portArea i ∧ ∃ P, device.AtPressure i p P
    | .pressure P => device.AtPressure i p P

/-- **Regular devices.** A device for which the divergence theorem holds: for a field `F` that is
continuously differentiable in `Ω` and continuous up to the boundary, with an integrable
divergence, `∫_Ω div F = ∫_{∂Ω} ⟪F, n⟫ dA`. -/
def IsRegular : Prop :=
  ∀ F : ℝ³ → ℝ³, ContDiffOn ℝ 1 F device.Ω → ContinuousOn F (closure device.Ω) →
    IntegrableOn (fun x => div F x) device.Ω →
    ∫ x in device.Ω, div F x = ∫ x, ⟪F x, device.n x⟫ ∂device.area

end Device

end MicroSimulator
