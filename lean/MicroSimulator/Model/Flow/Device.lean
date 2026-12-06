module

public import MicroSimulator.Notation /- ℝ³, div -/
public import Mathlib.Analysis.Calculus.ContDiff.Defs /- ContDiffOn -/
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace /- measurable sets of ℝ³ -/
public import Mathlib.MeasureTheory.Integral.Bochner.Basic /- ∫ -/
public import Mathlib.MeasureTheory.Integral.Bochner.Set /- integrals over a set -/
public import Mathlib.MeasureTheory.Integral.IntegrableOn /- IntegrableOn -/
public import Mathlib.MeasureTheory.Measure.Hausdorff /- μH[2], the area of a surface -/

/-!
# Devices

A *device* is the region `Ω ⊆ ℝ³` that its fluid fills. Its boundary is made of walls and of
*ports*, the openings through which media enter and leave. A device can have any number of ports.

A port either carries a stated mean speed, positive into the device, or holds a stated pressure.
The *wall* is the boundary outside every port, and nothing crosses it.

Two quantities describe what a velocity field `u` carries through a port `P` with outward unit
normal `n`: the *area* of the port, and the *inflow*

  `∫_P ⟪u, -n⟫ dA`,

the volume that enters through it per unit time. Areas on the boundary are measured with the
two-dimensional Hausdorff measure `μH[2]`.

One description of the device serves every calculation: the same `Ω` confines the fluid, the
solutes, and the cells.

A device is *regular* when the divergence theorem holds for it, which is what turns a balance at
every point of the fluid into a balance over the device and its boundary.
-/

@[expose] public section

open MeasureTheory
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
  /-- `n`, the outward unit normal on the boundary -/
  n : ℝ³ → ℝ³
  /-- `Ω` is open -/
  open_Ω : IsOpen Ω
  /-- every port lies in the boundary of `Ω` -/
  port_subset : ∀ i, port i ⊆ frontier Ω
  /-- the normal is a unit vector -/
  unit_n : ∀ x ∈ frontier Ω, ‖n x‖ = 1

namespace Device

variable {σ : Type*} (device : Device σ)

/-- **The wall**, the boundary of `Ω` outside every port. -/
def wall : Set ℝ³ :=
  frontier device.Ω \ ⋃ i, device.port i

/-- **The area** of port `i`. -/
noncomputable def area (i : σ) : ℝ :=
  (μH[2] (device.port i)).toReal

/-- **The inflow** through port `i`, `∫_P ⟪u, -n⟫ dA`: the volume that the velocity field `u`
carries into the device through the port per unit time. -/
noncomputable def inflow (i : σ) (u : ℝ³ → ℝ³) : ℝ :=
  ∫ x in device.port i, ⟪u x, -device.n x⟫ ∂μH[2]

/-- **A port meets its condition.** A speed port carries its stated mean speed, and a pressure
port holds its stated pressure at every point. -/
def Meets (i : σ) (u : ℝ³ → ℝ³) (p : ℝ³ → ℝ) : PortCondition → Prop
  | .speed v => device.inflow i u = v * device.area i
  | .pressure P => ∀ x ∈ device.port i, p x = P

/-- **Regular devices.** A device for which the divergence theorem holds: for a field `F` that is
continuously differentiable in `Ω` and continuous up to the boundary, with an integrable
divergence, `∫_Ω div F = ∫_{∂Ω} ⟪F, n⟫ dA`. A device bounded by flat walls is one. Mathlib proves
the theorem for a box, and for any other region it enters the model here, as a property a device
has. -/
def IsRegular : Prop :=
  ∀ F : ℝ³ → ℝ³, ContDiffOn ℝ 1 F device.Ω → ContinuousOn F (closure device.Ω) →
    IntegrableOn (fun x => div F x) device.Ω →
    ∫ x in device.Ω, div F x = ∫ x in frontier device.Ω, ⟪F x, device.n x⟫ ∂μH[2]

end Device

end MicroSimulator
