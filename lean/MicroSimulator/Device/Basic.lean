module

public import MicroSimulator.Foundations.Calculus /- ℝ³, div -/
public import Mathlib.Analysis.Calculus.ContDiff.Defs /- ContDiffOn -/
public import Mathlib.Topology.Algebra.Support /- HasCompactSupport -/
public import Mathlib.MeasureTheory.Measure.Dirac.Basic /- the measure at a point -/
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

A port may open onto a *reservoir*, a well-mixed volume of liquid outside the device. A solute has
one concentration all through it, so a reservoir is one more place where a solute can be, and that
place holds as much as the volume of the reservoir. `Reservoirs` puts it at a point in the mouth of
a port. Several ports may open onto one reservoir, and they share its concentration. The fluid may
still cross each at a pressure of its own, and `Device.untied` is the device as the fluid sees it.

A device is *regular* when the divergence theorem holds for it, which is what turns a balance at
every point of the fluid into a balance over the device and its boundary. `Box` proves that a box
is regular.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ContDiff NNReal RealInnerProductSpace

namespace MicroSimulator

/-- **What a port holds**: a mean speed, positive into the device, or a pressure. -/
inductive PortCondition where
  /-- the port carries a stated mean speed -/
  | speed (v : ℝ)
  /-- the port holds a stated pressure -/
  | pressure (P : ℝ)

/-- **Reservoirs** behind some of the ports, by their numbers. -/
structure Reservoirs {σ : Type*} (port : σ → Set ℝ³) where
  /-- the reservoir that a port opens onto, if any -/
  behind : σ → Option ℕ
  /-- the reservoirs that some port opens onto -/
  held : Finset ℕ
  /-- the point in a port at which each is taken to be -/
  mouth : ℕ → ℝ³
  /-- the volume of each -/
  size : ℕ → ℝ≥0
  /-- the part of its volume with which each is fed, for each unit of time -/
  renewal : ℕ → ℝ≥0
  /-- none is empty -/
  size_pos : ∀ j ∈ held, 0 < size j
  /-- the point lies in a port -/
  mouth_mem : ∀ j ∈ held, ∃ i, mouth j ∈ port i

/-- No reservoirs. -/
def Reservoirs.none {σ : Type*} (port : σ → Set ℝ³) : Reservoirs port where
  behind _ := Option.none
  held := ∅
  mouth _ := 0
  size _ := 1
  renewal _ := 0
  size_pos := by simp
  mouth_mem := by simp

/-- **Volumes at points**, as a measure. -/
noncomputable def pooled (held : Finset ℕ) (mouth : ℕ → ℝ³) (size : ℕ → ℝ≥0) : Measure ℝ³ :=
  ∑ j ∈ held, size j • Measure.dirac (mouth j)

/-- They are finite. -/
instance (held : Finset ℕ) (mouth : ℕ → ℝ³) (size : ℕ → ℝ≥0) :
    IsFiniteMeasure (pooled held mouth size) := by
  unfold pooled
  induction held using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    infer_instance
  | insert j F j_notMem finite =>
    rw [Finset.sum_insert j_notMem]
    infer_instance

/-- **What reservoirs hold**, as a measure: at each mouth the volume of its reservoir. -/
noncomputable abbrev Reservoirs.measure {σ : Type*} {port : σ → Set ℝ³}
    (reservoirs : Reservoirs port) : Measure ℝ³ :=
  pooled reservoirs.held reservoirs.mouth reservoirs.size

namespace Reservoirs

variable {σ : Type*} {port : σ → Set ℝ³} (reservoirs : Reservoirs port)

/-- What holds at every mouth holds almost everywhere in the reservoirs. -/
theorem ae_measure {P : ℝ³ → Prop} (holds : ∀ j ∈ reservoirs.held, P (reservoirs.mouth j)) :
    ∀ᵐ x ∂reservoirs.measure, P x := by
  unfold Reservoirs.measure pooled
  refine ae_finsetSum_measure_iff.mpr fun j j_mem => Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq]
  exact holds j j_mem

/-- What holds almost everywhere in them holds at every mouth. -/
theorem of_ae_measure {P : ℝ³ → Prop} (holds : ∀ᵐ x ∂reservoirs.measure, P x) {j : ℕ}
    (j_mem : j ∈ reservoirs.held) : P (reservoirs.mouth j) := by
  have each := ae_finsetSum_measure_iff.mp holds j j_mem
  have once : ∀ᵐ x ∂Measure.dirac (reservoirs.mouth j), P x := by
    rw [ae_iff] at each ⊢
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at each
    exact each.resolve_left (by simpa using (reservoirs.size_pos j j_mem).ne')
  rw [ae_dirac_eq] at once
  exact once

/-- Everything can be integrated over the reservoirs. -/
theorem integrable_measure (f : ℝ³ → ℝ) : Integrable f reservoirs.measure := by
  unfold Reservoirs.measure pooled
  exact integrable_finsetSum_measure.mpr fun j _ =>
    (integrable_dirac (by finiteness)).smul_measure_nnreal

/-- An integral over the reservoirs is a sum over them. -/
theorem integral_measure (f : ℝ³ → ℝ) : ∫ x, f x ∂reservoirs.measure =
    ∑ j ∈ reservoirs.held, reservoirs.size j * f (reservoirs.mouth j) := by
  unfold Reservoirs.measure pooled
  rw [integral_finsetSum_measure fun j _ =>
    (integrable_dirac (by finiteness)).smul_measure_nnreal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_nnreal_measure, integral_dirac]
  rfl

/-- **The ports of each reservoir keep clear of all others**: its mouth lies in one of its own, and
a smooth field is one near its ports and zero near the others. -/
def AreApart : Prop :=
  (∀ i j, reservoirs.behind i = some j → j ∈ reservoirs.held) ∧ ∀ j ∈ reservoirs.held,
    (∃ i, reservoirs.behind i = some j ∧ reservoirs.mouth j ∈ port i) ∧
      ∃ φ : ℝ³ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        ∀ i, ∀ᶠ x in 𝓝ˢ (port i), φ x = if reservoirs.behind i = some j then 1 else 0

end Reservoirs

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
  /-- the reservoirs behind the ports -/
  reservoirs : Reservoirs port := .none port

namespace Device

variable {σ : Type*} (device : Device σ)

/-- **The device with reservoirs** behind its ports. -/
abbrev withReservoirs (reservoirs : Reservoirs device.port) : Device σ :=
  { device with reservoirs := reservoirs }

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
