module

public import MicroSimulator.Device.Basic /- Device, PortCondition, inflow, wall -/
public import Mathlib.Analysis.Calculus.ContDiff.Basic /- ContDiff -/
public import Mathlib.Analysis.Normed.Lp.ProdLp /- WithLp 2 of a product -/
public import Mathlib.MeasureTheory.Function.L2Space /- the inner product of L² -/

/-!
# Fields in a device

A flow or a concentration that answers cells need not be smooth: the force that a cell spreads over
the fluid begins and ends with the cell, and the corners of a device are sharp. The equations are
therefore stated *weakly*. A field is known by its integrals against smooth fields, called *test
fields*, and has a gradient that is square-integrable and need not exist at every point.

A velocity in `Device.VelocityField` is a pair, the velocity and its gradient, and a concentration
in `Device.SoluteField` is likewise the concentration and its gradient. The two halves of such a
pair could be unrelated. The sets `Device.velocities` and `Device.solutes` hold the pairs that
belong together, as limits of smooth fields paired with their own gradients. The limit also carries
the conditions at the boundary:

* a velocity in `velocities` is incompressible, does not slip at the wall, crosses each port along
  its normal, and carries the stated speed through each port that states one;
* a concentration in `solutes` stands at its stated level at each port.

A condition that holds of every field in these sets needs no equation of its own. That a port holds
a pressure, and that no solute crosses the wall, follow from the weak equations instead.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Gradient

namespace MicroSimulator

/-- **The gradient of a velocity** at a point, listed by its three partial derivatives. -/
abbrev VelocityGradient := PiLp 2 fun _ : Fin 3 => ℝ³

/-- `∇u`, the gradient of a velocity field `u`. -/
noncomputable def velocityGradient (u : ℝ³ → ℝ³) (x : ℝ³) : VelocityGradient :=
  WithLp.toLp 2 fun j => fderiv ℝ u x (EuclideanSpace.single j 1)

/-- The gradient as the linear map that takes a displacement to a change of velocity. -/
noncomputable def VelocityGradient.toMap (G : VelocityGradient) : ℝ³ →L[ℝ] ℝ³ :=
  ∑ j, (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).smulRight (G j)

namespace Device

variable {σ : Type*} (device : Device σ)

/-- **Volume** within the device. -/
noncomputable abbrev volume : Measure ℝ³ :=
  MeasureTheory.volume.restrict device.Ω

/-- **Velocity fields** with their gradients, both square-integrable over the device. -/
abbrev VelocityField :=
  WithLp 2 (Lp ℝ³ 2 device.volume × Lp VelocityGradient 2 device.volume)

/-- **Concentrations** with their gradients, both square-integrable over the device. -/
abbrev SoluteField :=
  WithLp 2 (Lp ℝ 2 device.volume × Lp ℝ³ 2 device.volume)

/-- **Test velocities.** Smooth, incompressible fields that vanish near the wall and cross each
port along its normal. -/
structure IsTestVelocity (φ : ℝ³ → ℝ³) : Prop where
  /-- the field is smooth -/
  smooth : ContDiff ℝ ∞ φ
  /-- the field vanishes far away -/
  compact : HasCompactSupport φ
  /-- the field vanishes near the wall -/
  no_slip : Disjoint (tsupport φ) (closure device.wall)
  /-- the field is incompressible -/
  incompressible : ∀ x ∈ device.Ω, div φ x = 0
  /-- the field crosses each port along the normal -/
  normal : ∀ i, ∀ x ∈ device.port i, ∃ c : ℝ, φ x = c • device.n x

/-- A velocity **meets the speeds** that ports state: it carries each through its port. -/
def MeetsSpeeds (ports : σ → PortCondition) (φ : ℝ³ → ℝ³) : Prop :=
  ∀ i v, ports i = .speed v → device.inflow i φ = v * device.portArea i

/-- A velocity **is still at the speed ports**: it carries nothing through a port that states a
speed. The difference of two velocities that meet the same speeds is one. -/
def StillAtSpeeds (ports : σ → PortCondition) (φ : ℝ³ → ℝ³) : Prop :=
  ∀ i v, ports i = .speed v → device.inflow i φ = 0

/-- **The velocities a device allows**: limits of test velocities that meet the stated speeds,
each with its gradient. -/
def velocities (ports : σ → PortCondition) : Set device.VelocityField :=
  closure {u | ∃ φ, device.IsTestVelocity φ ∧ device.MeetsSpeeds ports φ ∧
    u.fst =ᵐ[device.volume] φ ∧ u.snd =ᵐ[device.volume] velocityGradient φ}

/-- **Test concentrations.** Smooth fields that stand at `level i` near port `i`. -/
structure IsTestSolute (level : σ → ℝ) (φ : ℝ³ → ℝ) : Prop where
  /-- the field is smooth -/
  smooth : ContDiff ℝ ∞ φ
  /-- the field vanishes far away -/
  compact : HasCompactSupport φ
  /-- the field stands at the level of each port near it -/
  at_port : ∀ i, ∀ᶠ x in nhdsSet (device.port i), φ x = level i

/-- **The concentrations a device allows** where port `i` stands at `level i`: limits of test
concentrations, each with its gradient. -/
def solutes (level : σ → ℝ) : Set device.SoluteField :=
  closure {c | ∃ φ, device.IsTestSolute level φ ∧
    c.fst =ᵐ[device.volume] φ ∧ c.snd =ᵐ[device.volume] ∇ φ}

end Device

/-- **The pressure a port states**, which is zero for a port that states a speed. -/
def PortCondition.statedPressure : PortCondition → ℝ
  | .speed _ => 0
  | .pressure P => P

end MicroSimulator
