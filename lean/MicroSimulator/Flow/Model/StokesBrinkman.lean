module

public import MicroSimulator.Device.Basic /- Device, wall, Meets -/
public import Mathlib.Analysis.Calculus.Gradient.Basic /- ∇ -/
public import Mathlib.Analysis.InnerProductSpace.Laplacian /- Δ -/

/-!
# Stokes-Brinkman flow

In a microfluidic device the fluid's inertia is negligible beside its viscosity, and the velocity
`u` and pressure `p` satisfy the Stokes equations. Where cells or a porous region resist the
flow, Brinkman's drag term (Brinkman 1949) is added:

  `μ (Δu - d u + s) - ∇p = 0`,   `div u = 0`.

Here `μ` is the viscosity, `d ≥ 0` is the *drag density*, an inverse permeability with units of
inverse length squared, and `s` is the *source*, the force the cells exert besides, per unit
volume and per unit viscosity. With no cells, `d = 0` and `s = 0`, and these are the Stokes
equations.

At a wall the fluid does not slip, `u = 0`. Each port meets the condition it states: a mean
speed or a pressure.

The equations are linear in `u`, `p`, and `s`. Two flows of one device with the same viscosity
and drag therefore add to a flow, with the sources and the inflows added. This is what lets the
flow for any set of port pressures be assembled from one flow per port.

A flow here is a classical solution: `u` is twice and `p` once continuously differentiable in
`Ω`, and `u` is continuous up to the boundary.
-/

@[expose] public section

open Laplacian MeasureTheory
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator

open Numerics

/-- **The Stokes-Brinkman equations** (Brinkman 1949) in a region `Ω`:
`μ (Δu - d u + s) - ∇p = 0` and `div u = 0` at every point of `Ω`. -/
structure IsStokesBrinkman (Ω : Set ℝ³) (μ : ℝ) (d : ℝ³ → ℝ) (s u : ℝ³ → ℝ³) (p : ℝ³ → ℝ) :
    Prop where
  /-- the balance of momentum -/
  momentum : ∀ x ∈ Ω, μ • (Δ u x - d x • u x + s x) - ∇ p x = 0
  /-- the fluid is incompressible -/
  incompressible : ∀ x ∈ Ω, div u x = 0

/-- **Stokes-Brinkman flow** (Brinkman 1949). A velocity `u` and pressure `p` in a device with
`μ (Δu - d u + s) - ∇p = 0` and `div u = 0`, no slip at the wall, and each port meeting its
condition. -/
structure StokesBrinkmanFlow {σ : Type*} (device : Device σ) where
  /-- `μ`, the viscosity -/
  μ : ℝ
  /-- `d`, the drag density of the cells and of any porous region -/
  d : ℝ³ → ℝ
  /-- `s`, the force the cells exert besides, per unit volume and viscosity -/
  s : ℝ³ → ℝ³
  /-- `u`, the velocity -/
  u : ℝ³ → ℝ³
  /-- `p`, the pressure -/
  p : ℝ³ → ℝ
  /-- what each port holds -/
  condition : σ → PortCondition
  /-- the fluid is viscous -/
  μ_pos : 0 < μ
  /-- drag resists the flow -/
  d_nonneg : ∀ x, 0 ≤ d x
  /-- `u` is twice continuously differentiable in `Ω` -/
  smooth_u : ContDiffOn ℝ 2 u device.Ω
  /-- `p` is continuously differentiable in `Ω` -/
  smooth_p : ContDiffOn ℝ 1 p device.Ω
  /-- `u` is continuous up to the boundary -/
  continuous_u : ContinuousOn u (closure device.Ω)
  /-- the balance of momentum, `μ (Δu - d u + s) - ∇p = 0` -/
  momentum : ∀ x ∈ device.Ω, μ • (Δ u x - d x • u x + s x) - ∇ p x = 0
  /-- the fluid is incompressible, `div u = 0` -/
  incompressible : ∀ x ∈ device.Ω, div u x = 0
  /-- the fluid does not slip at the wall -/
  no_slip : ∀ x ∈ device.wall, u x = 0
  /-- each port meets its condition -/
  at_port : ∀ i, device.Meets i u p (condition i)

namespace StokesBrinkmanFlow

variable {σ : Type*} {device : Device σ}

/-- The velocity and pressure of a flow satisfy the Stokes-Brinkman equations in the device. -/
theorem isStokesBrinkman (flow : StokesBrinkmanFlow device) :
    IsStokesBrinkman device.Ω flow.μ flow.d flow.s flow.u flow.p :=
  ⟨flow.momentum, flow.incompressible⟩

/-- **Flows superpose.** For two flows of one device with the same viscosity and drag, the sums
of their velocities, pressures, and sources satisfy the balance of momentum. -/
theorem momentum_add (a b : StokesBrinkmanFlow device) (same_μ : a.μ = b.μ)
    (same_d : a.d = b.d) :
    ∀ x ∈ device.Ω,
      a.μ • (Δ (a.u + b.u) x - a.d x • (a.u + b.u) x + (a.s + b.s) x) - ∇ (a.p + b.p) x = 0 := by
  intro x x_in_Ω
  have near_x : device.Ω ∈ nhds x := device.open_Ω.mem_nhds x_in_Ω
  have laplacian_sum : Δ (a.u + b.u) x = Δ a.u x + Δ b.u x :=
    (a.smooth_u.contDiffAt near_x).laplacian_add (b.smooth_u.contDiffAt near_x)
  have gradient_a :=
    ((a.smooth_p.contDiffAt near_x).differentiableAt one_ne_zero).hasGradientAt
  have gradient_b :=
    ((b.smooth_p.contDiffAt near_x).differentiableAt one_ne_zero).hasGradientAt
  have gradient_sum : ∇ (a.p + b.p) x = ∇ a.p x + ∇ b.p x := by
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hasGradientAt_iff_hasFDerivAt.mp gradient_a).add
      (hasGradientAt_iff_hasFDerivAt.mp gradient_b)
  have momentum_a := a.momentum x x_in_Ω
  have momentum_b := b.momentum x x_in_Ω
  rw [← same_μ, ← same_d] at momentum_b
  have split : a.μ • (Δ (a.u + b.u) x - a.d x • (a.u + b.u) x + (a.s + b.s) x) -
      ∇ (a.p + b.p) x =
      (a.μ • (Δ a.u x - a.d x • a.u x + a.s x) - ∇ a.p x) +
        (a.μ • (Δ b.u x - a.d x • b.u x + b.s x) - ∇ b.p x) := by
    rw [laplacian_sum, gradient_sum]
    simp only [Pi.add_apply]
    module
  rw [split, momentum_a, momentum_b, add_zero]

/-- **Inflows add.** The inflow of a sum of flows through a port is the sum of their inflows,
where each can be integrated over the port. -/
theorem inflow_add (a b : StokesBrinkmanFlow device) (i : σ)
    (integrable_a : IntegrableOn (fun x => ⟪a.u x, -device.n x⟫) (device.port i) device.area)
    (integrable_b : IntegrableOn (fun x => ⟪b.u x, -device.n x⟫) (device.port i) device.area) :
    device.inflow i (a.u + b.u) = device.inflow i a.u + device.inflow i b.u := by
  unfold Device.inflow
  rw [← integral_add integrable_a integrable_b]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, inner_add_left]

/-- **What leaves a device is what entered.** In a regular device the velocity of a flow carries
no net volume through the boundary. -/
theorem integral_boundary_eq_zero (flow : StokesBrinkmanFlow device) (regular : device.IsRegular) :
    ∫ x, ⟪flow.u x, device.n x⟫ ∂device.area = 0 := by
  have measurable : MeasurableSet device.Ω := device.open_Ω.measurableSet
  have no_divergence : Set.EqOn (fun x => div flow.u x) (fun _ => (0 : ℝ)) device.Ω :=
    fun x x_in_Ω => flow.incompressible x x_in_Ω
  have integrable : IntegrableOn (fun x => div flow.u x) device.Ω :=
    (integrableOn_zero).congr_fun no_divergence.symm measurable
  have theorem_ := regular flow.u (flow.smooth_u.of_le (by norm_num)) flow.continuous_u integrable
  rw [← theorem_, setIntegral_congr_fun measurable no_divergence]
  simp

end StokesBrinkmanFlow

end MicroSimulator
