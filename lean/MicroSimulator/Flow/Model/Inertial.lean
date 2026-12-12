module

public import MicroSimulator.Flow.Model.StokesBrinkman /- StokesBrinkmanFlow -/
public import Mathlib.Analysis.Calculus.Deriv.Basic /- deriv -/
public import Mathlib.Analysis.Calculus.Gradient.Basic /- ∇ -/
public import Mathlib.Analysis.InnerProductSpace.Laplacian /- Δ -/

/-!
# Flow with inertia

A fluid with density `ρ` carries momentum, and its velocity obeys the incompressible
Navier-Stokes equations with the drag and the source of the device's cells:

  `ρ (∂u/∂t + ∇·(u u)) = μ (Δu - d u + s) - ∇p`,   `div u = 0`.

The *momentum flux* `∇·(u u)` is the vector whose `i`-th component is `Σ_j ∂(u_i u_j)/∂x_j`: the
rate at which the flow carries momentum out of a point.

The fluid meets the wall and the ports at every time as a Stokes-Brinkman flow does, and what each
port holds may change over time.

A fluid of zero density has no inertia, and at every time its velocity and pressure are a
Stokes-Brinkman flow of the device, `stokes`.

A flow here is a classical solution, as in `StokesBrinkman`: at each time `u` is twice and `p`
once continuously differentiable in `Ω` and `u` is continuous up to the boundary, and at each
point of `Ω` the velocity is differentiable in time.
-/

@[expose] public section

open Laplacian
open scoped Gradient

namespace MicroSimulator

open Numerics

/-- **The momentum flux**, `∇·(u u)`, with components `Σ_j ∂(u_i u_j)/∂x_j`. -/
noncomputable def momentumFlux (u : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  ∑ j, fderiv ℝ (fun y => u y j • u y) x (EuclideanSpace.single j 1)

/-- **Flow with inertia.** A velocity `u` and pressure `p` over time in a device, with
`ρ (∂u/∂t + ∇·(u u)) = μ (Δu - d u + s) - ∇p`, `div u = 0`, no slip at the wall, and each port
meeting its condition. -/
structure NavierStokesFlow {σ : Type*} (device : Device σ) where
  /-- `μ`, the viscosity -/
  μ : ℝ
  /-- `ρ`, the density -/
  ρ : ℝ
  /-- `d`, the drag density of the cells, at each time -/
  d : ℝ → ℝ³ → ℝ
  /-- `s`, the force the cells exert besides, at each time -/
  s : ℝ → ℝ³ → ℝ³
  /-- `u`, the velocity at each time -/
  u : ℝ → ℝ³ → ℝ³
  /-- `p`, the pressure at each time -/
  p : ℝ → ℝ³ → ℝ
  /-- what each port holds at each time -/
  condition : ℝ → σ → PortCondition
  /-- the fluid is viscous -/
  μ_pos : 0 < μ
  /-- the fluid has a density, which may be zero -/
  ρ_nonneg : 0 ≤ ρ
  /-- drag resists the flow -/
  d_nonneg : ∀ t x, 0 ≤ d t x
  /-- `u` is twice continuously differentiable in `Ω` at each time -/
  smooth_u : ∀ t, ContDiffOn ℝ 2 (u t) device.Ω
  /-- `p` is continuously differentiable in `Ω` at each time -/
  smooth_p : ∀ t, ContDiffOn ℝ 1 (p t) device.Ω
  /-- `u` is continuous up to the boundary at each time -/
  continuous_u : ∀ t, ContinuousOn (u t) (closure device.Ω)
  /-- `u` is differentiable in time at each point of `Ω` -/
  differentiable_u : ∀ x ∈ device.Ω, Differentiable ℝ fun t => u t x
  /-- the balance of momentum -/
  momentum : ∀ t, ∀ x ∈ device.Ω,
    ρ • (deriv (fun τ => u τ x) t + momentumFlux (u t) x) =
      μ • (Δ (u t) x - d t x • u t x + s t x) - ∇ (p t) x
  /-- the fluid is incompressible -/
  incompressible : ∀ t, ∀ x ∈ device.Ω, div (u t) x = 0
  /-- the fluid does not slip at the wall -/
  no_slip : ∀ t, ∀ x ∈ device.wall, u t x = 0
  /-- each port meets its condition at each time -/
  at_port : ∀ t i, device.Meets i (u t) (p t) (condition t i)

namespace NavierStokesFlow

variable {σ : Type*} {device : Device σ}

/-- **A fluid of zero density takes the Stokes-Brinkman flow.** Without inertia, the velocity
and pressure at every time satisfy `μ (Δu - d u + s) - ∇p = 0`. -/
theorem stokes_of_density_zero (flow : NavierStokesFlow device) (no_density : flow.ρ = 0)
    (t : ℝ) (x : ℝ³) (x_in_Ω : x ∈ device.Ω) :
    flow.μ • (Δ (flow.u t) x - flow.d t x • flow.u t x + flow.s t x) - ∇ (flow.p t) x = 0 := by
  have balance := flow.momentum t x x_in_Ω
  rw [no_density, zero_smul] at balance
  exact balance.symm

/-- **The Stokes-Brinkman flow of a fluid of zero density** at a time. -/
def stokes (flow : NavierStokesFlow device) (no_density : flow.ρ = 0) (t : ℝ) :
    StokesBrinkmanFlow device where
  μ := flow.μ
  d := flow.d t
  s := flow.s t
  u := flow.u t
  p := flow.p t
  condition := flow.condition t
  μ_pos := flow.μ_pos
  d_nonneg := flow.d_nonneg t
  smooth_u := flow.smooth_u t
  smooth_p := flow.smooth_p t
  continuous_u := flow.continuous_u t
  momentum := flow.stokes_of_density_zero no_density t
  incompressible := flow.incompressible t
  no_slip := flow.no_slip t
  at_port := flow.at_port t

end NavierStokesFlow

end MicroSimulator
