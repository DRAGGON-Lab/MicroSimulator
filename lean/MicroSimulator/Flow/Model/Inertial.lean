module

public import MicroSimulator.Device.Basic /- Device, wall -/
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

A fluid of zero density has no inertia, and at every time its velocity and pressure satisfy the
Stokes-Brinkman balance of `StokesBrinkman`.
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
`ρ (∂u/∂t + ∇·(u u)) = μ (Δu - d u + s) - ∇p`, `div u = 0`, and no slip at the wall. -/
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
  /-- the fluid is viscous -/
  μ_pos : 0 < μ
  /-- the fluid has a density, which may be zero -/
  ρ_nonneg : 0 ≤ ρ
  /-- the balance of momentum -/
  momentum : ∀ t, ∀ x ∈ device.Ω,
    ρ • (deriv (fun τ => u τ x) t + momentumFlux (u t) x) =
      μ • (Δ (u t) x - d t x • u t x + s t x) - ∇ (p t) x
  /-- the fluid is incompressible -/
  incompressible : ∀ t, ∀ x ∈ device.Ω, div (u t) x = 0
  /-- the fluid does not slip at the wall -/
  no_slip : ∀ t, ∀ x ∈ device.wall, u t x = 0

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

end NavierStokesFlow

end MicroSimulator
