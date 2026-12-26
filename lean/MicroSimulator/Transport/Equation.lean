module

public import MicroSimulator.Foundations.Calculus /- div_gradient -/
public import MicroSimulator.Device.Basic /- Device, wall, IsRegular -/
public import Mathlib.Analysis.Calculus.Deriv.Basic /- deriv -/
public import Mathlib.Analysis.Calculus.FDeriv.Mul /- DifferentiableAt.smul -/
public import Mathlib.Analysis.Calculus.Gradient.Basic /- ∇ -/
public import Mathlib.Analysis.InnerProductSpace.Laplacian /- Δ -/

/-!
# Transport

A solute is a dissolved quantity with a concentration `c` at every point of the fluid: a
nutrient fed from an inlet, or a signal released by cells. It diffuses, is carried by the flow,
and is made and consumed:

  `∂c/∂t = D Δc - div(c u) + b - λ c + s`.

Here `D` is the diffusivity, `u` the velocity of the fluid, `b ≥ 0` a source and `λ ≥ 0` a
first-order loss rate that belong to a region of the device, and `s` the rate at which cells add
or remove the solute.

The solute moves with the flux `c u - D ∇c`. Nothing crosses a wall, so the component of the
flux along the normal vanishes there. The solute enters and leaves through the ports only.

Advection is written as the divergence of a flux, so the *amount* `∫_Ω c` changes only through
the boundary, the reactions, and the cells. `amount_balance` states this, with the *influx*
`∫_{∂Ω} ⟪D ∇c - c u, n⟫ dA` as what the boundary supplies.
-/

@[expose] public section

open Laplacian MeasureTheory
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator

/-- **Transport** of one solute through a device,
`∂c/∂t = D Δc - div(c u) + b - λ c + s`, with no flux through the wall. -/
structure Transport {σ : Type*} (device : Device σ) where
  /-- `D`, the diffusivity -/
  D : ℝ
  /-- `u`, the velocity of the fluid at each time -/
  u : ℝ → ℝ³ → ℝ³
  /-- `c`, the concentration at each time -/
  c : ℝ → ℝ³ → ℝ
  /-- `b`, the source of the device at each time -/
  b : ℝ → ℝ³ → ℝ
  /-- `λ`, the loss rate of the device at each time -/
  lam : ℝ → ℝ³ → ℝ
  /-- `s`, the rate at which cells add the solute, negative where they remove it -/
  s : ℝ → ℝ³ → ℝ
  /-- the solute spreads and never gathers; one that does not diffuse has `D = 0` -/
  D_nonneg : 0 ≤ D
  /-- a source adds -/
  b_nonneg : ∀ t x, 0 ≤ b t x
  /-- a loss removes -/
  lam_nonneg : ∀ t x, 0 ≤ lam t x
  /-- the transport equation -/
  equation : ∀ t, ∀ x ∈ device.Ω,
    deriv (fun τ => c τ x) t =
      D * Δ (c t) x - div (fun y => c t y • u t y) x + b t x - lam t x * c t x + s t x
  /-- nothing crosses the wall -/
  no_flux : ∀ t, ∀ x ∈ device.wall, ⟪D • ∇ (c t) x - c t x • u t x, device.n x⟫ = 0

namespace Transport

variable {σ : Type*} {device : Device σ} (transport : Transport device)

/-- **The amount** of solute in the device at time `t`, `∫_Ω c`. -/
noncomputable def amount (t : ℝ) : ℝ :=
  ∫ x in device.Ω, transport.c t x

/-- **The influx** at time `t`, `∫_{∂Ω} ⟪D ∇c - c u, n⟫ dA`: what enters through the boundary per
unit time, by diffusion and by flow. -/
noncomputable def influx (t : ℝ) : ℝ :=
  ∫ x, ⟪transport.D • ∇ (transport.c t) x - transport.c t x • transport.u t x, device.n x⟫
    ∂device.area

/-- **The supply**, `D ∇c - c u`: the negative of the flux of the solute, so that its divergence
is the rate at which transport adds solute at a point. -/
noncomputable def supply (t : ℝ) (x : ℝ³) : ℝ³ :=
  transport.D • ∇ (transport.c t) x - transport.c t x • transport.u t x

/-- **Transport is the divergence of the supply**, `div (D ∇c - c u) = D Δc - div (c u)`, where
the concentration is twice continuously differentiable and the velocity differentiable. -/
theorem div_supply {t : ℝ} {x : ℝ³} (smooth_c : ContDiffAt ℝ 2 (transport.c t) x)
    (differentiable_u : DifferentiableAt ℝ (transport.u t) x) :
    div (transport.supply t) x =
      transport.D * Δ (transport.c t) x - div (fun y => transport.c t y • transport.u t y) x := by
  have differentiable_gradient := differentiableAt_gradient smooth_c
  have differentiable_c : DifferentiableAt ℝ (transport.c t) x :=
    smooth_c.differentiableAt (by norm_num)
  have diffusive : DifferentiableAt ℝ (fun y => transport.D • ∇ (transport.c t) y) x :=
    differentiable_gradient.const_smul transport.D
  have advective : DifferentiableAt ℝ (fun y => transport.c t y • transport.u t y) x :=
    DifferentiableAt.smul differentiable_c differentiable_u
  unfold supply
  rw [div_sub diffusive advective, div_const_smul transport.D differentiable_gradient,
    div_gradient smooth_c]

/-- **The balance of amount.** In a regular device, the amount of solute changes only by what
enters through the boundary, what the device's reactions make and remove, and what the cells
add. The hypotheses are those under which each step is calculus: the fields are smooth enough,
the integrals exist, and the derivative of the amount is the integral of the rate of change. -/
theorem amount_balance (regular : device.IsRegular) (t : ℝ)
    (smooth_c : ContDiffOn ℝ 2 (transport.c t) device.Ω)
    (differentiable_u : DifferentiableOn ℝ (transport.u t) device.Ω)
    (smooth_supply : ContDiffOn ℝ 1 (transport.supply t) device.Ω)
    (continuous_supply : ContinuousOn (transport.supply t) (closure device.Ω))
    (integrable_divergence : IntegrableOn (fun x => div (transport.supply t) x) device.Ω)
    (integrable_reactions : IntegrableOn
      (fun x => transport.b t x - transport.lam t x * transport.c t x + transport.s t x) device.Ω)
    (interchange : deriv transport.amount t =
      ∫ x in device.Ω, deriv (fun τ => transport.c τ x) t) :
    deriv transport.amount t =
      transport.influx t +
        ∫ x in device.Ω, transport.b t x - transport.lam t x * transport.c t x +
          transport.s t x := by
  have measurable : MeasurableSet device.Ω := device.open_Ω.measurableSet
  have pointwise : Set.EqOn (fun x => deriv (fun τ => transport.c τ x) t)
      (fun x => div (transport.supply t) x +
        (transport.b t x - transport.lam t x * transport.c t x + transport.s t x)) device.Ω := by
    intro x x_in_Ω
    have near_x : device.Ω ∈ nhds x := device.open_Ω.mem_nhds x_in_Ω
    have divergence := transport.div_supply (smooth_c.contDiffAt near_x)
      ((differentiable_u x x_in_Ω).differentiableAt near_x)
    have equation := transport.equation t x x_in_Ω
    simp only [equation, divergence]
    ring
  have theorem_ := regular (transport.supply t) smooth_supply continuous_supply
    integrable_divergence
  rw [interchange, setIntegral_congr_fun measurable pointwise,
    integral_add integrable_divergence integrable_reactions, theorem_]
  rfl

end Transport

end MicroSimulator
