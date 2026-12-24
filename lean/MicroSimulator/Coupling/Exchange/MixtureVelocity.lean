module

public import MicroSimulator.Foundations.Calculus /- div_add -/
public import Mathlib.Analysis.Calculus.Deriv.Add /- deriv_const_sub -/

/-!
# The velocity by volume

Where cells fill a fraction `ϕ` of the volume and move at velocity `v`, and the fluid between
them moves at `u_f`, the *velocity by volume* of fluid and cells together is

  `u = (1 - ϕ) u_f + ϕ v`.

This is the velocity the flow is solved for, and it has no divergence, whatever the cells do.
The reason is a balance of volume. A cell grows from the medium it takes up, at the medium's
density, so growth turns a volume of fluid into the same volume of cell. If cells gain volume at
the rate `Γ` per unit volume, then

  `∂ϕ/∂t + div(ϕ v) = Γ`,   `∂(1 - ϕ)/∂t + div((1 - ϕ) u_f) = -Γ`,

and adding the two leaves `div u = 0`.

So the continuity equation of the flow carries no term for the fluid that growing or moving cells
displace. Such a term belongs to a description whose unknown is the fluid's own flux
`(1 - ϕ) u_f`, and adding it to this one would make cells that drift with the flow disturb it.
-/

@[expose] public section

namespace MicroSimulator

/-- **The velocity by volume**, `u = (1 - ϕ) u_f + ϕ v`, of fluid at velocity `u_f` and cells at
velocity `v` that fill the fraction `ϕ` of the volume. -/
def mixtureVelocity (ϕ : ℝ) (u_f v : ℝ³) : ℝ³ :=
  (1 - ϕ) • u_f + ϕ • v

/-- **The velocity by volume has no divergence.** If cells and fluid exchange volume at equal and
opposite rates `Γ`, then `div ((1 - ϕ) u_f + ϕ v) = 0`. -/
theorem div_mixtureVelocity_eq_zero {ϕ Γ : ℝ → ℝ³ → ℝ} {u_f v : ℝ → ℝ³ → ℝ³} {t : ℝ} {x : ℝ³}
    (cells : deriv (fun τ => ϕ τ x) t + div (fun y => ϕ t y • v t y) x = Γ t x)
    (fluid : deriv (fun τ => 1 - ϕ τ x) t + div (fun y => (1 - ϕ t y) • u_f t y) x = -Γ t x)
    (differentiable_cells : DifferentiableAt ℝ (fun y => ϕ t y • v t y) x)
    (differentiable_fluid : DifferentiableAt ℝ (fun y => (1 - ϕ t y) • u_f t y) x) :
    div (fun y => mixtureVelocity (ϕ t y) (u_f t y) (v t y)) x = 0 := by
  have fluid_rate : deriv (fun τ => 1 - ϕ τ x) t = -deriv (fun τ => ϕ τ x) t :=
    deriv_const_sub 1
  have sum := div_add differentiable_fluid differentiable_cells
  unfold mixtureVelocity
  rw [sum]
  rw [fluid_rate] at fluid
  linarith

end MicroSimulator
