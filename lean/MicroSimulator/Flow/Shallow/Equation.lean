module

public import MicroSimulator.Foundations.Calculus /- ℝ², div -/
public import Mathlib.Analysis.Calculus.Gradient.Basic /- ∇ -/

/-!
# Shallow flow

A shallow device is a thin gap of varying height `H` over a plane. Across such a gap the velocity
is the parabola of flow between parallel plates, and averaging it over the gap leaves one
pressure `p` for each point of the plane. The *mobility* of a gap of height `H` in fluid of
viscosity `μ` is

  `m = H² / (12μ)`,

and the flux through the whole depth is

  `q = -H m ∇p`,   `div q = 0`.

The *conductance* `H m = H³ / (12μ)` goes as the cube of the height, so a small change in the gap
moves a large share of the flow from one passage to another.

Cells in the gap resist the flow. Where they stand alike at every height, with the drag density
`d`, the mobility falls to

  `m = (H² / (12μ)) / (1 + H² d / 12)`.

What the cells exert besides their drag, the source `s` of `Stokes.Equation`, drives the fluid
beside the gradient of the pressure, and the flux is

  `q = -H m (∇p - μ s)`.

This is a lubrication closure (Squires and Quake 2005). It averages across the gap and leaves out
the viscous stresses within the plane, so it describes devices that are shallow and whose
geometry varies slowly. Where cells stand at some heights and not at others, the pressure varies
over the depth too, and `Crowded` gives the flow among them.

A flow here is a classical solution: the pressure and the flux are differentiable over the plane the
fluid covers, so the gradient and the divergence are those of the fields.
-/

@[expose] public section

open scoped Gradient

namespace MicroSimulator

/-- **The mobility** at a place in a gap of height `H` in fluid of viscosity `μ`, with drag density
`d` there: `m = (H² / (12μ)) / (1 + H² d / 12)`. -/
noncomputable def shallowMobility (μ H d : ℝ) : ℝ :=
  H ^ 2 / (12 * μ) / (1 + H ^ 2 * d / 12)

/-- **The flux through the depth**, `-H m (∇p - μ s)`, of a gap of height `H` with drag density `d`
and source `s` under the pressure `p`. -/
noncomputable def shallowFlux (μ : ℝ) (H d : ℝ² → ℝ) (s : ℝ² → ℝ²) (p : ℝ² → ℝ) (x : ℝ²) : ℝ² :=
  -(H x * shallowMobility μ (H x) (d x)) • (∇ p x - μ • s x)

/-- **Shallow flow** (Squires and Quake 2005). One pressure `p` for each point of the plane, in a
gap of height `H`, with flux `q = -H m (∇p - μ s)` and `div q = 0`. -/
structure ShallowFlow where
  /-- `Ω`, the part of the plane the fluid covers -/
  Ω : Set ℝ²
  /-- `μ`, the viscosity -/
  μ : ℝ
  /-- `H`, the height of the gap -/
  H : ℝ² → ℝ
  /-- `d`, the drag density of the cells, alike at every height -/
  d : ℝ² → ℝ
  /-- `s`, the force the cells exert besides, per unit volume and viscosity, alike at every
  height -/
  s : ℝ² → ℝ²
  /-- `p`, the pressure -/
  p : ℝ² → ℝ
  /-- `Ω` is open -/
  open_Ω : IsOpen Ω
  /-- the fluid is viscous -/
  μ_pos : 0 < μ
  /-- the gap is open -/
  H_pos : ∀ x ∈ Ω, 0 < H x
  /-- drag resists the flow -/
  d_nonneg : ∀ x, 0 ≤ d x
  /-- `p` is differentiable in `Ω` -/
  differentiable_p : DifferentiableOn ℝ p Ω
  /-- `q` is differentiable in `Ω` -/
  differentiable_q : DifferentiableOn ℝ (shallowFlux μ H d s p) Ω
  /-- volume is conserved, `div q = 0` -/
  conserves : ∀ x ∈ Ω, div (shallowFlux μ H d s p) x = 0

namespace ShallowFlow

variable (flow : ShallowFlow)

/-- **The mobility** at each point, `m`. -/
noncomputable def m (x : ℝ²) : ℝ :=
  shallowMobility flow.μ (flow.H x) (flow.d x)

/-- **The flux** through the depth at each point, `q = -H m (∇p - μ s)`. -/
noncomputable def q : ℝ² → ℝ² :=
  shallowFlux flow.μ flow.H flow.d flow.s flow.p

/-- **Without a push of the cells the flux follows the pressure**, `q = -H m ∇p`. -/
theorem q_eq_of_no_push {x : ℝ²} (no_push : flow.s x = 0) :
    flow.q x = -(flow.H x * flow.m x) • ∇ flow.p x := by
  simp [q, shallowFlux, m, no_push]

end ShallowFlow

variable {μ H d : ℝ}

/-- **Conductance goes as the cube of the gap.** Without drag, `H m = H³ / (12μ)`. -/
theorem conductance_cubic : H * shallowMobility μ H 0 = H ^ 3 / (12 * μ) := by
  unfold shallowMobility
  simp only [mul_zero, zero_div, add_zero, div_one]
  ring

/-- **Drag only lowers the mobility.** -/
theorem shallowMobility_le (μ_pos : 0 < μ) (d_nonneg : 0 ≤ d) :
    shallowMobility μ H d ≤ shallowMobility μ H 0 := by
  have open_mobility_nonneg : 0 ≤ H ^ 2 / (12 * μ) := by positivity
  have one_le_resistance : 1 ≤ 1 + H ^ 2 * d / 12 := by
    have added_nonneg : 0 ≤ H ^ 2 * d / 12 := by positivity
    linarith
  unfold shallowMobility
  simp only [mul_zero, zero_div, add_zero, div_one]
  exact div_le_self open_mobility_nonneg one_le_resistance

/-- **Two passages share the flux as the cubes of their gaps.** Under one pressure gradient `G`,
a passage of gap `H₁` beside one of gap `H₂` carries the share `H₁³ / (H₁³ + H₂³)`. -/
theorem flux_share_cubic {H₁ H₂ G : ℝ} (μ_ne_zero : μ ≠ 0) :
    H₁ * shallowMobility μ H₁ 0 * G /
        (H₁ * shallowMobility μ H₁ 0 * G + H₂ * shallowMobility μ H₂ 0 * G) =
      H₁ ^ 3 * G / (H₁ ^ 3 * G + H₂ ^ 3 * G) := by
  rw [conductance_cubic, conductance_cubic]
  have scaled : ∀ H : ℝ, H ^ 3 / (12 * μ) * G = H ^ 3 * G / (12 * μ) := fun H => by ring
  rw [scaled, scaled, ← add_div, div_div_div_cancel_right₀ (by positivity)]

end MicroSimulator
