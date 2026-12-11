module

public import Numerics.Notation /- ℝ², div -/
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

Cells in the gap resist the flow. With `d` the drag density of the cells averaged over the depth,
the mobility falls to

  `m = (H² / (12μ)) / (1 + H² d / 12)`.

This is a lubrication closure (Squires and Quake 2005). It averages across the gap and leaves out
the viscous stresses within the plane, so it describes devices that are shallow and whose
geometry varies slowly.
-/

@[expose] public section

open scoped Gradient

namespace MicroSimulator

open Numerics

/-- **The mobility** of a gap of height `H` in fluid of viscosity `μ`, with drag density `d`
averaged over the depth: `m = (H² / (12μ)) / (1 + H² d / 12)`. -/
noncomputable def shallowMobility (μ H d : ℝ) : ℝ :=
  H ^ 2 / (12 * μ) / (1 + H ^ 2 * d / 12)

/-- **Shallow flow** (Squires and Quake 2005). One pressure `p` for each point of the plane, in a
gap of height `H`, with flux `q = -H m ∇p` and `div q = 0`. -/
structure ShallowFlow where
  /-- `Ω`, the part of the plane the fluid covers -/
  Ω : Set ℝ²
  /-- `μ`, the viscosity -/
  μ : ℝ
  /-- `H`, the height of the gap -/
  H : ℝ² → ℝ
  /-- `d`, the drag density of the cells, averaged over the depth -/
  d : ℝ² → ℝ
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
  /-- volume is conserved, `div q = 0` for `q = -H m ∇p` -/
  conserves : ∀ x ∈ Ω, div (fun y => -(H y * shallowMobility μ (H y) (d y)) • ∇ p y) x = 0

namespace ShallowFlow

variable (flow : ShallowFlow)

/-- **The mobility** at each point, `m`. -/
noncomputable def m (x : ℝ²) : ℝ :=
  shallowMobility flow.μ (flow.H x) (flow.d x)

/-- **The flux** through the depth at each point, `q = -H m ∇p`. -/
noncomputable def q (x : ℝ²) : ℝ² :=
  -(flow.H x * flow.m x) • ∇ flow.p x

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
