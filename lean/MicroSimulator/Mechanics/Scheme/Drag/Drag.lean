module

public import MicroSimulator.Cells.Rod /- Rod, capsuleVolume -/
public import MicroSimulator.Flow.Model.Drag /- DragBalance -/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real /- x ^ (1/3) -/

/-!
# The drag the contact step gives a cell

Before each contact solve, a kernel sets what resists the motion of every cell: the drag of open
fluid on its shape, what a crowd of other cells adds, and the friction of the surfaces that press
on it. `Model/Flow/Drag` states the balance these enter. This module states the numbers as the
kernel computes them.

## A cell among others

In a bed of cells at volume fraction `ϕ`, a sphere's drag rises by the factor
`1 + k ϕ / (1 - ϕ)³`. The kernel receives the *crowding* `k ϕ / (1 - ϕ)³` of each cell and adds
to the open drag what the bed adds to the sphere of the cell's own volume, of radius

  `R_eq = (r² (¾ l + r))^{1/3}`,

for a rod of radius `r` and centerline `l`. That sphere has the rod's volume:
`(4/3) π R_eq³ = π r² l + (4/3) π r³`.

A rod is dragged more across its axis than along it, in a bed as in open fluid. The addition is
`(1 + 0.13 σ)` times the sphere's along the axis and `(1 + 0.72 σ)` times it across, where the
*slenderness* `σ` rises from zero for a sphere to one for a rod four widths long, and stays one
beyond. The numbers are the ratios, to the sphere's coefficient, of those Sanjeevi and Padding
(2020) fitted to beds of spherocylinders four widths long.

The addition is a sum, so a cell that nothing crowds keeps the drag of open fluid exactly.

## A cell that nothing holds

With no contact, a cell moves at the share of the fluid's velocity that the fluid's drag is of
all that resists it, separately along and across its axis:

  `v = c_across u + (c_along - c_across) ⟪p, u⟫ p`,

with the shares `c_along = ζ_along / (s + ζ_along)` and `c_across = ζ_across / (s + ζ_across)`.

This is the velocity of `DragBalance` with no contact force, written as the kernel evaluates it.

The engine computes these in `step_crowded_drag` and `step_resisted`, in
`cpp/cpu/kernels/contact_step.hpp`, `cpp/cuda/kernels/contact_step.cuh`, and
`cpp/metal/kernels/contact_step_kernels.metal`.
-/

@[expose] public section

open Real
open scoped RealInnerProductSpace

namespace MicroSimulator

open Numerics

/-- **The radius of the sphere of a rod's volume**, `R_eq = (r² (¾ l + r))^{1/3}`. -/
noncomputable def equivalentRadius (l r : ℝ) : ℝ :=
  (r ^ 2 * (3 / 4 * l + r)) ^ ((3 : ℝ)⁻¹)

/-- **The slenderness** of a rod of full length `L` and radius `r`: zero for a sphere, one for a
rod four widths long, and one beyond. -/
noncomputable def slenderness (L r : ℝ) : ℝ :=
  max 0 (min 1 ((L / (2 * r) - 1) / 3))

/-- **What a bed adds to the drag of the sphere of a rod's volume**,
`6 π μ R_eq` times the crowding. -/
noncomputable def bedDrag (μ l r crowding : ℝ) : ℝ :=
  6 * π * μ * equivalentRadius l r * crowding

/-- **The crowded drag along the axis**: the open drag plus `(1 + 0.13 σ)` times the bed's. -/
noncomputable def crowdedAlong (ζ μ l r crowding : ℝ) : ℝ :=
  ζ + (1 + 0.13 * slenderness (l + 2 * r) r) * bedDrag μ l r crowding

/-- **The crowded drag across the axis**: the open drag plus `(1 + 0.72 σ)` times the bed's. -/
noncomputable def crowdedAcross (ζ μ l r crowding : ℝ) : ℝ :=
  ζ + (1 + 0.72 * slenderness (l + 2 * r) r) * bedDrag μ l r crowding

variable {ζ μ l r crowding L : ℝ}

/-- **The equivalent sphere has the rod's volume**,
`(4/3) π R_eq³ = π r² l + (4/3) π r³`. -/
theorem equivalentRadius_volume (rod : Rod) :
    4 / 3 * π * equivalentRadius rod.l rod.r ^ 3 = rod.capsuleVolume := by
  have base_nonneg : 0 ≤ rod.r ^ 2 * (3 / 4 * rod.l + rod.r) := by
    have l_nonneg := rod.l_nonneg
    have r_pos := rod.r_pos
    positivity
  have cubed : equivalentRadius rod.l rod.r ^ 3 = rod.r ^ 2 * (3 / 4 * rod.l + rod.r) := by
    unfold equivalentRadius
    exact Real.rpow_inv_natCast_pow base_nonneg (by norm_num)
  rw [cubed]
  unfold Rod.capsuleVolume
  ring

/-- The slenderness lies between zero and one. -/
theorem slenderness_mem : 0 ≤ slenderness L r ∧ slenderness L r ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- **A sphere has no slenderness.** -/
theorem slenderness_sphere (r_pos : 0 < r) : slenderness (2 * r) r = 0 := by
  unfold slenderness
  rw [div_self (by positivity), sub_self, zero_div, min_eq_right zero_le_one, max_self]

/-- **A rod four widths long has slenderness one.** -/
theorem slenderness_four_widths (r_pos : 0 < r) : slenderness (8 * r) r = 1 := by
  have ratio : 8 * r / (2 * r) = 4 := by
    field_simp
    norm_num
  unfold slenderness
  rw [ratio]
  norm_num

/-- **A cell that nothing crowds keeps the drag of open fluid**, along its axis. -/
theorem crowdedAlong_zero : crowdedAlong ζ μ l r 0 = ζ := by
  simp [crowdedAlong, bedDrag]

/-- **A cell that nothing crowds keeps the drag of open fluid**, across its axis. -/
theorem crowdedAcross_zero : crowdedAcross ζ μ l r 0 = ζ := by
  simp [crowdedAcross, bedDrag]

/-- What a bed adds to a sphere's drag is not negative. -/
theorem bedDrag_nonneg (μ_nonneg : 0 ≤ μ) (crowding_nonneg : 0 ≤ crowding) (l_nonneg : 0 ≤ l)
    (r_nonneg : 0 ≤ r) : 0 ≤ bedDrag μ l r crowding := by
  have radius_nonneg : 0 ≤ equivalentRadius l r :=
    Real.rpow_nonneg (by positivity) _
  unfold bedDrag
  positivity

/-- **A bed adds more across a rod than along it.** -/
theorem crowdedAlong_sub_le (μ_nonneg : 0 ≤ μ) (crowding_nonneg : 0 ≤ crowding)
    (l_nonneg : 0 ≤ l) (r_nonneg : 0 ≤ r) :
    crowdedAlong ζ μ l r crowding - ζ ≤ crowdedAcross ζ μ l r crowding - ζ := by
  have bed := bedDrag_nonneg μ_nonneg crowding_nonneg l_nonneg r_nonneg
  have slender := (slenderness_mem (L := l + 2 * r) (r := r)).1
  unfold crowdedAlong crowdedAcross
  nlinarith

/-- **A crowd only adds drag.** -/
theorem le_crowdedAlong (μ_nonneg : 0 ≤ μ) (crowding_nonneg : 0 ≤ crowding) (l_nonneg : 0 ≤ l)
    (r_nonneg : 0 ≤ r) : ζ ≤ crowdedAlong ζ μ l r crowding := by
  have bed := bedDrag_nonneg μ_nonneg crowding_nonneg l_nonneg r_nonneg
  have slender := (slenderness_mem (L := l + 2 * r) (r := r)).1
  unfold crowdedAlong
  nlinarith

namespace DragBalance

variable (balance : DragBalance)

/-- **A cell that nothing holds moves at shares of the fluid's velocity**, one share along its
axis and another across it. -/
theorem v_of_no_force (no_force : balance.F = 0) :
    balance.v =
      (balance.ζAcross / (balance.s + balance.ζAcross)) • balance.u
        + ((balance.ζAlong / (balance.s + balance.ζAlong)
            - balance.ζAcross / (balance.s + balance.ζAcross)) * ⟪balance.p, balance.u⟫)
          • balance.p := by
  have split := balance.along_add_across balance.u
  have along_u : balance.along balance.u = ⟪balance.p, balance.u⟫ • balance.p := rfl
  unfold v
  rw [no_force, add_zero, balance.along_Z, balance.across_Z]
  nth_rewrite 3 [← split]
  rw [along_u] at *
  simp only [across, along] at *
  module

end DragBalance

end MicroSimulator
