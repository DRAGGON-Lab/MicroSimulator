module

public import MicroSimulator.Flow.Drag /- DragBalance -/
public import Mathlib.Topology.Algebra.Order.Field /- tendsto_const_div_atTop -/

/-!
# The mobility of a cell

A rod is symmetric about its axis `p`. What resists its motion, and the motion a force gives it,
are therefore each two numbers, one along the axis and one across it:

  `axial p a c w = a ⟪p, w⟫ p + c (w - ⟪p, w⟫ p)`.

Translation and rotation both have this form. A force `F` moves a cell at `axial p m_along
m_across F`, and a torque `T` turns it at `axial p m_spin m_tumble T`; the four numbers are the
cell's *mobilities*.

Such a map is symmetric, and where its two numbers are not negative it does no negative work.
Contact rests on these two facts: they make the separation of a system of contacts symmetric and
positive semidefinite (`Contact.Rows`).

## What resists a cell

The fluid resists with the drags `ζ_along` and `ζ_across` to translation, and `ζ_spin` and
`ζ_tumble` to rotation (`Drag.Spheroid`, `Drag.Crowded`). A surface that presses on the cell adds
a friction `s` per unit speed, spread evenly along the cell's length. It resists translation by
`s` in every direction, and rotation by the second moments of a solid cylinder of length `L` and
radius `r`,

  `s r² / 2` about the axis and `s (L² + 3 r²) / 12` across it.

Each mobility is one over the sum of what resists that motion. So the velocity of a cell under a
contact force is the solution of the balance of forces in `Flow.Drag`, and its angular velocity
solves the same balance for torques.

## A cell that a surface presses

Fluid moving at `U` along the axis carries a cell along at `ζ U / (s + ζ)`. The share falls as
the friction rises and tends to zero, so a surface that presses hard enough holds a cell against
any flow.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **A map symmetric about an axis**: `a` times the part of `w` along `p` and `c` times the part
across it. -/
noncomputable def axial (p : ℝ³) (a c : ℝ) : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun w := a • ⟪p, w⟫ • p + c • (w - ⟪p, w⟫ • p)
  map_add' w w' := by
    rw [inner_add_right]
    module
  map_smul' k w := by
    rw [real_inner_smul_right, RingHom.id_apply]
    module

section Axial

variable {p w w' : ℝ³} {a a' c c' : ℝ}

/-- The map in its terms. -/
theorem axial_apply : axial p a c w = a • ⟪p, w⟫ • p + c • (w - ⟪p, w⟫ • p) :=
  rfl

/-- The work of one vector against the image of another. -/
theorem inner_axial :
    ⟪w', axial p a c w⟫ = c * ⟪w', w⟫ + (a - c) * (⟪p, w'⟫ * ⟪p, w⟫) := by
  rw [axial_apply]
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_comm p w']
  ring

/-- **The map is symmetric.** -/
theorem inner_axial_comm : ⟪w', axial p a c w⟫ = ⟪w, axial p a c w'⟫ := by
  rw [inner_axial, inner_axial, real_inner_comm w w']
  ring

/-- **The map does no negative work**, where its two numbers are not negative and its axis is no
longer than one. -/
theorem inner_axial_self_nonneg (short : ‖p‖ ≤ 1) (a_nonneg : 0 ≤ a) (c_nonneg : 0 ≤ c) :
    0 ≤ ⟪w, axial p a c w⟫ := by
  have aligned : |⟪p, w⟫| ≤ ‖w‖ :=
    (abs_real_inner_le_norm p w).trans (mul_le_of_le_one_left (norm_nonneg w) short)
  have square_le : ⟪p, w⟫ * ⟪p, w⟫ ≤ ⟪w, w⟫ := by
    rw [real_inner_self_eq_norm_sq, ← abs_mul_abs_self ⟪p, w⟫, sq]
    exact mul_self_le_mul_self (abs_nonneg _) aligned
  have across := mul_nonneg c_nonneg (sub_nonneg.mpr square_le)
  have along := mul_nonneg a_nonneg (mul_self_nonneg ⟪p, w⟫)
  rw [inner_axial]
  linarith

/-- **Two maps with one axis compose by their numbers.** -/
theorem axial_axial (unit_p : ‖p‖ = 1) :
    axial p a c (axial p a' c' w) = axial p (a * a') (c * c') w := by
  have pp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, unit_p, one_pow]
  have along : ⟪p, axial p a' c' w⟫ = a' * ⟪p, w⟫ := by
    rw [inner_axial, pp]
    ring
  rw [axial_apply, along, axial_apply, axial_apply]
  module

/-- Two ones are the identity. -/
theorem axial_one : axial p 1 1 w = w := by
  rw [axial_apply]
  module

/-- Two maps with one axis add by their numbers. -/
theorem axial_add_axial : axial p a c w + axial p a' c' w = axial p (a + a') (c + c') w := by
  simp only [axial_apply]
  module

end Axial

/-- **The friction of a wall** that presses on a cell of full length `L` with the force `P`,
`κ P L / 2` for the friction `κ` per unit of length and of force. -/
def wallFriction {K : Type*} [Mul K] [Div K] [OfNat K 2] (friction L P : K) : K :=
  friction * P * L / 2

/-- **What resists a cell**: its axis, the fluid's drags, and the friction of the surfaces that
press on it. -/
structure Resistance where
  /-- `p`, the axis of the cell -/
  p : ℝ³
  /-- `ζ_along`, the force per unit speed along the axis -/
  ζAlong : ℝ
  /-- `ζ_across`, the force per unit speed across the axis -/
  ζAcross : ℝ
  /-- `ζ_spin`, the torque per unit rate of turning about the axis -/
  ζSpin : ℝ
  /-- `ζ_tumble`, the torque per unit rate of turning across the axis -/
  ζTumble : ℝ
  /-- `s`, the friction of the surfaces that press on the cell -/
  s : ℝ
  /-- `L`, the full length of the cell -/
  L : ℝ
  /-- `r`, the radius of the cell -/
  r : ℝ
  /-- the axis is a unit vector -/
  unit_p : ‖p‖ = 1
  /-- the fluid resists motion along the axis -/
  ζAlong_pos : 0 < ζAlong
  /-- the fluid resists motion across the axis -/
  ζAcross_pos : 0 < ζAcross
  /-- the fluid resists spin about the axis -/
  ζSpin_pos : 0 < ζSpin
  /-- the fluid resists tumbling -/
  ζTumble_pos : 0 < ζTumble
  /-- friction resists motion and never drives it -/
  s_nonneg : 0 ≤ s

namespace Resistance

variable (cell : Resistance)

/-- **What resists spin**, `s r² / 2 + ζ_spin`. -/
noncomputable def spin : ℝ :=
  cell.s * cell.r ^ 2 / 2 + cell.ζSpin

/-- **What resists tumbling**, `s (L² + 3 r²) / 12 + ζ_tumble`. -/
noncomputable def tumble : ℝ :=
  cell.s * (cell.L ^ 2 + 3 * cell.r ^ 2) / 12 + cell.ζTumble

/-- **The velocity a force gives the cell.** -/
noncomputable def moved : ℝ³ →ₗ[ℝ] ℝ³ :=
  axial cell.p (1 / (cell.s + cell.ζAlong)) (1 / (cell.s + cell.ζAcross))

/-- **The angular velocity a torque gives the cell.** -/
noncomputable def turned : ℝ³ →ₗ[ℝ] ℝ³ :=
  axial cell.p (1 / cell.spin) (1 / cell.tumble)

/-- What resists spin is positive. -/
theorem spin_pos : 0 < cell.spin :=
  add_pos_of_nonneg_of_pos
    (div_nonneg (mul_nonneg cell.s_nonneg (sq_nonneg _)) (by norm_num)) cell.ζSpin_pos

/-- What resists tumbling is positive. -/
theorem tumble_pos : 0 < cell.tumble :=
  add_pos_of_nonneg_of_pos
    (div_nonneg (mul_nonneg cell.s_nonneg (by positivity)) (by norm_num)) cell.ζTumble_pos

/-- What resists motion along the axis is positive. -/
theorem along_pos : 0 < cell.s + cell.ζAlong :=
  add_pos_of_nonneg_of_pos cell.s_nonneg cell.ζAlong_pos

/-- What resists motion across the axis is positive. -/
theorem across_pos : 0 < cell.s + cell.ζAcross :=
  add_pos_of_nonneg_of_pos cell.s_nonneg cell.ζAcross_pos

/-- **The balance of forces on the cell** in fluid of velocity `u`, under contact force `F`. -/
noncomputable def balance (u F : ℝ³) : DragBalance where
  p := cell.p
  ζAlong := cell.ζAlong
  ζAcross := cell.ζAcross
  s := cell.s
  u := u
  F := F
  unit_p := cell.unit_p
  ζAlong_pos := cell.ζAlong_pos
  ζAcross_pos := cell.ζAcross_pos
  s_nonneg := cell.s_nonneg

/-- **The mobility solves the balance of forces.** The velocity of the cell is the one a contact
force gives it and the one the fluid's drag gives it, `moved F + moved (Z u)`. -/
theorem v_balance (u F : ℝ³) :
    (cell.balance u F).v = cell.moved F + cell.moved (axial cell.p cell.ζAlong cell.ζAcross u) := by
  rw [← map_add, add_comm F]
  rfl

/-- **The mobility solves the balance of torques.** Turning at `turned T + turned (Z Ω)`, the
cell is resisted by its friction and, at its rate of turning relative to the fluid's `Ω`, by the
fluid's drag, and the two together are the torque `T`. -/
theorem balance_turned (Ω T : ℝ³) :
    axial cell.p (cell.spin - cell.ζSpin) (cell.tumble - cell.ζTumble)
        (cell.turned T + cell.turned (axial cell.p cell.ζSpin cell.ζTumble Ω))
      + axial cell.p cell.ζSpin cell.ζTumble
        (cell.turned T + cell.turned (axial cell.p cell.ζSpin cell.ζTumble Ω) - Ω) = T := by
  have inverts : ∀ w, axial cell.p cell.spin cell.tumble (cell.turned w) = w := by
    intro w
    unfold turned
    rw [axial_axial cell.unit_p, mul_one_div_cancel cell.spin_pos.ne',
      mul_one_div_cancel cell.tumble_pos.ne', axial_one]
  rw [map_sub, ← add_sub_assoc, axial_add_axial, sub_add_cancel, sub_add_cancel, map_add, inverts,
    inverts, add_sub_cancel_right]

/-- **A force never moves a cell against itself.** -/
theorem inner_moved_self_nonneg (F : ℝ³) : 0 ≤ ⟪F, cell.moved F⟫ :=
  inner_axial_self_nonneg cell.unit_p.le (one_div_pos.mpr cell.along_pos).le
    (one_div_pos.mpr cell.across_pos).le

/-- **A torque never turns a cell against itself.** -/
theorem inner_turned_self_nonneg (T : ℝ³) : 0 ≤ ⟪T, cell.turned T⟫ :=
  inner_axial_self_nonneg cell.unit_p.le (one_div_pos.mpr cell.spin_pos).le
    (one_div_pos.mpr cell.tumble_pos).le

end Resistance

namespace DragBalance

variable (cell : DragBalance) {U : ℝ}

/-- **Fluid along the axis carries a cell at a share of its speed**, `ζ U / (s + ζ)`. -/
theorem v_of_flow_along (flow : cell.u = U • cell.p) (no_force : cell.F = 0) :
    cell.v = (cell.ζAlong / (cell.s + cell.ζAlong) * U) • cell.p := by
  have aligned : cell.along cell.u = cell.u := by
    unfold along
    rw [flow, real_inner_smul_right, cell.inner_p_p, mul_one]
  have none_across : cell.across cell.u = 0 := by
    unfold across
    rw [aligned, sub_self]
  unfold v
  rw [no_force, add_zero, along_Z, across_Z, none_across, aligned, flow]
  module

/-- **The share falls to zero as the friction rises**, so a surface that presses hard enough
holds a cell against any flow. -/
theorem tendsto_share_atTop (ζ : ℝ) : Tendsto (fun s : ℝ => ζ / (s + ζ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)

/-- **More friction, a smaller share.** -/
theorem share_le_share {ζ s s' : ℝ} (ζ_pos : 0 < ζ) (s_nonneg : 0 ≤ s) (more : s ≤ s') :
    ζ / (s' + ζ) ≤ ζ / (s + ζ) :=
  div_le_div_of_nonneg_left ζ_pos.le (by linarith) (by linarith)

end DragBalance

end MicroSimulator
