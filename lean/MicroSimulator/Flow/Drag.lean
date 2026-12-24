module

public import MicroSimulator.Foundations.Calculus /- ℝ³ -/

/-!
# What resists a cell

Two things resist the motion of a cell, and they add.

The fluid drags on a rod more across its axis than along it. For drag coefficients `ζAlong` and
`ζAcross` and unit axis `p`, the *drag* of the fluid on a relative velocity `w` is

  `Z w = ζAlong ⟪p, w⟫ p + ζAcross (w - ⟪p, w⟫ p)`,

the first term acting on the part of `w` along the axis and the second on the part across it.
The coefficients are those of the prolate spheroid of the rod's length and width (Kim and
Karrila 1991).

The surfaces that press on a cell rub it, with a *friction* `s ≥ 0` that resists the cell's own
velocity.

A cell in fluid of velocity `u`, with force `F` from its contacts, moves at the velocity `v` that
balances

  `s v + Z (v - u) = F`.

Because `Z` acts separately along and across the axis, so does the solution: with `b = Z u + F`,

  `v = ⟪p, b⟫ p / (s + ζAlong) + (b - ⟪p, b⟫ p) / (s + ζAcross)`.

A force therefore moves a rod further along its axis than across it. Without contact and
without friction the cell moves with the fluid. The fluid exerts the force `Z (u - v)` on the
cell, which is zero for a cell that moves with it and the drag of the whole flow, `Z u`, for a
cell that is held still.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **The balance of forces on a cell.** A rod of unit axis `p`, with fluid drag `ζAlong` and
`ζAcross`, surface friction `s`, in fluid of velocity `u`, under contact force `F`. -/
structure DragBalance where
  /-- `p`, the axis of the rod -/
  p : ℝ³
  /-- `ζAlong`, the fluid's drag along the axis -/
  ζAlong : ℝ
  /-- `ζAcross`, the fluid's drag across the axis -/
  ζAcross : ℝ
  /-- `s`, the friction of the surfaces that press on the cell -/
  s : ℝ
  /-- `u`, the velocity of the fluid at the cell -/
  u : ℝ³
  /-- `F`, the force of the cell's contacts -/
  F : ℝ³
  /-- the axis is a unit vector -/
  unit_p : ‖p‖ = 1
  /-- the fluid resists motion along the axis -/
  ζAlong_pos : 0 < ζAlong
  /-- the fluid resists motion across the axis -/
  ζAcross_pos : 0 < ζAcross
  /-- friction resists motion and never drives it -/
  s_nonneg : 0 ≤ s

namespace DragBalance

variable (balance : DragBalance)

/-- **The part of `w` along the axis**, `⟪p, w⟫ p`. -/
noncomputable def along (w : ℝ³) : ℝ³ :=
  ⟪balance.p, w⟫ • balance.p

/-- **The part of `w` across the axis**, `w - ⟪p, w⟫ p`. -/
noncomputable def across (w : ℝ³) : ℝ³ :=
  w - balance.along w

/-- **The fluid's drag** (Kim and Karrila 1991), `Z w = ζAlong ⟪p, w⟫ p + ζAcross (w - ⟪p, w⟫ p)`,
on a relative velocity `w`. -/
noncomputable def Z (w : ℝ³) : ℝ³ :=
  balance.ζAlong • balance.along w + balance.ζAcross • balance.across w

/-- **The mean drag**, a third of the trace of the fluid's drag, `(ζAlong + 2 ζAcross) / 3`: the
drag of the fluid on the cell averaged over the directions of the relative velocity. -/
noncomputable def meanDrag : ℝ :=
  (balance.ζAlong + 2 * balance.ζAcross) / 3

/-- **The mean drag is positive.** -/
theorem meanDrag_pos : 0 < balance.meanDrag := by
  have along := balance.ζAlong_pos
  have across := balance.ζAcross_pos
  unfold meanDrag
  positivity

/-- **The velocity of the cell**, the solution `v` of `s v + Z (v - u) = F`. -/
noncomputable def v : ℝ³ :=
  (1 / (balance.s + balance.ζAlong)) • balance.along (balance.Z balance.u + balance.F) +
    (1 / (balance.s + balance.ζAcross)) • balance.across (balance.Z balance.u + balance.F)

/-- **The fluid's force on the cell**, `Z (u - v)`. -/
noncomputable def fluidForce : ℝ³ :=
  balance.Z (balance.u - balance.v)

/-- `⟪p, p⟫ = 1` -/
theorem inner_p_p : ⟪balance.p, balance.p⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, balance.unit_p, one_pow]

/-- A vector is its part along the axis plus its part across it. -/
theorem along_add_across (w : ℝ³) : balance.along w + balance.across w = w := by
  simp [across]

/-- The part along the axis is linear. -/
theorem along_add (w w' : ℝ³) : balance.along (w + w') = balance.along w + balance.along w' := by
  simp [along, inner_add_right, add_smul]

/-- The part along the axis is linear. -/
theorem along_sub (w w' : ℝ³) : balance.along (w - w') = balance.along w - balance.along w' := by
  simp [along, inner_sub_right, sub_smul]

/-- The part along the axis is linear. -/
theorem along_smul (k : ℝ) (w : ℝ³) : balance.along (k • w) = k • balance.along w := by
  simp [along, inner_smul_right, mul_smul]

/-- Taking the part along the axis twice changes nothing. -/
theorem along_along (w : ℝ³) : balance.along (balance.along w) = balance.along w := by
  simp [along, inner_smul_right, balance.unit_p]

/-- The part across the axis has no part along it. -/
theorem along_across (w : ℝ³) : balance.along (balance.across w) = 0 := by
  simp [across, along_sub, along_along]

/-- The drag acts on the part along the axis with `ζAlong`. -/
theorem along_Z (w : ℝ³) : balance.along (balance.Z w) = balance.ζAlong • balance.along w := by
  simp [Z, along_add, along_smul, along_along, along_across]

/-- The drag acts on the part across the axis with `ζAcross`. -/
theorem across_Z (w : ℝ³) :
    balance.across (balance.Z w) = balance.ζAcross • balance.across w := by
  have along_Z := balance.along_Z w
  unfold across at along_Z ⊢
  rw [along_Z]
  simp only [Z, across]
  module

/-- The drag is linear. -/
theorem Z_sub (w w' : ℝ³) : balance.Z (w - w') = balance.Z w - balance.Z w' := by
  simp only [Z, across, along_sub]
  module

/-- The part of the velocity along the axis. -/
theorem along_v :
    balance.along balance.v =
      (1 / (balance.s + balance.ζAlong)) • balance.along (balance.Z balance.u + balance.F) := by
  simp [v, along_add, along_smul, along_along, along_across]

/-- **The velocity balances the forces**, `s v + Z (v - u) = F`. -/
theorem balance_v :
    balance.s • balance.v + balance.Z (balance.v - balance.u) = balance.F := by
  have along_pos : balance.s + balance.ζAlong ≠ 0 :=
    (add_pos_of_nonneg_of_pos balance.s_nonneg balance.ζAlong_pos).ne'
  have across_pos : balance.s + balance.ζAcross ≠ 0 :=
    (add_pos_of_nonneg_of_pos balance.s_nonneg balance.ζAcross_pos).ne'
  set b := balance.Z balance.u + balance.F with b_def
  have along_v : balance.along balance.v = (1 / (balance.s + balance.ζAlong)) • balance.along b :=
    balance.along_v
  have across_v :
      balance.across balance.v = (1 / (balance.s + balance.ζAcross)) • balance.across b := by
    unfold across at ⊢
    rw [along_v]
    simp only [v, across, ← b_def]
    module
  have split_v := balance.along_add_across balance.v
  have split_b := balance.along_add_across b
  have along_term : (balance.s + balance.ζAlong) • balance.along balance.v = balance.along b := by
    rw [along_v, smul_smul, mul_one_div_cancel along_pos, one_smul]
  have across_term :
      (balance.s + balance.ζAcross) • balance.across balance.v = balance.across b := by
    rw [across_v, smul_smul, mul_one_div_cancel across_pos, one_smul]
  have left_side : balance.s • balance.v + balance.Z balance.v =
      (balance.s + balance.ζAlong) • balance.along balance.v +
        (balance.s + balance.ζAcross) • balance.across balance.v := by
    nth_rewrite 1 [← split_v]
    simp only [Z]
    module
  rw [Z_sub]
  have sum : balance.s • balance.v + balance.Z balance.v = b := by
    rw [left_side, along_term, across_term, split_b]
  have regrouped : balance.s • balance.v + (balance.Z balance.v - balance.Z balance.u) =
      balance.s • balance.v + balance.Z balance.v - balance.Z balance.u := by
    module
  rw [regrouped, sum, b_def]
  module

/-- **The balance has one solution.** A velocity `w` with `s w + Z (w - u) = F` is `v`. -/
theorem eq_v_of_balance (w : ℝ³)
    (balanced : balance.s • w + balance.Z (w - balance.u) = balance.F) : w = balance.v := by
  have along_pos : 0 < balance.s + balance.ζAlong :=
    add_pos_of_nonneg_of_pos balance.s_nonneg balance.ζAlong_pos
  have across_pos : 0 < balance.s + balance.ζAcross :=
    add_pos_of_nonneg_of_pos balance.s_nonneg balance.ζAcross_pos
  have balanced_v := balance.balance_v
  set e := w - balance.v with e_def
  have difference : balance.s • e + balance.Z e = 0 := by
    have subtracted : balance.s • w + balance.Z (w - balance.u) -
        (balance.s • balance.v + balance.Z (balance.v - balance.u)) = 0 := by
      rw [balanced, balanced_v, sub_self]
    rw [Z_sub, Z_sub] at subtracted
    rw [e_def, Z_sub]
    rw [← subtracted]
    module
  have along_zero : balance.along e = 0 := by
    have taken := congrArg balance.along difference
    rw [along_add, along_smul, along_Z, ← add_smul] at taken
    have zero : balance.along (0 : ℝ³) = 0 := by simp [along]
    rw [zero] at taken
    exact (smul_eq_zero.mp taken).resolve_left along_pos.ne'
  have across_zero : balance.across e = 0 := by
    have split : balance.s • e + balance.Z e =
        (balance.s + balance.ζAlong) • balance.along e +
          (balance.s + balance.ζAcross) • balance.across e := by
      nth_rewrite 1 [← balance.along_add_across e]
      simp only [Z]
      module
    rw [split, along_zero, smul_zero, zero_add] at difference
    exact (smul_eq_zero.mp difference).resolve_left across_pos.ne'
  have e_zero : e = 0 := by
    rw [← balance.along_add_across e, along_zero, across_zero, add_zero]
  exact sub_eq_zero.mp e_zero

/-- **A free cell moves with the fluid.** With no contact force and no friction, `v = u`. -/
theorem v_eq_u_of_free (no_force : balance.F = 0) (no_friction : balance.s = 0) :
    balance.v = balance.u := by
  symm
  apply balance.eq_v_of_balance
  simp [no_force, no_friction, Z, along, across]

/-- **The contacts and the friction carry the fluid's force**, `Z (u - v) = s v - F`. -/
theorem fluidForce_eq : balance.fluidForce = balance.s • balance.v - balance.F := by
  have balanced := balance.balance_v
  unfold fluidForce
  rw [Z_sub] at balanced ⊢
  rw [← balanced]
  module

/-- **A cell held still feels the drag of the whole flow**, `Z u`. -/
theorem fluidForce_of_held (held : balance.v = 0) : balance.fluidForce = balance.Z balance.u := by
  simp [fluidForce, held]

end DragBalance

end MicroSimulator
