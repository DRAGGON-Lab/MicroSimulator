module

public import MicroSimulator.Mechanics.Drag.Mobility /- Resistance, axial -/
public import MicroSimulator.Mechanics.Swimming /- swimming, fluidForce_swimming -/

/-!
# What a cell does to the fluid that moves it

The fluid drags a cell, and the cell holds the fluid back by as much. The cell moves by what drags
it, so what it does to the fluid depends on the velocity `u` of the fluid in two ways, at once and
through its own motion. Together they are a map of `u` that takes energy from the fluid, and a push
that `u` does not enter.

* A cell that is *held* in place resists the whole velocity by its drag, `Z u`.
* A cell that is *free* moves along but for the friction `s` of the walls that press on it. Drag and
  friction resist in series, each along the axis and across it, by `s ζ / (s + ζ)`. Where no wall
  presses on the cell it resists nothing.

The push is what the contacts and the thrust of the cell do. `Resistance.fluidForce_free` and
`Resistance.fluidForce_held` say so. That a cell takes energy from the fluid by what it resists,
`Resistance.inner_resists_nonneg`, is what gives the fluid one flow among any cells.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator.Resistance

variable (cell : Resistance)

/-- **What a cell resists of the velocity of the fluid**, one that is held in place and one that is
free. -/
noncomputable def resists (held : Prop) [Decidable held] : ℝ³ →ₗ[ℝ] ℝ³ :=
  if held then axial cell.p cell.ζAlong cell.ζAcross
  else axial cell.p (cell.s * cell.ζAlong / (cell.s + cell.ζAlong))
    (cell.s * cell.ζAcross / (cell.s + cell.ζAcross))

/-- **By this it takes energy from the fluid** or none. -/
theorem inner_resists_nonneg (held : Prop) [Decidable held] (u : ℝ³) :
    0 ≤ ⟪cell.resists held u, u⟫ := by
  have s_nonneg := cell.s_nonneg
  have along := cell.ζAlong_pos
  have across := cell.ζAcross_pos
  rw [real_inner_comm]
  unfold resists
  split_ifs
  · exact inner_axial_self_nonneg cell.unit_p.le along.le across.le
  · exact inner_axial_self_nonneg cell.unit_p.le (by positivity) (by positivity)

/-- **The push of a cell on the fluid** under the contact force `F` where it swims at the speed `w`:
what it does to fluid at rest. -/
noncomputable def pushes (held : Prop) [Decidable held] (F : ℝ³) (w : ℝ) : ℝ³ :=
  if held then (cell.ζAlong * w) • cell.p
  else cell.s • cell.moved (F + (cell.ζAlong * w) • cell.p) - F

/-- **The force of the fluid on a free cell**, which the cell returns: what it resists, and its
push. -/
theorem fluidForce_free (u F : ℝ³) (w : ℝ) :
    ((cell.balance u F).swimming w).fluidForce =
      cell.resists False u + cell.pushes False F w := by
  have thrust : axial cell.p cell.ζAlong cell.ζAcross (u + w • cell.p) =
      axial cell.p cell.ζAlong cell.ζAcross u + (cell.ζAlong * w) • cell.p := by
    rw [map_add]
    exact congrArg _ ((cell.balance u F).Z_smul_p w)
  have moves : ((cell.balance u F).swimming w).v =
      cell.moved F + cell.moved (axial cell.p cell.ζAlong cell.ζAcross (u + w • cell.p)) :=
    cell.v_balance (u + w • cell.p) F
  have series : cell.s • cell.moved (axial cell.p cell.ζAlong cell.ζAcross u) =
      cell.resists False u := by
    rw [moved, axial_axial cell.unit_p, resists, ite_eq_right not_false, axial_apply, axial_apply]
    module
  rw [DragBalance.fluidForce_swimming, moves, thrust, map_add, pushes, ite_eq_right not_false,
    map_add, ← series]
  change cell.s • _ - F = _
  module

/-- **The force of the fluid on a cell that is held in place**, which what holds it returns. -/
theorem fluidForce_held (u F : ℝ³) (w : ℝ) :
    (cell.balance u F).Z (u + w • cell.p) = cell.resists True u + cell.pushes True F w := by
  change axial cell.p cell.ζAlong cell.ζAcross (u + w • cell.p) = _
  rw [map_add, resists, pushes, ite_eq_left trivial, ite_eq_left trivial]
  exact congrArg _ ((cell.balance u F).Z_smul_p w)

end MicroSimulator.Resistance
