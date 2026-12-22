module

public import MicroSimulator.Flow.Drag /- DragBalance -/

/-!
# A cell that swims

A cell of unit axis `p` that swims pushes the fluid backward along its axis and is pushed forward
as hard. The *thrust* `ζAlong w` is the force that moves the cell at its *swimming speed* `w`
through fluid that nothing else disturbs. With friction `s`, fluid of velocity `u` and contact force
`F`, its velocity `v` balances

  `s v + Z (v - u) = F + ζAlong w p`.

Since `Z p = ζAlong p`, this is the balance of a cell that does not swim, in fluid of velocity
`u + w p`. So swimming enters the motion of a cell as a velocity of the fluid does. A wall or a
neighbor that holds the cell bears its thrust, and friction slows it.

The fluid exerts two forces on a cell that swims: its drag `Z (u - v)`, and the thrust. Their sum,
`Z (u + w p - v)`, is what the cell's friction and contacts balance. A cell that nothing touches
therefore exerts no force on the fluid however fast it swims, and a cell that a wall stops pushes
the fluid backward with its whole thrust.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator.DragBalance

variable (cell : DragBalance) (w : ℝ)

/-- **The balance of a cell that swims** at the speed `w`: that of fluid of velocity `u + w p`. -/
noncomputable def swimming : DragBalance :=
  { cell with u := cell.u + w • cell.p }

/-- The axis is all along itself. -/
theorem along_p : cell.along cell.p = cell.p := by
  rw [along, cell.inner_p_p, one_smul]

/-- **The drag on motion along the axis**, `Z (w p) = ζAlong w p`. -/
theorem Z_smul_p : cell.Z (w • cell.p) = (cell.ζAlong * w) • cell.p := by
  rw [Z, across, along_smul, along_p, sub_self, smul_zero, add_zero, smul_smul]

/-- **The velocity balances the thrust**, `s v + Z (v - u) = F + ζAlong w p`. -/
theorem balance_swimming :
    cell.s • (cell.swimming w).v + cell.Z ((cell.swimming w).v - cell.u) =
      cell.F + (cell.ζAlong * w) • cell.p := by
  have balanced : cell.s • (cell.swimming w).v
      + cell.Z ((cell.swimming w).v - (cell.u + w • cell.p)) = cell.F :=
    (cell.swimming w).balance_v
  rw [← sub_sub, Z_sub, Z_smul_p] at balanced
  rw [← balanced]
  module

/-- **A cell that nothing touches swims at its speed** through the fluid, `v = u + w p`. -/
theorem v_swimming_free (no_force : cell.F = 0) (no_friction : cell.s = 0) :
    (cell.swimming w).v = cell.u + w • cell.p := by
  refine ((cell.swimming w).eq_v_of_balance (cell.u + w • cell.p) ?_).symm
  change cell.s • _ + cell.Z (_ - (cell.u + w • cell.p)) = cell.F
  rw [no_force, no_friction, sub_self, zero_smul, zero_add]
  simp [Z, across, along]

/-- **The fluid's force on a cell that swims**, its drag and the thrust together, is what friction
and contacts balance, `s v - F`. -/
theorem fluidForce_swimming :
    (cell.swimming w).fluidForce = cell.s • (cell.swimming w).v - cell.F := by
  have balanced : cell.s • (cell.swimming w).v
      + (cell.swimming w).Z ((cell.swimming w).v - (cell.swimming w).u) = cell.F :=
    (cell.swimming w).balance_v
  rw [fluidForce, ← balanced, Z_sub, Z_sub]
  module

/-- **A cell that nothing touches exerts no force on the fluid.** -/
theorem fluidForce_swimming_free (no_force : cell.F = 0) (no_friction : cell.s = 0) :
    (cell.swimming w).fluidForce = 0 := by
  rw [fluidForce_swimming, no_force, no_friction, zero_smul, sub_zero]

/-- **What holds a cell that swims in fluid at rest bears its thrust**, `F = -ζAlong w p`. -/
theorem F_of_stalled (at_rest : cell.u = 0) (stalled : (cell.swimming w).v = 0) :
    cell.F = -((cell.ζAlong * w) • cell.p) := by
  have balanced := cell.balance_swimming w
  rw [at_rest, stalled, smul_zero, sub_zero, zero_add] at balanced
  have still : cell.Z 0 = 0 := by simp [Z, across, along]
  rw [still] at balanced
  exact eq_neg_of_add_eq_zero_left balanced.symm

end MicroSimulator.DragBalance
