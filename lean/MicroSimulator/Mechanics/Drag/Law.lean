module

public import MicroSimulator.Mechanics.Contact.Law /- ContactForce -/
public import MicroSimulator.Mechanics.Drag.Mobility /- Resistance, wallFriction -/
public import MicroSimulator.Mechanics.Drag.OpenFluid /- dragAlong -/

/-!
# Laws of drag

What resists the motion of a cell is the fluid's drag, which rises with the crowd around the cell,
and the friction of the walls that press on it. A *law of drag* gives the resistance of each cell of
a colony, and may use every rod and every contact force to do so. `DragLaw.open` is that of cells in
open fluid, each dragged as if it were alone and rubbed by the walls that press on it. `Crowded`
gives how a crowd raises the drag.
-/

@[expose] public section

namespace MicroSimulator

/-- **Laws of drag.** What resists each cell of a colony. -/
structure DragLaw where
  /-- the resistance of cell `i` -/
  resistance : ∀ {ι : Type} [Fintype ι], (ι → Rod) → (ι → ContactForce) → ι → Resistance
  /-- a resistance has the axis of its cell -/
  p_eq : ∀ {ι : Type} [Fintype ι] (rod : ι → Rod) (g : ι → ContactForce) (i : ι),
    (resistance rod g i).p = (rod i).p

/-- **The drag of open fluid** of viscosity `μ`, with walls that rub by the friction `κ` per unit of
length and of force. -/
noncomputable def DragLaw.open (μ κ : ℝ) (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) : DragLaw where
  resistance rod g i :=
    { p := (rod i).p
      ζAlong := dragAlong μ (rod i).l (rod i).r
      ζAcross := dragAcross μ (rod i).l (rod i).r
      ζSpin := dragSpin μ (rod i).l (rod i).r
      ζTumble := dragTumble μ (rod i).l (rod i).r
      s := wallFriction κ (rod i).L (max 0 (g i).pressing)
      L := (rod i).L
      r := (rod i).r
      unit_p := (rod i).unit_p
      ζAlong_pos := dragAlong_pos μ_pos (rod i).l_nonneg (rod i).r_pos
      ζAcross_pos := dragAcross_pos μ_pos (rod i).l_nonneg (rod i).r_pos
      ζSpin_pos := dragSpin_pos μ_pos (rod i).l_nonneg (rod i).r_pos
      ζTumble_pos := dragTumble_pos μ_pos (rod i).l_nonneg (rod i).r_pos
      s_nonneg := by
        have := (rod i).L_pos
        unfold wallFriction
        positivity }
  p_eq _ _ _ := rfl

end MicroSimulator
