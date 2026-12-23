module

public import MicroSimulator.Mechanics.Contact.Law /- ContactForce -/
public import MicroSimulator.Mechanics.Drag.Mobility /- Resistance -/

/-!
# Laws of drag

What resists the motion of a cell is the fluid's drag, which rises with the crowd around the cell,
and the friction of the walls that press on it. A *law of drag* gives the resistance of each cell of
a colony, and may use every rod and every contact force to do so. `Spheroid` gives the drag of one
cell alone and `Crowded` how a crowd raises it.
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

/-- **The same drag** `ζ` on every motion of every cell. It serves a model whose cells are held in
place, where no drag matters. -/
noncomputable def DragLaw.uniform (ζ : ℝ) (ζ_pos : 0 < ζ) : DragLaw where
  resistance rod _ i :=
    { p := (rod i).p, ζAlong := ζ, ζAcross := ζ, ζSpin := ζ, ζTumble := ζ, s := 0, L := (rod i).L,
      r := (rod i).r, unit_p := (rod i).unit_p, ζAlong_pos := ζ_pos, ζAcross_pos := ζ_pos,
      ζSpin_pos := ζ_pos, ζTumble_pos := ζ_pos, s_nonneg := le_rfl }
  p_eq _ _ _ := rfl

end MicroSimulator
