module

public import MicroSimulator.Mechanics.Contact.Force.ColonyForce /- Rod.place -/
public import MicroSimulator.Mechanics.Contact.Law /- ContactForce -/
public import MicroSimulator.Mechanics.Drag.InCrowd /- alongIn, acrossIn -/
public import MicroSimulator.Mechanics.Drag.Mobility /- Resistance, wallFriction -/

/-!
# Laws of drag

What resists the motion of a cell is the fluid's drag, which rises with the crowd around the cell,
and the friction of the walls that press on it. A *law of drag* gives the resistance of each cell of
a colony, and may use every rod and every contact force to do so. `DragLaw.crowded` is that of cells
of which each is dragged as `InCrowd` says for its crowding, which is a function of the places of
all, and rubbed by the walls that press on it. Where the crowding is zero, each cell is dragged as
if it were alone.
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

/-- **The drag of fluid** of viscosity `μ` on cells that crowd each other by `crowd`, with walls
that rub by the friction `κ` per unit of length and of force. -/
noncomputable def DragLaw.crowded (μ κ : ℝ)
    (crowd : ∀ {ι : Type} [Fintype ι], (ι → RodPlace ℝ³) → ι → ℝ) (μ_pos : 0 < μ)
    (κ_nonneg : 0 ≤ κ) (crowd_nonneg : ∀ {ι : Type} [Fintype ι] (x : ι → RodPlace ℝ³) (i : ι),
      0 ≤ crowd x i) : DragLaw where
  resistance rod g i :=
    let c := crowd (fun j => (rod j).place) i
    have c_nonneg : 0 ≤ c := crowd_nonneg _ i
    { p := (rod i).p
      ζAlong := alongIn μ (rod i).l (rod i).r c
      ζAcross := acrossIn μ (rod i).l (rod i).r c
      ζSpin := spinIn μ (rod i).l (rod i).r c
      ζTumble := tumbleIn μ (rod i).l (rod i).r c
      s := wallFriction κ (rod i).L (max 0 (g i).pressing)
      L := (rod i).L
      r := (rod i).r
      unit_p := (rod i).unit_p
      ζAlong_pos := alongIn_pos μ_pos (rod i).l_nonneg (rod i).r_pos c_nonneg
      ζAcross_pos := acrossIn_pos μ_pos (rod i).l_nonneg (rod i).r_pos c_nonneg
      ζSpin_pos := spinIn_pos μ_pos (rod i).l_nonneg (rod i).r_pos c_nonneg
      ζTumble_pos := tumbleIn_pos μ_pos (rod i).l_nonneg (rod i).r_pos c_nonneg
      s_nonneg := by
        have := (rod i).L_pos
        unfold wallFriction
        positivity }
  p_eq _ _ _ := rfl

end MicroSimulator
