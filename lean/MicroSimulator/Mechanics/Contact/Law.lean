module

public import MicroSimulator.Cells.Rod /- Rod -/

/-!
# Laws of contact

The contacts of a cell with its neighbors and with walls, its links, and its joints come down to
four quantities that the rest of the model needs:

* the force `F` that moves the cell;
* the *moment* `Q = Σ_j s_j f_j` of the forces `f_j`, each taken with the place `s_j` along the
  cell's axis at which it acts, which turns the axis;
* the *axial load*, which shortens the cell and slows its growth;
* how hard walls *press* on the cell, which sets the friction it moves against.

A *law of contact* says which of these a colony can exert, given its rods and marks. It is a
relation because a law need not decide everything: two contacts of one pair of parallel rods can
share their force in many ways that move the rods alike. The cells have an order, that of their
names, for a law that treats the two cells of a pair differently.

`Complementarity` states the law of rows of contacts, each a spring that pushes, for a step of time.
-/

@[expose] public section

namespace MicroSimulator

/-- **What contacts do to a cell.** -/
@[ext]
structure ContactForce where
  /-- `F`, the sum of the forces -/
  F : ℝ³
  /-- `Q`, the sum of the forces, each times its place along the axis -/
  Q : ℝ³
  /-- the axial load -/
  load : ℝ
  /-- how hard walls press on the cell -/
  pressing : ℝ

/-- **Laws of contact.** The forces that a colony of given rods and marks can exert. -/
structure ContactLaw (M : Type*) where
  /-- the colony can exert the forces -/
  Exerts : ∀ {ι : Type} [Fintype ι] [LinearOrder ι], (ι → Rod) → (ι → M) → (ι → ContactForce) → Prop
  /-- a load presses and never pulls -/
  load_nonneg : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {rod : ι → Rod} {mark : ι → M}
    {g : ι → ContactForce}, Exerts rod mark g → ∀ i, 0 ≤ (g i).load
  /-- walls push and never pull -/
  pressing_nonneg : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {rod : ι → Rod} {mark : ι → M}
    {g : ι → ContactForce}, Exerts rod mark g → ∀ i, 0 ≤ (g i).pressing

/-- **No contact.** Cells pass through each other and through walls. -/
def ContactLaw.none {M : Type*} : ContactLaw M where
  Exerts _ _ g := ∀ i, g i = ⟨0, 0, 0, 0⟩
  load_nonneg none i := by rw [none i]
  pressing_nonneg none i := by rw [none i]

end MicroSimulator
