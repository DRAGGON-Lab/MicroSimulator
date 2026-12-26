module

public import MicroSimulator.Cells.Rod /- Rod -/
public import Mathlib.Data.Nat.Pairing /- Nat.pair -/

/-!
# A cell and its rules

A *cell* is a rod with contents. Two kinds of quantity describe it. Its place, axis, length,
compression, and the concentrations `q` of its species change all the time. Its *mark* changes only
when something happens to the cell: which strain it is, whether it is held in place, how many
copies of a plasmid it holds, the length at which it will divide, and the links and joints it has.
The library leaves the type `M` of marks open.

## Names

A cell is named for its descent. A founder has a name of one number, and a cell that comes from
another adds a number to the name of that one. Two cells never share a name, and a name does not
depend on the order in which cells far apart divide. That matters when two cells divide at one
instant: a small change to the start decides which goes first, and the names, with the random draws
that belong to them, stay the same.

A cell divides once, and its two daughters are the first and the second. A cell may also *shed*
others and live on. What it sheds is named for the sort of random event that made it, and for how
many events of that sort had happened to the cell. So the name of a cell says nothing of what else
has happened, and the names in a colony do not depend on how often its cells tumble or change their
strain.

## Rules

A cell's *rules* are the functions a model states for it. They see what `Reading` holds: the time,
the concentrations around the cell, the cell, and its rod as its load has shortened it. The rates of
its species, and of what it gives to the fluid, may also depend on the rate `dB/dt` at which the
cell gains biomass, which is known only once its load is. This is how a cell takes up nutrient for
the growth that it achieves.

What a cell gives to the fluid is one number for each signal, its *exchange*. It is positive for a
release and negative for an uptake.
-/

@[expose] public section

namespace MicroSimulator

/-- **The name of a cell**: the number of its founder, and then which daughter each cell of its line
of descent is. Names are ordered as words are in a dictionary. -/
abbrev Name := List ℕ

/-- **The name of a daughter**, the first or the second of its parent. -/
def Name.daughter (parent : Name) (second : Bool) : Name :=
  parent ++ [second.toNat]

/-- The two daughters of a division have different names. -/
theorem Name.daughter_ne (parent : Name) :
    parent.daughter true ≠ parent.daughter false := by
  simp [daughter]

/-- The number that ends the name of what a cell sheds, for the number of the sort of random event
and how many of that sort came before. The two daughters of a division have the numbers below. -/
def Name.shedNumber (sort count : ℕ) : ℕ :=
  2 + Nat.pair sort count

/-- **The name of what a cell sheds.** -/
def Name.shed (parent : Name) (sort count : ℕ) : Name :=
  parent ++ [shedNumber sort count]

/-- What is shed by another sort of event, or after another number of them, has another number. -/
theorem Name.shedNumber_inj {sort count sort' count' : ℕ} :
    shedNumber sort count = shedNumber sort' count' ↔ sort = sort' ∧ count = count' := by
  rw [shedNumber, shedNumber, Nat.add_left_cancel_iff, Nat.pair_eq_pair]

/-- A daughter has not the number of what is shed. -/
theorem Name.toNat_ne_shedNumber (second : Bool) (sort count : ℕ) :
    second.toNat ≠ shedNumber sort count := by
  have := second.toNat_lt
  unfold shedNumber
  omega

/-- **Cells**, with species indexed by `ξ`, sorts of random event by `η`, and marks of type `M`. A
cell has a clock for each sort of random event. -/
structure Cell (ξ η M : Type*) where
  /-- the rod of the cell with no load on it -/
  rest : Rod
  /-- `C`, how much shorter the cell is than that -/
  C : ℝ
  /-- `q`, the concentration of each species -/
  q : ξ → ℝ
  /-- what only events change -/
  mark : M
  /-- how many random events of each sort have happened to the cell -/
  chances : η → ℕ
  /-- how much of the wait for the cell's next random event of each sort is over -/
  waited : η → ℝ

namespace Cell

variable {ξ η M : Type*} (cell : Cell ξ η M)

/-- **The rod of a cell under its load**, shorter by its compression than at rest. -/
def pressed : Rod :=
  cell.rest.lengthened (-cell.C)

/-- **The compression of a cell is in order**: it is not negative, and leaves the cell no shorter
than a point. -/
def IsPressed : Prop :=
  0 ≤ cell.C ∧ cell.C ≤ cell.rest.l

variable {cell}

/-- A cell is shorter than at rest by its compression. -/
theorem IsPressed.l_eq (within : cell.IsPressed) : cell.pressed.l = cell.rest.l - cell.C :=
  (max_eq_left (by linarith [within.2])).trans (sub_eq_add_neg _ _).symm

/-- A load makes no cell longer. -/
theorem IsPressed.l_le (within : cell.IsPressed) : cell.pressed.l ≤ cell.rest.l := by
  linarith [within.l_eq, within.1]

/-- A cell that is not compressed has its length at rest. -/
theorem pressed_eq (none : cell.C = 0) : cell.pressed = cell.rest := by
  simp only [pressed, Rod.lengthened, none, neg_zero, add_zero, max_eq_left cell.rest.l_nonneg]

/-- No compression is in order. -/
theorem isPressed_of_eq (none : cell.C = 0) : cell.IsPressed :=
  ⟨none.ge, none.trans_le cell.rest.l_nonneg⟩

end Cell

/-- **What a cell's rules see**, with signals indexed by `κ`. -/
structure Reading (κ ξ η M : Type*) where
  /-- the time -/
  t : ℝ
  /-- the concentration of each signal around the cell -/
  c : κ → ℝ
  /-- the cell -/
  cell : Cell ξ η M
  /-- the rod of the cell under its load -/
  rod : Rod

/-- **The rules of a cell**, as functions of what it sees. -/
structure CellRules (κ ξ η M : Type*) where
  /-- the rate at which biomass grows with no load, as a fraction of itself -/
  growth : Reading κ ξ η M → ℝ
  /-- the speed at which the cell swims in fluid that nothing disturbs -/
  swimming : Reading κ ξ η M → ℝ
  /-- the rate of change of each species, given `dB/dt`, besides its dilution by growth -/
  expression : Reading κ ξ η M → ℝ → ξ → ℝ
  /-- the amount of each signal that the cell gives to the fluid per unit time, given `dB/dt` -/
  exchange : Reading κ ξ η M → ℝ → κ → ℝ
  /-- the rate at which the cell's biomass breaks each signal down in the fluid it sits in -/
  degradation : Reading κ ξ η M → κ → ℝ

end MicroSimulator
