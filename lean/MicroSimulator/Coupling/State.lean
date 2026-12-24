module

public import MicroSimulator.Cells.Cell /- Name, Cell -/
public import MicroSimulator.Device.Fields /- VelocityField, SoluteField -/
public import MicroSimulator.Mechanics.Contact.Law /- ContactForce -/
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic /- borel -/

/-!
# The state of a colony

Three structures hold what a colony and the fields around it are at one instant, each more than the
last.

* The *state* is what the future depends on: the time, the cells that are alive, and the
  concentrations.
* A *posture* adds what the state decides at once, with no memory: the rod of each cell as its load
  has shortened it and the forces of its contacts. An event may depend on these. A joint, for
  example, lets go at a force.
* An *instant* adds the flow and the gradients of the concentrations. These are known at almost
  every time and not at each, so an event does not depend on them.

A state is close to another when the same cells are alive, and their rods, compressions, species,
marks, and clocks are close, and so are the concentrations, in the mean square. This is the
topology that continuous dependence is about.
-/

@[expose] public section

open MeasureTheory

namespace MicroSimulator

/-- **States** of a colony in a device, with signals indexed by `κ`, species by `ξ`, sorts
of random event by `η`, and marks of type `M`. -/
structure State {σ : Type*} (device : Device σ) (κ ξ η M : Type*) where
  /-- the time -/
  t : ℝ
  /-- the names of the cells that are alive -/
  alive : Finset Name
  /-- the cell of each name -/
  cell : alive → Cell ξ η M
  /-- `c`, the concentration of each signal -/
  c : κ → Lp ℝ 2 device.volume

/-- **Postures**: a state, with the rods that its loads have left and the forces of its contacts. -/
structure Posture {σ : Type*} (device : Device σ) (κ ξ η M : Type*) extends
    State device κ ξ η M where
  /-- the rod of each cell under its load -/
  rod : alive → Rod
  /-- what contacts do to each cell -/
  g : alive → ContactForce

/-- **Instants**: a posture, with the flow and the gradients of the concentrations. -/
structure Instant {σ : Type*} (device : Device σ) (κ ξ η M : Type*) extends
    Posture device κ ξ η M where
  /-- `u`, the velocity of the fluid, with its gradient -/
  u : device.VelocityField
  /-- `∇c`, the gradient of each concentration -/
  dc : κ → Lp ℝ³ 2 device.volume

/-- What a cell is, as a point of a product of spaces. -/
def Cell.coordinates {ξ η M : Type*} (cell : Cell ξ η M) :
    (ℝ³ × ℝ³ × ℝ × ℝ × ℝ) × (ξ → ℝ) × M × ℕ × (η → ℕ) × (η → ℝ) :=
  ((cell.rest.x, cell.rest.p, cell.rest.l, cell.rest.r, cell.C), cell.q, cell.mark, cell.events,
    cell.chances, cell.waited)

/-- Cells are close where their coordinates are. -/
instance {ξ η M : Type*} [TopologicalSpace M] : TopologicalSpace (Cell ξ η M) :=
  .induced Cell.coordinates inferInstance

namespace State

variable {σ : Type*} {device : Device σ} {κ ξ η M : Type*}

/-- What a state is, as a point of a product of spaces, one for each set of living cells. -/
def coordinates (state : State device κ ξ η M) :
    (Σ alive : Finset Name, alive → Cell ξ η M) × ℝ × (κ → Lp ℝ 2 device.volume) :=
  (⟨state.alive, state.cell⟩, state.t, state.c)

/-- States are close where the same cells are alive and all else is close. -/
noncomputable instance [TopologicalSpace M] : TopologicalSpace (State device κ ξ η M) :=
  .induced coordinates inferInstance

/-- The sets of states that have a probability. -/
noncomputable instance [TopologicalSpace M] : MeasurableSpace (State device κ ξ η M) :=
  borel _

/-- The sets of states that have a probability are those that open sets generate. -/
instance [TopologicalSpace M] : BorelSpace (State device κ ξ η M) :=
  ⟨rfl⟩

variable (state : State device κ ξ η M) (i : state.alive)

/-- **The names of the next daughters are new**: no living cell has a name that the next event of
cell `i` would give. -/
def IsFresh : Prop :=
  ∀ second, Name.daughter i (state.cell i).events second ∉ state.alive

/-- **A state comes after an event on a condition** of cell `i`. The event takes no time and counts
as one event of that cell and of no other, so that the numbers drawn for it are never used again. A
cell that it makes is named for it. A cell that lives on goes on waiting for its next random
event. -/
structure IsAfterEvent (next state : State device κ ξ η M) (i : state.alive) : Prop where
  /-- an event takes no time -/
  t_eq : next.t = state.t
  /-- the cell of the event has had one more -/
  events_acting : ∀ j : next.alive, (j : Name) = i →
    (next.cell j).events = (state.cell i).events + 1
  /-- it has had no random event -/
  chances_acting : ∀ j : next.alive, (j : Name) = i → (next.cell j).chances = (state.cell i).chances
  /-- it waits on -/
  waited_acting : ∀ j : next.alive, (j : Name) = i → (next.cell j).waited = (state.cell i).waited
  /-- the other cells have had no event -/
  events_other : ∀ (j : next.alive) (before : ↑j ∈ state.alive), (j : Name) ≠ i →
    (next.cell j).events = (state.cell ⟨j, before⟩).events
  /-- nor a random one -/
  chances_other : ∀ (j : next.alive) (before : ↑j ∈ state.alive), (j : Name) ≠ i →
    (next.cell j).chances = (state.cell ⟨j, before⟩).chances
  /-- the other cells wait on -/
  waited_other : ∀ (j : next.alive) (before : ↑j ∈ state.alive), (j : Name) ≠ i →
    (next.cell j).waited = (state.cell ⟨j, before⟩).waited
  /-- a new cell is named for the event -/
  name_born : ∀ j : next.alive, ↑j ∉ state.alive →
    ∃ second, (j : Name) = Name.daughter i (state.cell i).events second
  /-- a new cell has had no event -/
  events_born : ∀ j : next.alive, ↑j ∉ state.alive → (next.cell j).events = 0
  /-- nor a random one -/
  chances_born : ∀ j : next.alive, ↑j ∉ state.alive → (next.cell j).chances = 0
  /-- a new cell has waited for nothing -/
  waited_born : ∀ j : next.alive, ↑j ∉ state.alive → (next.cell j).waited = 0

/-- **A state comes after a random event** of cell `i`, of the sort `sort`. The event takes no time
and counts as one random event of that sort and that cell, and of no other. The cell waits for the
next one of the sort from the start, and for those of other sorts as before. A random event makes no
cell. -/
structure IsAfterChance [DecidableEq η] (next state : State device κ ξ η M) (i : state.alive)
    (sort : η) : Prop where
  /-- an event takes no time -/
  t_eq : next.t = state.t
  /-- it makes no cell -/
  alive_subset : next.alive ⊆ state.alive
  /-- the cell of the event has had one more -/
  chances_acting : ∀ j : next.alive, (j : Name) = i →
    (next.cell j).chances =
      Function.update (state.cell i).chances sort ((state.cell i).chances sort + 1)
  /-- it waits for the next one from the start -/
  waited_acting : ∀ j : next.alive, (j : Name) = i →
    (next.cell j).waited = Function.update (state.cell i).waited sort 0
  /-- no cell has had an event on a condition -/
  events_eq : ∀ j : next.alive,
    (next.cell j).events = (state.cell ⟨j, alive_subset j.2⟩).events
  /-- the other cells have had no random event -/
  chances_other : ∀ j : next.alive, (j : Name) ≠ i →
    (next.cell j).chances = (state.cell ⟨j, alive_subset j.2⟩).chances
  /-- the other cells wait on -/
  waited_other : ∀ j : next.alive, (j : Name) ≠ i →
    (next.cell j).waited = (state.cell ⟨j, alive_subset j.2⟩).waited

end State

end MicroSimulator
