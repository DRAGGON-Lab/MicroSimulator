module

public import MicroSimulator.Document.Check.Passage /- Lattice.gap, Lattice.opening, Shape.solid -/

/-!
# Whether a reservoir is ever overdrawn

A reservoir keeps its volume. What its feed brings in and the ports do not draw runs over, so the
ports may draw no more than they return and the feed replaces. `Model.isSupplied` asks for this at
all times, before anything runs.

As much fluid leaves a chamber as enters it. So what is drawn from a reservoir is what enters by the
ports onto it, and also what leaves by all the others. Where one of these two groups of ports states
its speeds, `Model.mostDrawn` is the most that it can be: each port of the group carries at most the
greatest of the speeds that it lists, through all of its opening. One that flows the other way
counts for nothing, because walls may leave less of it open than the check knows. Where a port that
holds a pressure is in both, how much flows depends on the walls, and the check gives up.

A chamber whose ports all open onto one reservoir draws nothing from it, since no port is left to
lose fluid by.
-/

@[expose] public section

namespace MicroSimulator

namespace Document

variable {names : Vocabulary}

/-- **The ports that a device lists.** -/
def Shape.ports : Shape names → List (Port names)
  | .chamber _ _ _ ports | .layout _ _ _ ports _ => ports
  | _ => []

/-- **The ports that open**, which are those onto the lattice of a chamber. -/
def Shape.openings : Shape names → List (Port names)
  | .chamber _ (some _) _ ports => ports
  | _ => []

/-- They are among those that the device lists. -/
theorem Shape.mem_ports_of_getElem? {shape : Shape names} {n : ℕ} {port : Port names}
    (port_eq : shape.openings[n]? = some port) : port ∈ shape.ports := by
  have listed := List.mem_of_getElem? port_eq
  match shape with
  | .chamber _ (some _) _ _ => exact listed
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. => simp [Shape.openings] at listed

/-- **The axis along which a port has its span**: the one of the floor that its side lies along. -/
def Port.along (port : Port names) : Fin 3 := if port.side.axis = 0 then 1 else 0

/-- **The most area that a port opens** to the fluid: its span times the depth of the gap. Walls
that stand in it leave less. -/
def Shape.openArea (shape : Shape names) (port : Port names) : ℚ :=
  match shape with
  | .chamber _ (some lattice) _ _ =>
    let span := lattice.opening port port.along
    let gap := lattice.gap shape.solid
    max 0 (span.2 - span.1) * max 0 (gap.2 - gap.1)
  | _ => 0

/-- **The greatest value that a schedule lists**, times a sign, or zero if none is above that. -/
def Schedule.most (schedule : Schedule) (sign : ℚ) : ℚ :=
  (schedule.initial :: schedule.changes.map Prod.snd).foldr (fun value most =>
    max (sign * value) most) 0

end Document

open Document

namespace Model

variable (model : Model)

/-- The port of a number, where the document lists one. -/
def portAt (n : ℕ) : Option (Port model.names) :=
  model.environment.device.openings[n]?

/-- **The numbers of the ports.** -/
def numbers : Finset ℕ := .range model.environment.device.openings.length

/-- **The ports that state a speed**, by their numbers. -/
def stating : Finset ℕ := model.numbers.filter fun n => (model.portAt n).any (·.statesSpeed)

/-- The number of the reservoir that a port opens onto, if it does. -/
def tankAt (n : ℕ) : Option ℕ := (model.portAt n).bind (·.reservoir)

/-- The reservoir of a number, where the document lists one. -/
def tankOf (j : ℕ) : Option (Reservoir model.names) := model.environment.reservoirs[j]?

/-- What the feed of a reservoir brings in for each unit of time. -/
def feedFlowOf (j : ℕ) : ℚ≥0 := (model.tankOf j).elim 0 (·.feedFlow)

/-- **The most that enters by a port** that states a speed or, where the sign is `-1`, that leaves
by it. -/
def mostThrough (sign : ℚ) (n : ℕ) : ℚ :=
  (model.portAt n).elim 0 fun port =>
    port.value.most sign * model.environment.device.openArea port

/-- **The most that is ever drawn from a reservoir**, if the speeds of the ports tell. -/
def mostDrawn (j : ℕ) : Option ℚ :=
  let onto := model.numbers.filter fun n => model.tankAt n = some j
  let others := model.numbers.filter fun n => model.tankAt n ≠ some j
  if onto ⊆ model.stating then some (∑ n ∈ onto, model.mostThrough 1 n)
  else if others ⊆ model.stating then some (∑ n ∈ others, model.mostThrough (-1) n)
  else none

/-- **No reservoir is ever overdrawn.** -/
def isSupplied : Bool :=
  decide (∀ n ∈ model.numbers, ∀ j ∈ model.tankAt n,
    ∃ most ∈ model.mostDrawn j, most ≤ model.feedFlowOf j)

end Model

end MicroSimulator
