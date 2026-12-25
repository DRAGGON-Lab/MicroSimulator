module

public import MicroSimulator.Coupling.Model.Solution /- IsSolution -/

/-!
# Histories

A *history* of a model is what happens to it over a time in which events take place. It is a
sequence of *stretches*. In each a motion obeys the laws, and at the end of each but the last an
event happens to one cell and gives the state from which the next begins. Given the draws, nothing
in a history is random. A model whose motion between events is deterministic, and whose events come
at random times or on reaching a boundary, is a *piecewise deterministic process* (Davis 1984).

An event is *due* to a cell when one of its margins is no longer negative, or when it has waited as
long as was drawn. These are the *causes* of an event. A stretch ends at the first time that an
event is due to any cell. Where events are due to several at once, the one whose name comes first
goes first, and the next stretch has no length.

A history is finite. If events could follow each other ever faster, so that infinitely many took
place in a finite time, there would be no history that reaches past them. That a model has a history
up to every time therefore says that this does not happen.
-/

@[expose] public section

open Set

namespace MicroSimulator

/-- **Stretches** of a history: a motion for a length of time, from a state. -/
structure Stretch {σ : Type*} (device : Device σ) (κ ξ η M : Type*) where
  /-- the state from which the stretch starts -/
  start : State device κ ξ η M
  /-- how long the stretch lasts -/
  length : ℝ
  /-- what the colony does -/
  motion : Motion device κ ξ η M start.alive

namespace Stretch

variable {σ κ ξ η M : Type*} {device : Device σ} (stretch : Stretch device κ ξ η M)

/-- The posture of the colony after the time `t`. -/
noncomputable def posture (t : ℝ) : Posture device κ ξ η M :=
  stretch.motion.posture stretch.start.t t

/-- The state in which a stretch ends. -/
noncomputable def stop : State device κ ξ η M :=
  (stretch.posture stretch.length).toState

end Stretch

namespace Draws

variable {ξ η M : Type*} (draws : Draws η) (name : Name) (cell : Cell ξ η M)

/-- **The wait** that is drawn for the next random event of each sort of a cell with a name. -/
def wait (sort : η) : ℝ :=
  (draws (name, some (sort, cell.chances sort))).1

/-- **The numbers drawn for its next random event** of each sort. -/
def ofChance (sort : η) : ℕ → unitInterval :=
  (draws (name, some (sort, cell.chances sort))).2

/-- **The numbers drawn for its division.** -/
def ofDivision : ℕ → unitInterval :=
  (draws (name, none)).2

/-- **The numbers drawn for its next event** of a cause: a condition of some kind, or the wait for a
random event of some sort. -/
def ofCause {K : Type*} : K ⊕ η → ℕ → unitInterval
  | .inl _ => draws.ofDivision name
  | .inr sort => draws.ofChance name cell sort

end Draws

namespace Events

variable {σ κ ξ η M : Type*} [DecidableEq η] {device : Device σ}
  (events : Events device κ ξ η M) (draws : Draws η)
  (now : Posture device κ ξ η M)

/-- **How far a cell is past a cause** of an event, negative before it: a condition of some kind, or
the wait for a random event of some sort. -/
def excess (i : now.alive) : events.Kind ⊕ η → ℝ
  | .inl kind => events.margin now i kind
  | .inr sort => (now.cell i).waited sort - draws.wait i (now.cell i) sort

/-- **An event is due** to a cell that has reached the boundary of a condition or has waited as long
as was drawn. -/
def IsDue (i : now.alive) : Prop :=
  ∃ cause, 0 ≤ events.excess draws now i cause

/-- **The next event** is that of cell `i`: it is due, and none is due to a cell whose name comes
before. -/
def IsNext (i : now.alive) : Prop :=
  events.IsDue draws now i ∧ ∀ j < i, ¬ events.IsDue draws now j

open Classical in
/-- **What the event of a cell leaves** that is due: that on a condition if one is met, and a random
one if none is. Almost never are random events of two sorts due at one instant, and it does not
matter which of them is taken. -/
noncomputable def after (i : now.alive) : State device κ ξ η M :=
  if ∃ kind, 0 ≤ events.margin now i kind then
    events.jump now i (draws.ofDivision i)
  else if some : ∃ sort, 0 ≤ events.excess draws now i (.inr sort) then
    events.chance now i some.choose (draws.ofChance i (now.cell i) some.choose)
  else now.toState

end Events

variable {σ κ ξ η M : Type*} [DecidableEq η] {device : Device σ}

/-- **Stretches joined by events**, for given draws, from a state: those from `0` to `N`, each but
the last ended by an event that is next. An event may have been due earlier, which a run rules
out. -/
structure CoupledModel.IsJoined (model : CoupledModel device κ ξ η M) (draws : Draws η)
    (start : State device κ ξ η M) (N : ℕ) (stretch : ℕ → Stretch device κ ξ η M) : Prop where
  /-- the first stretch starts from the state -/
  starts : (stretch 0).start = start
  /-- no stretch lasts a negative time -/
  length_nonneg : ∀ j ≤ N, 0 ≤ (stretch j).length
  /-- each stretch obeys the laws -/
  solves : ∀ j ≤ N,
    model.IsSolution (stretch j).length (stretch j).start (stretch j).motion
  /-- an event ends each stretch but the last, and the next starts from what it leaves -/
  jumps : ∀ j < N, ∃ i, model.events.IsNext draws ((stretch j).posture (stretch j).length) i ∧
    (stretch (j + 1)).start = model.events.after draws ((stretch j).posture (stretch j).length) i

/-- **Runs** of a model for given draws, from a state: the stretches from `0` to `N`, joined by `N`
events, each at the first time that an event is due. -/
structure CoupledModel.IsRun (model : CoupledModel device κ ξ η M) (draws : Draws η)
    (start : State device κ ξ η M) (N : ℕ) (stretch : ℕ → Stretch device κ ξ η M) : Prop
    extends model.IsJoined draws start N stretch where
  /-- nothing is due before a stretch ends -/
  quiet : ∀ j ≤ N, ∀ t ∈ Ico 0 (stretch j).length, ∀ i,
    ¬ model.events.IsDue draws ((stretch j).posture t) i

/-- **Histories** of a model up to the time `T`: runs that end at that time with no event due. -/
structure CoupledModel.IsHistory (model : CoupledModel device κ ξ η M) (draws : Draws η)
    (start : State device κ ξ η M) (T : ℝ) (N : ℕ) (stretch : ℕ → Stretch device κ ξ η M) : Prop
    extends model.IsRun draws start N stretch where
  /-- the last stretch ends at the time `T` -/
  ends : (stretch N).stop.t = T
  /-- nothing is due when the last stretch ends -/
  settled : ∀ i, ¬ model.events.IsDue draws ((stretch N).posture (stretch N).length) i

/-- **The model reaches a state** at the time `T` from `start`, for given draws, if a history ends
in it. -/
def CoupledModel.Reaches (model : CoupledModel device κ ξ η M) (draws : Draws η)
    (start : State device κ ξ η M) (T : ℝ) (stop : State device κ ξ η M) : Prop :=
  ∃ N stretch, model.IsHistory draws start T N stretch ∧ (stretch N).stop = stop

/-- **What events at one instant can leave** of a state, for given draws, when those that are due
are taken one after another in any order, and any number of them. -/
inductive CoupledModel.Leaves (model : CoupledModel device κ ξ η M) (draws : Draws η)
    (state : State device κ ξ η M) : State device κ ξ η M → Prop
  /-- none is taken -/
  | none : model.Leaves draws state state
  /-- one more is taken, of any cell to which one is due -/
  | event {now : State device κ ξ η M} (before : model.Leaves draws state now)
    {motion : Motion device κ ξ η M now.alive} (solves : model.IsSolution 0 now motion)
    {i : now.alive} (due : model.events.IsDue draws (motion.posture now.t 0) i) :
    model.Leaves draws state (model.events.after draws (motion.posture now.t 0) i)

/-- **A state passes its events** if each that is due in it has one cause and is not on an edge, and
the cell of the event would at once be past that cause if the motion went on. -/
def CoupledModel.PassesEvents (model : CoupledModel device κ ξ η M) (draws : Draws η)
    (now : State device κ ξ η M) : Prop :=
  ∀ motion, model.IsSolution 0 now motion →
    ∀ i, model.events.IsDue draws (motion.posture now.t 0) i →
      ∃ cause : model.events.Kind ⊕ η,
        (∀ other, 0 ≤ model.events.excess draws (motion.posture now.t 0) i other →
          other = cause) ∧
        ¬ model.events.OnEdge (motion.posture now.t 0) i cause
          (draws.ofCause i ((motion.posture now.t 0).cell i) cause) ∧
        ∃ δ > 0, ∃ further : Motion device κ ξ η M now.alive, model.IsSolution δ now further ∧
          ∀ t ∈ Ioc 0 δ, 0 < model.events.excess draws (further.posture now.t t) i cause

/-- **A state keeps its events apart** if the event of one cell leaves what is due to another as it
was, where something is due to both. Only a joint can keep a state from it, since what is due to one
cell depends on another only through the joint between them. -/
def CoupledModel.KeepsApart (model : CoupledModel device κ ξ η M) (draws : Draws η)
    (now : State device κ ξ η M) : Prop :=
  ∀ motion, model.IsSolution 0 now motion →
    ∀ i, model.events.IsDue draws (motion.posture now.t 0) i →
      ∀ j ≠ i, model.events.IsDue draws (motion.posture now.t 0) j →
        ∀ next, next = model.events.after draws (motion.posture now.t 0) i →
          ∀ further, model.IsSolution 0 next further → ∀ j' : next.alive, (j' : Name) = j →
            ∀ cause, 0 ≤ model.events.excess draws (further.posture next.t 0) j' cause ↔
              0 ≤ model.events.excess draws (motion.posture now.t 0) j cause

/-- **A history crosses cleanly** if its thresholds are crossed and not only touched. Where a cell
reaches the length at which it divides just as it dies, the least change decides which comes first.

Events of several cells may fall at one instant, as those of sisters do that grow alike. A history
takes them in the order of the names, and one from a near start takes them in any order, a moment
apart. So each state that they can leave, in any order, has to pass its events. A cell may reach the
level of a signal at which it dies just as the cell that releases the signal dies. The history does
not cross cleanly, since the first cell lives if the other dies a moment before. A joint may be
pulled as hard as it is strong just as the cell that it holds divides or dies. Whether it lets go
then depends on which comes first, so the events at one instant must also be kept apart.

The last stretch, unless it is the only one, lasts for some time, so no event falls just at the
end. -/
structure CoupledModel.CrossesCleanly (model : CoupledModel device κ ξ η M) (draws : Draws η)
    (N : ℕ) (stretch : ℕ → Stretch device κ ξ η M) : Prop where
  /-- the events at the end of a stretch are passed, in whatever order they come -/
  passes : ∀ j < N, ∀ now, model.Leaves draws (stretch j).stop now → model.PassesEvents draws now
  /-- the event of one cell leaves what is due to another -/
  apart : ∀ j < N, ∀ now, model.Leaves draws (stretch j).stop now → model.KeepsApart draws now
  /-- no event falls at the end -/
  length_pos : 0 < N → 0 < (stretch N).length

end MicroSimulator
