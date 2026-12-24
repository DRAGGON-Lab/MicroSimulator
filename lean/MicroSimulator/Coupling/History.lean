module

public import MicroSimulator.Coupling.Solution /- IsSolution -/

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
structure Stretch {σ : Type*} (device : Device σ) (κ ξ M : Type*) where
  /-- the state from which the stretch starts -/
  start : State device κ ξ M
  /-- how long the stretch lasts -/
  length : ℝ
  /-- what the colony does -/
  motion : Motion device κ ξ M start.alive

namespace Stretch

variable {σ κ ξ M : Type*} {device : Device σ} (stretch : Stretch device κ ξ M)

/-- The posture of the colony after the time `t`. -/
noncomputable def posture (t : ℝ) : Posture device κ ξ M :=
  stretch.motion.posture stretch.start.t t

/-- The state in which a stretch ends. -/
noncomputable def stop : State device κ ξ M :=
  (stretch.posture stretch.length).toState

end Stretch

namespace Draws

variable {ξ M : Type*} (draws : Draws) (name : Name) (cell : Cell ξ M)

/-- **The wait** that is drawn for the next random event of a cell with a name. -/
def wait : ℝ :=
  (draws (name, cell.chances)).1

/-- **The numbers drawn for its next random event.** -/
def ofChance : ℕ → unitInterval :=
  (draws (name, cell.chances)).2.1

/-- **The numbers drawn for its next event on a condition.** -/
def ofCondition : ℕ → unitInterval :=
  (draws (name, cell.events)).2.2

end Draws

namespace Events

variable {σ κ ξ M : Type*} {device : Device σ} (events : Events device κ ξ M) (draws : Draws)
  (now : Posture device κ ξ M)

/-- **How far a cell is past a cause** of an event, negative before it: a condition of some kind, or
the wait for a random event. -/
def excess (i : now.alive) : Option events.Kind → ℝ
  | some kind => events.margin now i kind
  | none => (now.cell i).waited - draws.wait i (now.cell i)

/-- **An event is due** to a cell that has reached the boundary of a condition or has waited as long
as was drawn. -/
def IsDue (i : now.alive) : Prop :=
  ∃ cause, 0 ≤ events.excess draws now i cause

/-- **The next event** is that of cell `i`: it is due, and none is due to a cell whose name comes
before. -/
def IsNext (i : now.alive) : Prop :=
  events.IsDue draws now i ∧ ∀ j < i, ¬ events.IsDue draws now j

open Classical in
/-- **What the event of a cell leaves** that is due: that on a condition if one is met, and the
random one if none is. -/
noncomputable def after (i : now.alive) : State device κ ξ M :=
  if ∃ kind, 0 ≤ events.margin now i kind then
    events.jump now i (draws.ofCondition i (now.cell i))
  else events.chance now i (draws.ofChance i (now.cell i))

end Events

variable {σ κ ξ M : Type*} {device : Device σ}

/-- **Stretches joined by events**, for given draws, from a state: those from `0` to `N`, each but
the last ended by an event that is next. An event may have been due earlier, which a run rules
out. -/
structure CoupledModel.IsJoined (model : CoupledModel device κ ξ M) (draws : Draws)
    (start : State device κ ξ M) (N : ℕ) (stretch : ℕ → Stretch device κ ξ M) : Prop where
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
structure CoupledModel.IsRun (model : CoupledModel device κ ξ M) (draws : Draws)
    (start : State device κ ξ M) (N : ℕ) (stretch : ℕ → Stretch device κ ξ M) : Prop
    extends model.IsJoined draws start N stretch where
  /-- nothing is due before a stretch ends -/
  quiet : ∀ j ≤ N, ∀ t ∈ Ico 0 (stretch j).length, ∀ i,
    ¬ model.events.IsDue draws ((stretch j).posture t) i

/-- **Histories** of a model up to the time `T`: runs that end at that time with no event due. -/
structure CoupledModel.IsHistory (model : CoupledModel device κ ξ M) (draws : Draws)
    (start : State device κ ξ M) (T : ℝ) (N : ℕ) (stretch : ℕ → Stretch device κ ξ M) : Prop
    extends model.IsRun draws start N stretch where
  /-- the last stretch ends at the time `T` -/
  ends : (stretch N).stop.t = T
  /-- nothing is due when the last stretch ends -/
  settled : ∀ i, ¬ model.events.IsDue draws ((stretch N).posture (stretch N).length) i

/-- **The model reaches a state** at the time `T` from `start`, for given draws, if a history ends
in it. -/
def CoupledModel.Reaches (model : CoupledModel device κ ξ M) (draws : Draws)
    (start : State device κ ξ M) (T : ℝ) (stop : State device κ ξ M) : Prop :=
  ∃ N stretch, model.IsHistory draws start T N stretch ∧ (stretch N).stop = stop

/-- **What events at one instant can leave** of a state, for given draws, when those that are due
are taken one after another in any order, and any number of them. -/
inductive CoupledModel.Leaves (model : CoupledModel device κ ξ M) (draws : Draws)
    (state : State device κ ξ M) : State device κ ξ M → Prop
  /-- none is taken -/
  | none : model.Leaves draws state state
  /-- one more is taken, of any cell to which one is due -/
  | event {now : State device κ ξ M} (before : model.Leaves draws state now)
    {motion : Motion device κ ξ M now.alive} (solves : model.IsSolution 0 now motion)
    {i : now.alive} (due : model.events.IsDue draws (motion.posture now.t 0) i) :
    model.Leaves draws state (model.events.after draws (motion.posture now.t 0) i)

/-- **A state passes its events** if each that is due in it has one cause and is not on an edge, and
the cell of the event would at once be past that cause if the motion went on. -/
def CoupledModel.PassesEvents (model : CoupledModel device κ ξ M) (draws : Draws)
    (now : State device κ ξ M) : Prop :=
  ∀ motion, model.IsSolution 0 now motion →
    ∀ i, model.events.IsDue draws (motion.posture now.t 0) i →
      ∃ cause : Option model.events.Kind,
        (∀ other, 0 ≤ model.events.excess draws (motion.posture now.t 0) i other →
          other = cause) ∧
        ¬ model.events.OnEdge (motion.posture now.t 0) i
          (draws.ofCondition i ((motion.posture now.t 0).cell i)) ∧
        ∃ δ > 0, ∃ further : Motion device κ ξ M now.alive, model.IsSolution δ now further ∧
          ∀ t ∈ Ioc 0 δ, 0 < model.events.excess draws (further.posture now.t t) i cause

/-- **A history crosses cleanly** if its thresholds are crossed and not only touched. Where a cell
reaches the length at which it divides just as it dies, the least change decides which comes first.

Events of several cells may fall at one instant, as those of sisters do that grow alike. A history
takes them in the order of the names, and one from a near start takes them in any order, a moment
apart. So each state that they can leave, in any order, has to pass its events. A cell may reach the
level of a signal at which it dies just as the cell that releases the signal dies. The history does
not cross cleanly, since the first cell lives if the other dies a moment before.

The last stretch, unless it is the only one, lasts for some time, so no event falls just at the
end. -/
structure CoupledModel.CrossesCleanly (model : CoupledModel device κ ξ M) (draws : Draws) (N : ℕ)
    (stretch : ℕ → Stretch device κ ξ M) : Prop where
  /-- the events at the end of a stretch are passed, in whatever order they come -/
  passes : ∀ j < N, ∀ now, model.Leaves draws (stretch j).stop now → model.PassesEvents draws now
  /-- no event falls at the end -/
  length_pos : 0 < N → 0 < (stretch N).length

end MicroSimulator
