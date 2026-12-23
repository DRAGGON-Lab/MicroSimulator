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

/-- **The numbers drawn for the next event of a cell.** -/
def Draws.next {σ κ ξ M : Type*} {device : Device σ} (draws : Draws) (now : Posture device κ ξ M)
    (i : now.alive) : ℝ × (ℕ → unitInterval) :=
  draws (i, (now.cell i).events)

namespace Events

variable {σ κ ξ M : Type*} {device : Device σ} (events : Events device κ ξ M) (draws : Draws)
  (now : Posture device κ ξ M)

/-- **How far a cell is past a cause** of an event, negative before it: a condition of some kind, or
the wait for a random event. -/
def excess (i : now.alive) : Option events.Kind → ℝ
  | some kind => events.margin now i kind
  | none => (now.cell i).waited - (draws.next now i).1

/-- **An event is due** to a cell that has reached the boundary of a condition or has waited as long
as was drawn. -/
def IsDue (i : now.alive) : Prop :=
  ∃ cause, 0 ≤ events.excess draws now i cause

/-- **The next event** is that of cell `i`: it is due, and none is due to a cell whose name comes
before. -/
def IsNext (i : now.alive) : Prop :=
  events.IsDue draws now i ∧ ∀ j < i, ¬ events.IsDue draws now j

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
    (stretch (j + 1)).start = model.events.jump ((stretch j).posture (stretch j).length) i
      (draws.next ((stretch j).posture (stretch j).length) i).2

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

/-- **A history crosses cleanly** if its thresholds are crossed and not only touched: at the end of
each stretch that an event ends, the event has one cause, the motion could go on for a time, and the
cell of the event would at once be past that cause. Where a cell reaches the length at which it
divides just as it dies, the least change decides which comes first. The last stretch, unless it is
the only one, lasts for some time, so no event falls just at the end. -/
structure CoupledModel.CrossesCleanly (model : CoupledModel device κ ξ M) (draws : Draws) (N : ℕ)
    (stretch : ℕ → Stretch device κ ξ M) : Prop where
  /-- each event has one cause, which would be passed -/
  passes : ∀ j < N, ∃ δ > 0, ∃ further : Motion device κ ξ M (stretch j).start.alive,
    model.IsSolution ((stretch j).length + δ) (stretch j).start further ∧
      ∃ (i : (stretch j).start.alive) (cause : Option model.events.Kind),
        model.events.IsNext draws ((stretch j).posture (stretch j).length) i ∧
        (∀ other, 0 ≤ model.events.excess draws ((stretch j).posture (stretch j).length) i other →
          other = cause) ∧
        ∀ t ∈ Ioc (stretch j).length ((stretch j).length + δ),
          0 < model.events.excess draws (further.posture (stretch j).start.t t) i cause
  /-- no event falls at the end -/
  length_pos : 0 < N → 0 < (stretch N).length

end MicroSimulator
