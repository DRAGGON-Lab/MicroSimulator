module

public import MicroSimulator.WellPosedness.Continuity.Commute /- leave_comm -/

/-!
# Histories in which simultaneous events come in any order

A *path* is a history written with the three functions of a document: the state advances until an
event is due, an event takes place, and so on until the time is over. Where events are due to
several cells at once, a history takes that whose name comes first.

A path may be asked to cross its thresholds cleanly, and the parameter `clean` says whether it is.
Such a path may take any of the events first that are due at one instant. This is what a start needs
that is near another: the events that fall at one instant from the one come one after another from
the other, in an order that is not known beforehand. The order makes no difference to a clean path.
Whichever of the events that are due is taken first, the rest of the path leads to the same end,
`Path.of_due`.
-/

@[expose] public section

open Set

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-- **What events at one instant can leave** of a state, taken in any order. -/
inductive Follows (draws : Draws model.names.Chance) (state : model.State) : model.State → Prop
  /-- none is taken -/
  | none : Follows draws state state
  /-- one more is taken -/
  | event {now : model.State} {name : Name} (before : Follows draws state now)
    (due : IsDueTo draws now name) : Follows draws state (leave draws now name)

/-- What follows a state that follows another follows that one. -/
theorem Follows.trans {draws : Draws model.names.Chance} {first second third : model.State}
    (one : Follows draws first second) (two : Follows draws second third) :
    Follows draws first third := by
  induction two with
  | none => exact one
  | event _ due before => exact .event before due

/-- **A state passes its events** if each that is due has one cause, which the cell would at once be
past if no event came, and is not on an edge. -/
def Passes (draws : Draws model.names.Chance) (state : model.State) : Prop :=
  ∀ name, IsDueTo draws state name → ∃ cause : model.Condition ⊕ model.names.Chance,
    (∀ other, 0 ≤ excessOf draws state name other → other = cause) ∧
      (∀ i : state.alive, i = name → ¬ IsOnEdge draws state i cause) ∧
      ∃ δ > 0, ∀ t ∈ Ioc 0 δ, 0 < excessOf draws (advance state t) name cause

/-- **Paths** from a state to another at the time `T`, through a number of events, for given draws.
A clean path passes the events of each instant and keeps them apart, in whatever order they come,
and goes on for some time after the last. Any other takes them in the order of the names. -/
inductive Path (draws : Draws model.names.Chance) (T : ℝ) (clean : Prop) :
    model.State → ℕ → model.State → Prop
  /-- no event is due until the time is over -/
  | rest {state : model.State} (later : state.t ≤ T)
    (quiet : ∀ t ∈ Icc 0 (T - state.t), ∀ name, ¬ IsDueTo draws (advance state t) name) :
    Path draws T clean state 0 (advance state (T - state.t))
  /-- an event takes place at the first time that one is due -/
  | event {state stop : model.State} {t : ℝ} {name : Name} {n : ℕ} (t_nonneg : 0 ≤ t)
    (quiet : ∀ s ∈ Ico 0 t, ∀ name, ¬ IsDueTo draws (advance state s) name)
    (due : IsDueTo draws (advance state t) name)
    (first : ¬ clean → ∀ other < name, ¬ IsDueTo draws (advance state t) other)
    (passes : clean → (∀ now, Follows draws (advance state t) now →
      Passes draws now ∧ KeepsApart draws now) ∧ state.t + t < T)
    (after : Path draws T clean (leave draws (advance state t) name) n stop) :
    Path draws T clean state (n + 1) stop

namespace Path

variable {draws : Draws model.names.Chance} {T : ℝ} {clean : Prop}
  {state stop : model.State} {n : ℕ}

/-- A path does not end before it starts. -/
theorem le (path : Path draws T clean state n stop) : state.t ≤ T := by
  induction path with
  | rest later => exact later
  | event t_nonneg _ _ _ _ _ after =>
    rw [leave_t, advance_t] at after
    linarith

variable (sound : model.isSound) (covered : model.coversDevice) {limits : model.Limits}
include sound covered

/-- An event that is due at once may come first in a clean path. -/
theorem now {name : Name} (inRange : ∃ reach, InRange limits reach state)
    (due : IsDueTo draws state name)
    (passes : (∀ now, Follows draws state now → Passes draws now ∧ KeepsApart draws now) ∧
      state.t < T) (after : Path draws T True (leave draws state name) n stop) :
    Path draws T True state (n + 1) stop := by
  obtain ⟨_, inRange⟩ := inRange
  have still := advance_zero sound covered inRange
  refine .event (t := 0) le_rfl (fun s s_mem => absurd s_mem.2 (not_lt.mpr s_mem.1))
    (by rwa [still]) (fun unclean => absurd trivial unclean)
      (fun _ => by rwa [still, add_zero]) (by rwa [still])

/-- **Any event that is due may come first** in a clean path: the rest of it leads to the same
end. -/
theorem of_due {name : Name} (inRange : ∃ reach, InRange limits reach state)
    (due : IsDueTo draws state name) (path : Path draws T True state n stop) :
    ∃ m, n = m + 1 ∧ Path draws T True (leave draws state name) m stop := by
  induction n generalizing state name with
  | zero =>
    cases path with
    | rest later quiet =>
      obtain ⟨_, inRange⟩ := inRange
      refine absurd ?_ (quiet 0 ⟨le_rfl, by linarith⟩ name)
      rwa [advance_zero sound covered inRange]
  | succ n step =>
    refine ⟨n, rfl, ?_⟩
    cases path with
    | @event _ _ t other _ t_nonneg quiet due' _ passes after =>
      obtain ⟨reach, inRange⟩ := inRange
      have still := advance_zero sound covered inRange
      obtain rfl : t = 0 := by
        by_contra other
        refine quiet 0 ⟨le_rfl, lt_of_le_of_ne t_nonneg (Ne.symm other)⟩ name ?_
        rwa [still]
      rw [still] at due' passes after
      rw [add_zero] at passes
      obtain ⟨passes, before⟩ := passes trivial
      have keeps := (passes state .none).2
      by_cases same : other = name
      · exact same ▸ after
      -- the other event is due after this one, and this one after the other
      obtain ⟨m, rfl, rest⟩ := step (inRange.leave due')
        (IsDueTo.leave due' due same keeps) after
      rw [leave_comm inRange due' due same keeps] at rest
      refine now sound covered (inRange.leave due)
        (IsDueTo.leave due due' (Ne.symm same) keeps)
          ⟨fun now follows => passes now ((Follows.event .none due).trans follows),
            by rwa [leave_t]⟩ rest

end Path

end MicroSimulator.Model
