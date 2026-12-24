module

public import MicroSimulator.Document.Commute /- leave_comm -/

/-!
# Histories in which simultaneous events come in any order

A *path* is a history written with the three functions of a document: the state advances until an
event is due, an event takes place, and so on until the time is over. Where events are due to
several cells at once, a path takes any of them first, while a history takes that whose name comes
first. This is what a start needs that is near another: the events that fall at one instant from the
one come one after another from the other, in an order that is not known beforehand.

The order makes no difference. Whichever of the events that are due is taken first, the rest of the
path leads to the same end, `Path.of_due`, so a path has one end, `Path.unique`.

A path may be asked to cross its thresholds cleanly. The parameter `clean` says whether it is.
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
      (∀ i : state.alive, i = name →
        ¬ (model.strain (becoming state i).mark.strain).OnEdge (drawn draws state i)
          (state.cell i)) ∧
      ∃ δ > 0, ∀ t ∈ Ioc 0 δ, 0 < excessOf draws (advance state t) name cause

/-- **Paths** from a state to another at the time `T`, through a number of events, for given draws.
A clean path passes the events of each instant, in whatever order they come, and goes on for some
time after the last. -/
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
    (passes : clean →
      (∀ now, Follows draws (advance state t) now → Passes draws now) ∧ state.t + t < T)
    (after : Path draws T clean (leave draws (advance state t) name) n stop) :
    Path draws T clean state (n + 1) stop

namespace Path

variable {draws : Draws model.names.Chance} {T : ℝ} {clean : Prop}
  {state stop : model.State} {n : ℕ}

/-- A path does not end before it starts. -/
theorem le (path : Path draws T clean state n stop) : state.t ≤ T := by
  induction path with
  | rest later => exact later
  | event t_nonneg _ _ _ _ after =>
    rw [leave_t, advance_t] at after
    linarith

/-- A path that need not be clean. -/
theorem forget (path : Path draws T clean state n stop) : Path draws T False state n stop := by
  induction path with
  | rest later quiet => exact .rest later quiet
  | event t_nonneg quiet due _ _ after => exact .event t_nonneg quiet due nofun after

variable (sound : model.isSound) (covered : model.coversDevice) {limits : model.Limits}
include sound covered

/-- An event that is due at once may come first. -/
theorem now {name : Name} (inRange : ∃ reach, InRange limits reach state)
    (due : IsDueTo draws state name)
    (passes : clean → (∀ now, Follows draws state now → Passes draws now) ∧ state.t < T)
    (after : Path draws T clean (leave draws state name) n stop) :
    Path draws T clean state (n + 1) stop := by
  obtain ⟨_, inRange⟩ := inRange
  have still := advance_zero sound covered inRange
  refine .event (t := 0) le_rfl (fun s s_mem => absurd s_mem.2 (not_lt.mpr s_mem.1))
    (by rwa [still]) (by rwa [still, add_zero]) (by rwa [still])

/-- **Any event that is due may come first**: the rest of the path leads to the same end. -/
theorem of_due {name : Name} (inRange : ∃ reach, InRange limits reach state)
    (due : IsDueTo draws state name) (path : Path draws T clean state n stop) :
    ∃ m, n = m + 1 ∧ Path draws T clean (leave draws state name) m stop := by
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
    | @event _ _ t other _ t_nonneg quiet due' passes after =>
      obtain ⟨reach, inRange⟩ := inRange
      have still := advance_zero sound covered inRange
      obtain rfl : t = 0 := by
        by_contra other
        refine quiet 0 ⟨le_rfl, lt_of_le_of_ne t_nonneg (Ne.symm other)⟩ name ?_
        rwa [still]
      rw [still] at due' passes after
      rw [add_zero] at passes
      by_cases same : other = name
      · exact same ▸ after
      -- the other event is due after this one, and this one after the other
      obtain ⟨m, rfl, rest⟩ := step ⟨reach, inRange.leave due'⟩
        (IsDueTo.leave inRange due' due same) after
      rw [leave_comm inRange due' due same] at rest
      refine now sound covered ⟨reach, inRange.leave due⟩
        (IsDueTo.leave inRange due due' (Ne.symm same)) (fun is_clean => ?_) rest
      obtain ⟨passes, before⟩ := passes is_clean
      exact ⟨fun now follows => passes now ((Follows.event .none due).trans follows),
        by rwa [leave_t]⟩

/-- **A path has one end**, whatever the order of its events. -/
theorem unique {clean' : Prop} {n' : ℕ} {stop' : model.State}
    (inRange : ∃ reach, InRange limits reach state) (path : Path draws T clean state n stop)
    (path' : Path draws T clean' state n' stop') : stop = stop' := by
  induction path generalizing n' clean' with
  | rest later quiet =>
    cases path' with
    | rest => rfl
    | @event _ _ t name _ t_nonneg _ due _ after =>
      have before := after.le
      rw [leave_t, advance_t] at before
      exact absurd due (quiet t ⟨t_nonneg, by linarith⟩ name)
  | @event state stop t name n t_nonneg quiet due _ after step =>
    obtain ⟨reach, inRange⟩ := inRange
    cases path' with
    | rest _ quiet' =>
      have before := after.le
      rw [leave_t, advance_t] at before
      exact absurd due (quiet' t ⟨t_nonneg, by linarith⟩ name)
    | @event _ _ t' name' _ t_nonneg' quiet' due' _ after' =>
      obtain rfl : t = t' := by
        rcases lt_trichotomy t t' with before | same | after
        · exact absurd due (quiet' t ⟨t_nonneg, before⟩ name)
        · exact same
        · exact absurd due' (quiet t' ⟨t_nonneg', after⟩ name')
      have within := inRange.advance sound covered t_nonneg
      obtain ⟨m, _, rest⟩ := of_due sound covered (clean := False) within due
        (now sound covered within due' nofun after'.forget)
      obtain ⟨far, within⟩ := within
      exact step ⟨far, within.leave due⟩ rest

end Path

end MicroSimulator.Model
