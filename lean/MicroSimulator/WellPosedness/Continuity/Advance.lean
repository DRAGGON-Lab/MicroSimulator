module

public import MicroSimulator.Coupling.Model.Restart /- IsSolution.restart -/
public import MicroSimulator.WellPosedness.Uniqueness.History /- IsSolution.mono, jump_t -/

/-!
# A document as three functions of its state

Between events a sound document has one solution from every state in range. So the state that it
reaches after a time is a function of the state and the time, `Model.advance`. It obeys the law of a
flow, `advance_advance`: to advance by `s` and then by `t` is to advance by `s + t`.

The margin of a condition and the state that an event leaves are functions of the state as well,
since the places of the cells decide what pushes on each. `Model.marginOf` and `Model.leave` state
them for the name of a cell, and give a value also where no living cell has the name. A history of
the document is then made of these three functions, and whether it depends continuously on its start
is a question about them.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-! ### The posture of a state -/

/-- **The posture of a state**: each cell has the length that its compression leaves it, and the
contacts push as they do where the cells lie. -/
noncomputable def settled (state : model.State) : model.Posture where
  toState := state
  rod i := (state.cell i).pressed
  g := model.pushing (fun i => (state.cell i).mark) fun i => (state.cell i).pressed

/-- A solution is in the posture of its state. -/
theorem postureAt_eq_settled {start : model.State} {T t : ℝ} {motion : MotionFrom start}
    (solves : model.coupled.IsSolution T start motion) (t_mem : t ∈ Icc 0 T) :
    postureAt motion t = settled (postureAt motion t).toState := by
  have rods : motion.rod t = fun i => (motion.cell t i).pressed :=
    funext (solves.rod_eq_pressed t_mem)
  have forces : motion.g t =
      model.pushing (fun i => (motion.cell t i).mark) fun i => (motion.cell t i).pressed :=
    (funext (bears solves t_mem).forces_eq).trans (congrArg (model.pushing _) rods)
  unfold postureAt Motion.posture settled
  rw [forces, rods]

/-! ### The state after a time -/

/-- A motion in which nothing happens. -/
noncomputable def rest (start : model.State) : MotionFrom start where
  cell _ := start.cell
  rod _ i := (start.cell i).pressed
  g _ := model.pushing (fun i => (start.cell i).mark) fun i => (start.cell i).pressed
  u _ := 0
  c _ k := WithLp.toLp 2 (start.c k, 0)

open Classical in
/-- **The solution** from a state for the time `t`, where there is one. -/
noncomputable def solutionOf (start : model.State) (t : ℝ) : MotionFrom start :=
  if some : ∃ motion, model.coupled.IsSolution t start motion then some.choose else rest start

/-- **The state after the time `t`**, if no event comes. -/
noncomputable def advance (start : model.State) (t : ℝ) : model.State :=
  (postureAt (solutionOf start t) t).toState

/-- The time passes. -/
theorem advance_t (start : model.State) (t : ℝ) : (advance start t).t = start.t + t :=
  rfl

section Advance

variable (sound : model.isSound) (covered : model.isCovered) {limits : model.Limits}
  {reach : ℝ} {start : model.State} (inRange : InRange limits reach start) {T s t : ℝ}
include sound covered inRange

/-- The solution from a state in range is one. -/
theorem isSolution_solutionOf (t_nonneg : 0 ≤ t) :
    model.coupled.IsSolution t start (solutionOf start t) := by
  have some := exists_isSolution sound covered inRange t_nonneg
  unfold solutionOf
  rw [dite_eq_left some]
  exact some.choose_spec

/-- **Every solution passes through these states**, in the postures of them. -/
theorem postureAt_eq_advance {motion : MotionFrom start}
    (solves : model.coupled.IsSolution T start motion) (t_mem : t ∈ Icc 0 T) :
    postureAt motion t = settled (advance start t) :=
  (posture_eq_of_isSolution sound covered inRange t_mem.1 (solves.mono t_mem)
    (isSolution_solutionOf sound covered inRange t_mem.1) ⟨t_mem.1, le_rfl⟩).trans
      (postureAt_eq_settled (isSolution_solutionOf sound covered inRange t_mem.1)
        ⟨t_mem.1, le_rfl⟩)

/-- These states have the cells and the signals of the solution. -/
theorem advance_parts {motion : MotionFrom start}
    (solves : model.coupled.IsSolution T start motion) (t_mem : t ∈ Icc 0 T) :
    (advance start t).cell = motion.cell t ∧ ∀ k, (advance start t).c k = (motion.c t k).fst :=
  eq_of_isSolution sound covered inRange t_mem.1
    (isSolution_solutionOf sound covered inRange t_mem.1) (solves.mono t_mem) t ⟨t_mem.1, le_rfl⟩

/-- The states after a time are in range. -/
theorem InRange.advance (t_nonneg : 0 ≤ t) : ∃ far, InRange limits far (advance start t) :=
  exists_inRange (isSolution_solutionOf sound covered inRange t_nonneg) inRange ⟨t_nonneg, le_rfl⟩

/-- **Between events only the numbers of a cell change.** -/
theorem advance_cell (t_nonneg : 0 ≤ t) (i : start.alive) :
    ((Model.advance start t).cell i).rest.r = (start.cell i).rest.r ∧
      ((Model.advance start t).cell i).mark = (start.cell i).mark ∧
      ((Model.advance start t).cell i).chances = (start.cell i).chances := by
  have solves := isSolution_solutionOf sound covered inRange t_nonneg
  have now : t ∈ Icc 0 t := ⟨t_nonneg, le_rfl⟩
  exact ⟨solves.radius t now i, solves.mark t now i, solves.chances t now i⟩

/-- **To advance twice is to advance by the sum of the times.** -/
theorem advance_advance (s_nonneg : 0 ≤ s) (t_nonneg : 0 ≤ t) :
    Model.advance (Model.advance start s) t = Model.advance start (s + t) := by
  have whole := isSolution_solutionOf sound covered inRange (add_nonneg s_nonneg t_nonneg)
  have s_mem : s ∈ Icc 0 (s + t) := ⟨s_nonneg, by linarith⟩
  have later := whole.restart s_mem
  rw [add_sub_cancel_left] at later
  have here := postureAt_eq_advance sound covered inRange whole s_mem
  obtain ⟨_, within⟩ := inRange.advance sound covered s_nonneg
  have states : (postureAt (solutionOf start (s + t)) s).toState = Model.advance start s := by
    rw [here]
    rfl
  have within' := states.symm ▸ within
  have along := congrArg (fun now : model.Posture => now.toState)
    (postureAt_eq_advance sound covered within' later ⟨t_nonneg, le_rfl⟩)
  have clock := congrArg (fun now : model.Posture => now.toState)
    ((solutionOf start (s + t)).posture_after start.t s t)
  rw [← states]
  exact along.symm.trans clock

/-- To advance by no time leaves a state as it is. -/
theorem advance_zero : Model.advance start 0 = start := by
  have solves := isSolution_solutionOf sound covered inRange le_rfl
  have cells := solves.cell_start
  have signals := funext solves.c_start
  unfold Model.advance postureAt Motion.posture
  simp only [add_zero, cells, signals]

end Advance

/-! ### Margins and events by name -/

open Classical in
/-- **The margin of a condition** of the cell with a name, which is never reached where no living
cell has it. -/
noncomputable def marginOf (state : model.State) (name : Name) (kind : model.Condition) : ℝ :=
  if alive : name ∈ state.alive then model.margin (settled state) ⟨name, alive⟩ kind else -1

open Classical in
/-- **How far the cell with a name is past a cause** of an event: a condition, or the wait for its
next random event of a sort. -/
noncomputable def excessOf (draws : Draws model.names.Chance) (state : model.State) (name : Name) :
    model.Condition ⊕ model.names.Chance → ℝ
  | .inl kind => marginOf state name kind
  | .inr sort => if alive : name ∈ state.alive then
      (state.cell ⟨name, alive⟩).waited sort - draws.wait name (state.cell ⟨name, alive⟩) sort
    else -1

/-- **An event is due** to the cell with a name, for given draws. -/
def IsDueTo (draws : Draws model.names.Chance) (state : model.State) (name : Name) : Prop :=
  ∃ cause, 0 ≤ excessOf draws state name cause

open Classical in
/-- **What the event of the cell with a name leaves**, for given draws. -/
noncomputable def leave (draws : Draws model.names.Chance) (state : model.State) (name : Name) :
    model.State :=
  if alive : name ∈ state.alive then
    model.events.after draws (settled state) ⟨name, alive⟩
  else state

variable {draws : Draws model.names.Chance} {state : model.State} {name : Name}

/-- The margins of a living cell. -/
theorem marginOf_eq (i : state.alive) (kind : model.Condition) :
    marginOf state i kind = model.margin (settled state) i kind :=
  dite_eq_left i.2

/-- What the event of a living cell leaves. -/
theorem leave_eq (draws : Draws model.names.Chance) (i : state.alive) :
    leave draws state i = model.events.after draws (settled state) i :=
  dite_eq_left i.2

/-- **A cell of a state after its change of strain and after its joint and its links let go**, or as
it is where none of these is due. -/
noncomputable def becoming (state : model.State) (i : state.alive) :
    model.names.Cell :=
  { state.cell i with
    mark := model.changedMark (state.cell i).mark fun kind => 0 ≤ marginOf state i kind }

/-- It is what it is in the posture of the state. -/
theorem changed_settled (i : state.alive) : model.changed (settled state) i = becoming state i := by
  unfold changed becoming
  simp only [marginOf_eq]
  rfl

/-- A cell to which no change of strain is due, and whose joint and links hold, stays as it is. -/
theorem becoming_of_not {i : state.alive} (stays : ∀ k, marginOf state i (.change k) < 0)
    (holds : marginOf state i .joint < 0) (sticks : ∀ up, marginOf state i (.detach up) < 0) :
    becoming state i = state.cell i := by
  have sticks (up) : ¬ 0 ≤ marginOf state i (.detach up) := not_le.mpr (sticks up)
  unfold becoming changedMark tipsIn
  simp only [nextOf_of_not fun k => not_le.mpr (stays k), ite_eq_right (not_le.mpr holds), true_or,
    ite_true, sticks, ite_false]

/-- **The event of a cell is on an edge**, for given draws, if it has this cause. -/
def IsOnEdge (draws : Draws model.names.Chance) (state : model.State) (i : state.alive) :
    model.Condition ⊕ model.names.Chance → Prop
  | .inl _ =>
    (model.strain (becoming state i).mark.strain).OnEdge (draws.ofDivision i) (state.cell i)
  | .inr sort => model.IsChanceOnEdge (state.cell i) sort (draws.ofChance i (state.cell i) sort)

/-- It is on one in the state as it is in the model. -/
theorem isOnEdge_iff (i : state.alive) (cause : model.Condition ⊕ model.names.Chance) :
    IsOnEdge draws state i cause ↔ model.events.OnEdge (settled state) i cause
      (draws.ofCause i ((settled state).cell i) cause) := by
  cases cause with
  | inl kind => exact iff_of_eq (by rw [IsOnEdge, ← changed_settled]; rfl)
  | inr sort => exact Iff.rfl

/-- How far a living cell is past a cause. -/
theorem excessOf_eq (i : state.alive) (cause : model.Condition ⊕ model.names.Chance) :
    excessOf draws state i cause = model.events.excess draws (settled state) i cause := by
  cases cause with
  | inl kind => exact marginOf_eq i kind
  | inr sort => exact dite_eq_left i.2

/-- An event is due only to a cell that is alive. -/
theorem IsDueTo.mem (due : IsDueTo draws state name) : name ∈ state.alive := by
  obtain ⟨cause, past⟩ := due
  by_contra gone
  cases cause <;> simp only [excessOf, marginOf, dite_eq_right gone] at past <;> norm_num at past

/-- **An event is due by name as it is due in the model.** -/
theorem isDue_iff (i : state.alive) :
    model.events.IsDue draws (settled state) i ↔ IsDueTo draws state i :=
  exists_congr fun cause => iff_of_eq (congrArg (0 ≤ ·) (excessOf_eq i cause).symm)

/-- **An event keeps a colony in range**, of a farther reach where a cell sheds. -/
theorem InRange.leave {limits : model.Limits} {reach : ℝ} (inRange : InRange limits reach state)
    (due : IsDueTo draws state name) : ∃ far, InRange limits far (leave draws state name) := by
  rw [leave_eq draws ⟨name, due.mem⟩]
  exact ⟨_, InRange.after (now := settled state) inRange
    ((isDue_iff ⟨name, due.mem⟩).mpr due)⟩

/-- An event takes no time. -/
theorem leave_t (draws : Draws model.names.Chance) :
    (Model.leave draws state name).t = state.t := by
  unfold Model.leave
  split_ifs
  · exact after_t _ _ _
  · rfl

end MicroSimulator.Model
