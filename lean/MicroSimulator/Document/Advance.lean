module

public import MicroSimulator.Coupling.Restart /- IsSolution.restart -/
public import MicroSimulator.Document.History /- IsSolution.mono, jump_t -/

/-!
# A document as three functions of its state

Between events a sound document has one solution from every state in range. So the state that it
reaches after a time is a function of the state and the time, `Model.advance`. It obeys the law of a
flow, `advance_advance`: to advance by `s` and then by `t` is to advance by `s + t`.

The margin of a condition and the state that an event leaves are functions of the state as well,
since nothing loads a cell that does not push. `Model.marginOf` and `Model.leave` state them for the
name of a cell, and give a value also where no living cell has the name. A history of the document
is then made of these three functions, and whether it depends continuously on its start is a
question about them.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-! ### The posture of a state -/

/-- **The posture of a state** whose cells bear no load. -/
def settled (state : model.State) : model.Posture where
  toState := state
  rod i := (state.cell i).rest
  g _ := ⟨0, 0, 0, 0⟩

/-- A solution is in the posture of its state. -/
theorem postureAt_eq_settled {start : model.State} {T t : ℝ} {motion : MotionFrom start}
    (solves : model.coupled.IsSolution T start motion) (unpressed : ∀ i, (start.cell i).C = 0)
    (t_mem : t ∈ Icc 0 T) :
    postureAt motion t = settled (postureAt motion t).toState := by
  have rods : motion.rod t = fun i => (motion.cell t i).rest :=
    funext fun i => rod_eq solves unpressed t_mem i
  have forces : motion.g t = fun _ => ⟨0, 0, 0, 0⟩ := funext fun i => solves.contact t t_mem i
  unfold postureAt Motion.posture settled
  rw [rods, forces]

/-! ### The state after a time -/

/-- A motion in which nothing happens. -/
noncomputable def rest (start : model.State) : MotionFrom start where
  cell _ := start.cell
  rod _ i := (start.cell i).rest
  g _ _ := ⟨0, 0, 0, 0⟩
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

variable (sound : model.isSound) (covered : model.coversDevice) {limits : model.Limits}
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
        inRange.unpressed ⟨t_mem.1, le_rfl⟩)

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
    ((Model.advance start t).cell i).rest.x = (start.cell i).rest.x ∧
      ((Model.advance start t).cell i).rest.p = (start.cell i).rest.p ∧
      ((Model.advance start t).cell i).rest.r = (start.cell i).rest.r ∧
      ((Model.advance start t).cell i).C = (start.cell i).C ∧
      ((Model.advance start t).cell i).mark = (start.cell i).mark ∧
      ((Model.advance start t).cell i).events = (start.cell i).events ∧
      ((Model.advance start t).cell i).waited = (start.cell i).waited := by
  have solves := isSolution_solutionOf sound covered inRange t_nonneg
  have now : t ∈ Icc 0 t := ⟨t_nonneg, le_rfl⟩
  have waited := congrArg Cell.waited (congrFun (cell_eq solves inRange.unpressed now) i)
  exact ⟨x_eq solves now i, p_eq solves now i, solves.radius t now i,
    (C_eq solves inRange.unpressed now i).trans (inRange.unpressed i).symm, solves.mark t now i,
    solves.events t now i, waited⟩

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
noncomputable def marginOf (state : model.State) (name : Name) (kind : Condition) : ℝ :=
  if alive : name ∈ state.alive then model.margin (settled state) ⟨name, alive⟩ kind else -1

/-- **An event is due** to the cell with a name. -/
def IsDueTo (state : model.State) (name : Name) : Prop :=
  ∃ kind, 0 ≤ marginOf state name kind

open Classical in
/-- **What the event of the cell with a name leaves**, for given draws. -/
noncomputable def leave (draws : Draws) (state : model.State) (name : Name) : model.State :=
  if alive : name ∈ state.alive then
    model.jump (settled state) ⟨name, alive⟩ (draws.next (settled state) ⟨name, alive⟩).2
  else state

variable {state : model.State} {name : Name}

/-- The margins of a living cell. -/
theorem marginOf_eq (i : state.alive) (kind : Condition) :
    marginOf state i kind = model.margin (settled state) i kind :=
  dite_eq_left i.2

/-- What the event of a living cell leaves. -/
theorem leave_eq (draws : Draws) (i : state.alive) :
    leave draws state i = model.jump (settled state) i (draws.next (settled state) i).2 :=
  dite_eq_left i.2

/-- An event is due only to a cell that is alive. -/
theorem IsDueTo.mem (due : IsDueTo state name) : name ∈ state.alive := by
  obtain ⟨kind, past⟩ := due
  by_contra gone
  unfold marginOf at past
  rw [dite_eq_right gone] at past
  norm_num at past

/-- **An event is due by name as it is due in the model**, for draws whose waits are positive. -/
theorem isDue_iff {draws : Draws} (waits : ∀ name, 0 < (draws name).1) {limits : model.Limits}
    {reach : ℝ} (inRange : InRange limits reach state) (i : state.alive) :
    model.events.IsDue draws (settled state) i ↔ IsDueTo state i := by
  constructor
  · intro due
    obtain ⟨kind, past⟩ := inRange.orderly.exists_margin (now := settled state) waits due
    exact ⟨kind, past.trans_eq (marginOf_eq i kind).symm⟩
  · rintro ⟨kind, past⟩
    exact ⟨some kind, past.trans_eq (marginOf_eq i kind)⟩

/-- **An event keeps a colony in range.** -/
theorem InRange.leave {limits : model.Limits} {reach : ℝ} (inRange : InRange limits reach state)
    (due : IsDueTo state name) (draws : Draws) :
    InRange limits reach (leave draws state name) := by
  have alive := due.mem
  obtain ⟨kind, past⟩ := due
  rw [leave_eq draws ⟨name, alive⟩]
  exact InRange.jump (now := settled state) inRange
    ⟨kind, past.trans_eq (marginOf_eq ⟨name, alive⟩ kind)⟩ _

/-- An event takes no time. -/
theorem leave_t (draws : Draws) : (Model.leave draws state name).t = state.t := by
  unfold Model.leave
  split_ifs
  · exact jump_t _ _ _
  · rfl

end MicroSimulator.Model
