module

public import MicroSimulator.WellPosedness.Uniqueness.History /- proceeds -/
public import MicroSimulator.WellPosedness.Continuity.Path /- Path, Follows, Passes -/

/-!
# A history is a path

`CoupledModel.IsHistory` speaks of motions and their postures, and holds for any model. `Path` says
the same of a document with the three functions of its state. `Path.of_isHistory` turns the first
into the second, and a history that crosses cleanly into a clean path.
-/

@[expose] public section

open Set

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {draws : Draws model.names.Chance}
  {start state : model.State}

/-! ### A posture is that of a state -/

/-- What an event leaves of a posture is what it leaves of the state. -/
theorem after_eq_leave {now : model.Posture} (same : now = settled state) (i : now.alive) :
    model.events.after draws now i = leave draws state i := by
  subst same
  exact (leave_eq draws (i : state.alive)).symm

/-- A cell is as far past a cause in the posture as in the state. -/
theorem excess_eq_excessOf {now : model.Posture} (same : now = settled state) (i : now.alive)
    (cause : model.Condition ⊕ model.names.Chance) :
    model.events.excess draws now i cause = excessOf draws state i cause := by
  subst same
  exact (excessOf_eq (i : state.alive) cause).symm

section Translate

/-- An event is due in a posture as it is in the state. -/
theorem isDue_iff_of_eq {now : model.Posture} (same : now = settled state)
    (i : now.alive) :
    model.events.IsDue draws now i ↔ IsDueTo draws state i := by
  subst same
  exact isDue_iff i

/-- Where no event is due in a posture, none is in the state. -/
theorem not_isDueTo_of_eq {now : model.Posture} (same : now = settled state)
    (quiet : ∀ i, ¬ model.events.IsDue draws now i)
    (name : Name) : ¬ IsDueTo draws state name := by
  subst same
  exact fun due => quiet ⟨name, due.mem⟩ ((isDue_iff_of_eq rfl _).mpr due)

variable (sound : model.isSound) (covered : model.coversDevice)
include sound covered

/-- A motion starts in the posture of its start. -/
theorem postureAt_zero (inRange : ∃ reach, InRange limits reach state) {T : ℝ} (T_nonneg : 0 ≤ T)
    {motion : MotionFrom state} (solves : model.coupled.IsSolution T state motion) :
    motion.posture state.t 0 = settled state := by
  obtain ⟨_, inRange⟩ := inRange
  refine (postureAt_eq_advance sound covered inRange solves ⟨le_rfl, T_nonneg⟩).trans ?_
  rw [advance_zero sound covered inRange]

/-- **What follows a state is what its events leave in the model.** -/
theorem leaves_of_follows (inRange : ∃ reach, InRange limits reach start)
    (follows : Follows draws start state) :
    model.coupled.Leaves draws start state ∧ ∃ reach, InRange limits reach state := by
  induction follows with
  | none => exact ⟨.none, inRange⟩
  | @event now name _ due before =>
    obtain ⟨before, reach, within⟩ := before
    refine ⟨?_, within.leave due⟩
    obtain ⟨motion, solves⟩ := exists_isSolution sound covered within le_rfl
    have same := postureAt_zero sound covered ⟨reach, within⟩ le_rfl solves
    have left := after_eq_leave (draws := draws) same ⟨name, due.mem⟩
    exact left ▸ .event before solves
      ((isDue_iff_of_eq same ⟨name, due.mem⟩).mpr due)

omit sound covered in
/-- An event that is not on an edge in the posture is not on one in the state. -/
theorem decided_of_eq {now : model.Posture} (same : now = settled state) {i : now.alive}
    {cause : model.Condition ⊕ model.names.Chance}
    (decided : ¬ model.events.OnEdge now i cause (draws.ofCause i (now.cell i) cause))
    (j : state.alive) (own : (j : Name) = i) : ¬ IsOnEdge draws state j cause := by
  subst same
  obtain rfl : j = i := Subtype.ext own
  exact fun edge => decided ((isOnEdge_iff j cause).mp edge)

/-- **A state that passes its events in the model passes them in the document.** -/
theorem passes_of_passesEvents (inRange : ∃ reach, InRange limits reach state)
    (passes : model.coupled.PassesEvents draws state) : Passes draws state := by
  intro name due
  obtain ⟨reach, within⟩ := inRange
  obtain ⟨motion, solves⟩ := exists_isSolution sound covered within le_rfl
  have same := postureAt_zero sound covered ⟨reach, within⟩ le_rfl solves
  obtain ⟨cause, one, decided, δ, δ_pos, further, solves', past⟩ :=
    passes motion solves ⟨name, due.mem⟩ ((isDue_iff_of_eq same ⟨name, due.mem⟩).mpr due)
  refine ⟨cause, fun other here =>
    one other (here.trans_eq (excess_eq_excessOf same ⟨name, due.mem⟩ other).symm),
    decided_of_eq same decided, δ, δ_pos, fun t t_mem => ?_⟩
  have along := postureAt_eq_advance sound covered within solves' ⟨t_mem.1.le, t_mem.2⟩
  exact (past t t_mem).trans_eq (excess_eq_excessOf along ⟨name, _⟩ cause)

/-- **A state that keeps its events apart in the model keeps them so in the document.** -/
theorem keepsApart_of_eq (inRange : ∃ reach, InRange limits reach state)
    (keeps : model.coupled.KeepsApart draws state) : KeepsApart draws state := by
  intro name due other different due' cause
  obtain ⟨reach, within⟩ := inRange
  obtain ⟨motion, solves⟩ := exists_isSolution sound covered within le_rfl
  have same := postureAt_zero sound covered ⟨reach, within⟩ le_rfl solves
  have within' := within.leave due
  obtain ⟨further, solves'⟩ := exists_isSolution sound covered within'.choose_spec le_rfl
  have same' := postureAt_zero sound covered within' le_rfl solves'
  have alive : other ∈ (leave draws state name).alive := mem_of_look
    ((look_leave_other within due due' different.symm).trans (look_of_mem due'.mem))
  have apart := keeps motion solves ⟨name, due.mem⟩
    ((isDue_iff_of_eq same ⟨name, due.mem⟩).mpr due) ⟨other, due'.mem⟩
    (fun own => different (congrArg Subtype.val own))
    ((isDue_iff_of_eq same ⟨other, due'.mem⟩).mpr due') _
    (after_eq_leave same ⟨name, due.mem⟩).symm further solves' ⟨other, alive⟩ rfl cause
  exact (iff_of_eq (congrArg (0 ≤ ·) (excess_eq_excessOf same' ⟨other, alive⟩ cause).symm)).trans
    (apart.trans (iff_of_eq (congrArg (0 ≤ ·) (excess_eq_excessOf same ⟨other, due'.mem⟩ cause))))

/-- **A history is a path**, and a clean one if it crosses its thresholds cleanly. -/
theorem Path.of_isHistory (inRange : ∃ reach, InRange limits reach start) {T : ℝ} {N : ℕ}
    {stretch : ℕ → model.Stretch} (history : model.coupled.IsHistory draws start T N stretch)
    {clean : Prop} (crosses : clean → model.coupled.CrossesCleanly draws N stretch) :
    Path draws T clean start N (stretch N).stop := by
  have posture_eq (j : ℕ) (j_le : j ≤ N) (within : ∃ reach, InRange limits reach (stretch j).start)
      (t : ℝ) (t_mem : t ∈ Icc 0 (stretch j).length) :
      (stretch j).posture t = settled (advance (stretch j).start t) := by
    obtain ⟨_, within⟩ := within
    exact postureAt_eq_advance sound covered within (history.solves j j_le) t_mem
  have quiet (j : ℕ) (j_le : j ≤ N) (within : ∃ reach, InRange limits reach (stretch j).start)
      (t : ℝ) (t_mem : t ∈ Ico 0 (stretch j).length) (name : Name) :
      ¬ IsDueTo draws (advance (stretch j).start t) name := by
    have far : ∃ reach, InRange limits reach (advance (stretch j).start t) := by
      obtain ⟨_, within⟩ := within
      exact within.advance sound covered t_mem.1
    exact not_isDueTo_of_eq (posture_eq j j_le within t ⟨t_mem.1, t_mem.2.le⟩)
      (history.quiet j j_le t t_mem) name
  have from_stretch (n j : ℕ) (sum : j + n = N)
      (within : ∃ reach, InRange limits reach (stretch j).start) :
      Path draws T clean (stretch j).start n (stretch N).stop ∧
        (clean → 0 < N → (stretch j).start.t < T) := by
    induction n generalizing j with
    | zero =>
      obtain rfl : j = N := by omega
      have nonneg := history.length_nonneg j le_rfl
      have length : (stretch j).length = T - (stretch j).start.t :=
        eq_sub_of_add_eq' history.ends
      have last := posture_eq j le_rfl within _ ⟨nonneg, le_rfl⟩
      have stop : (stretch j).stop = advance (stretch j).start (T - (stretch j).start.t) := by
        rw [← length]
        exact (congrArg (fun now : model.Posture => now.toState) last).trans rfl
      rw [stop]
      refine ⟨.rest (by linarith) fun t t_mem name => ?_, fun is_clean some => by
        linarith [(crosses is_clean).length_pos some]⟩
      rw [← length] at t_mem
      rcases t_mem.2.lt_or_eq with before | rfl
      · exact quiet j le_rfl within t ⟨t_mem.1, before⟩ name
      · have far : ∃ reach,
            InRange limits reach (advance (stretch j).start (stretch j).length) := by
          obtain ⟨_, within⟩ := within
          exact within.advance sound covered nonneg
        exact not_isDueTo_of_eq last history.settled name
    | succ n step =>
      have j_lt : j < N := by omega
      have nonneg := history.length_nonneg j j_lt.le
      have last := posture_eq j j_lt.le within _ ⟨nonneg, le_rfl⟩
      obtain ⟨i, next, jumps⟩ := history.jumps j j_lt
      have far : ∃ reach, InRange limits reach (advance (stretch j).start (stretch j).length) := by
        obtain ⟨_, within⟩ := within
        exact within.advance sound covered nonneg
      have due := (isDue_iff_of_eq last i).mp next.1
      have left := jumps.trans (after_eq_leave last i)
      have within' : ∃ reach, InRange limits reach (stretch (j + 1)).start := by
        obtain ⟨reach, far⟩ := far
        exact (left ▸ far.leave due)
      obtain ⟨after, before⟩ := step (j + 1) (by omega) within'
      have clock : (stretch (j + 1)).start.t = (stretch j).start.t + (stretch j).length := by
        rw [left, leave_t, advance_t]
      refine ⟨?_, fun is_clean some => by linarith [before is_clean some]⟩
      have first (other : Name) (before : other < i) :
          ¬ IsDueTo draws (advance (stretch j).start (stretch j).length) other := fun due' =>
        next.2 ⟨other, due'.mem⟩ before ((isDue_iff_of_eq last ⟨other, due'.mem⟩).mpr due')
      refine .event nonneg (quiet j j_lt.le within) due (fun _ => first)
        (fun is_clean => ⟨fun now follows => ?_, ?_⟩) (left ▸ after)
      · obtain ⟨leaves, within⟩ := leaves_of_follows sound covered far follows
        have stop : (stretch j).stop = advance (stretch j).start (stretch j).length :=
          (congrArg (fun now : model.Posture => now.toState) last).trans rfl
        exact ⟨passes_of_passesEvents sound covered within
          ((crosses is_clean).passes j j_lt now (stop ▸ leaves)),
          keepsApart_of_eq sound covered within
            ((crosses is_clean).apart j j_lt now (stop ▸ leaves))⟩
      · exact clock ▸ before is_clean (by omega)
  have whole := (from_stretch N 0 (by omega) (history.starts ▸ inRange)).1
  rwa [history.starts] at whole

end Translate

end MicroSimulator.Model
