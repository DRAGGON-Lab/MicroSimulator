module

public import MicroSimulator.Document.Check.OnlyDivides /- onlyDivides_facts -/
public import MicroSimulator.WellPosedness.Continuity.Crossing /- exists_past_divisionLength -/

/-!
# Cells that only grow and divide cross their thresholds cleanly

A history depends continuously on its start where it crosses its events cleanly. Each event then has
one cause, which is past its threshold right after, no number drawn for it falls on an edge, and
events at one instant do not disturb each other. This module proves all of this for the documents
that `Model.onlyDivides` recognizes.

In such a document no cell waits for a random event, `hazard_eq_zero`, and the length at which it
divides is the only threshold that a cell can reach, `margin_neg`. Nothing presses on a cell, so its
length changes by growth alone, `L' = μ L` with a rate `μ` above a positive number. It is therefore
past the threshold right after it reaches it, `lengthening_pos`. The events of two cells are kept
apart because a division changes nothing of another cell, and without mechanics no joint is ever
pulled apart.

The start has to have no links, since a link could let go. Nothing makes one later, so by induction
on the events this holds along the whole history, and every event adds one cell, `isPlain_stretch`.
What is left is the end of the history, `crossesCleanly_of_length_pos`. If an event falls just
there, nothing says that a start nearby has it too.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {draws : Draws model.names.Chance}
  {state : model.State}

/-- **A state in which nothing but growth goes on**: no pole has a link, and no cell has begun to
wait. -/
structure IsPlain (state : model.State) : Prop where
  /-- no pole has a link -/
  unlinked : ∀ i up, (state.cell i).mark.links up = 0
  /-- no cell has waited for a random event -/
  waited : ∀ i, (state.cell i).waited = 0

section Posture

variable (plain : model.onlyDivides) {now : model.Posture} (i : now.alive)
include plain

/-- The only condition that a cell can meet is the length at which it divides. -/
theorem margin_neg (unlinked : ∀ up, (now.cell i).mark.links up = 0) {kind : model.Condition}
    (other : kind ≠ .divisionLength) : model.margin now i kind < 0 := by
  obtain ⟨off, facts⟩ := onlyDivides_facts plain
  have fact := facts (now.cell i).mark.strain
  cases kind with
  | divisionLength => exact absurd rfl other
  | divisionCondition =>
    refine (min_le_left _ _).trans_lt ?_
    simp [strainOf, fact.divisionCondition, Strain.marginOf]
  | death => simp [margin, strainOf, fact.death, Strain.marginOf]
  | change k => simp [margin, strainOf, Strain.changeCondition, fact.transitions, Strain.marginOf]
  | joint =>
    simp only [margin, model.contacts_eq_none off]
    refine (Finset.sup'_lt_iff _).mpr fun j _ => ?_
    split_ifs
    · simp [Contacts.none, JointLaw.tension]
    · norm_num
  | detach up => simp [margin, slipping, unlinked up]

/-- Nothing happens to it at random. -/
theorem hazard_eq_zero (unlinked : ∀ up, (now.cell i).mark.links up = 0)
    (sort : model.names.Chance) : model.hazard now i sort = 0 := by
  obtain ⟨off, facts⟩ := onlyDivides_facts plain
  cases sort with
  | tumble => simp [hazard, tumbling, holds, off]
  | react s j => simp [hazard, reacting, (facts s).reactions j]
  | meet target => simp [hazard, meeting, strainOf, Strain.meeting, (facts _).transitions]
  | shed m => simp [hazard, shedding, strainOf, (facts _).shedding m, Strain.valueOf]
  | bind up => simp [hazard, binding, linkLaw, off]
  | unbind up => simp [hazard, unbinding, unlinked up]

/-- No division is on an edge. -/
theorem not_onEdge (s : Fin model.names.strains) (u : ℕ → unitInterval)
    (parent : model.names.Cell) : ¬ (model.strain s).OnEdge u parent := by
  have fact := (onlyDivides_facts plain).2 s
  simp [Strain.OnEdge, fact.divisionAxis, fact.shares, fact.anchors]

end Posture

section State

variable (plain : model.onlyDivides)
include plain

/-- **A cell that divides at a length always gets longer.** -/
theorem lengthening_pos {reach : ℝ} (inRange : InRange limits reach state)
    (i : state.alive) (divides : (model.strain (state.cell i).mark.strain).divisionLength ≠ none) :
    0 < lengthening (settled state) i := by
  obtain ⟨off, facts⟩ := onlyDivides_facts plain
  have bears : model.Bears (settled state) := ⟨fun _ => rfl, fun _ => rfl⟩
  have within : InRange limits reach (settled state).toState := inRange
  have load : ((settled state).g i).load = 0 := by
    have forces := bears.forces_eq i
    unfold pushing at forces
    rw [model.pulled_eq_zero off, model.contacts_eq_none off] at forces
    exact congrArg ContactForce.load (forces.trans (Contacts.on_none _ _ _))
  have pressed : shortening (settled state) i = 0 := by
    have C_eq : ((settled state).cell i).C = 0 := inRange.unpressed off i
    unfold shortening press yieldRate
    rw [load, C_eq, mul_zero, zero_div, sub_zero, zero_div]
  have rate : 0 < (model.strainOf (settled state) i).growthRate
      (model.reading (settled state) i) := by
    have positive := (facts (state.cell i).mark.strain).grows divides
    obtain ⟨x, x_eq, sign⟩ := (Option.any_eq_true _ _).mp positive
    obtain ⟨a, a_pos, least⟩ := ((Sight.reads (number := (state.cell i).mark.strain)
      (values := limits.values) limits.finite).growthRate (absent := none) (by simp)
        x_eq).exists_pos_le sign
    exact a_pos.trans_le (least (within.sight bears i))
  have share : model.shareOf (settled state) i = 1 := model.response_eq_one off _
  unfold lengthening growing
  rw [pressed, sub_zero, share, mul_one]
  exact mul_pos rate (state.cell i).rest.L_pos

variable (simple : IsPlain state) (wait_pos : ∀ event, 0 < (draws event).1)
include simple wait_pos

/-- An event is due to a cell only at the length at which it divides. -/
theorem excessOf_neg (name : Name) {cause : model.Condition ⊕ model.names.Chance}
    (other : cause ≠ .inl .divisionLength) : excessOf draws state name cause < 0 := by
  by_cases here : name ∈ state.alive
  · rw [excessOf_eq ⟨name, here⟩]
    cases cause with
    | inl kind =>
      exact margin_neg plain (now := settled state) ⟨name, here⟩ (simple.unlinked _)
        fun same => other (congrArg _ same)
    | inr sort =>
      change (state.cell ⟨name, here⟩).waited sort - draws.wait name _ sort < 0
      rw [simple.waited, Pi.zero_apply, zero_sub]
      exact neg_neg_of_pos (wait_pos _)
  · cases cause <;> simp [excessOf, marginOf, here]

/-- So that is what is due. -/
theorem due_divisionLength {name : Name} (due : IsDueTo draws state name) :
    0 ≤ marginOf state name .divisionLength := by
  obtain ⟨cause, past⟩ := due
  by_contra! before
  by_cases same : cause = .inl .divisionLength
  · subst same
    exact absurd past (not_le.mpr before)
  · exact absurd past (not_le.mpr (excessOf_neg plain simple wait_pos name same))

/-- **The event of a cell leaves two in its place**, and nothing else begins. -/
theorem leave_isPlain {reach : ℝ} (inRange : InRange limits reach state) {name : Name}
    (due : IsDueTo draws state name) : IsPlain (leave draws state name) ∧
      (leave draws state name).alive.card = state.alive.card + 1 := by
  have here := due.mem
  have past := due_divisionLength plain simple wait_pos due
  have lives : marginOf state name .death < 0 :=
    excessOf_neg plain simple wait_pos name (cause := .inl .death) (by simp)
  have found := look_leave_of_divides (draws := draws) (i := ⟨name, here⟩) lives
    (kind := .divisionLength) trivial past
  have each (j : (leave draws state name).alive) :
      (∀ up, ((leave draws state name).cell j).mark.links up = 0) ∧
        ((leave draws state name).cell j).waited = 0 := by
    have look_eq := (look_of_mem j.2).symm.trans (found j)
    have none (up) : (becoming state ⟨name, here⟩).mark.links up = 0 := by
      simp [becoming, changedMark, simple.unlinked]
    split_ifs at look_eq
    · rw [Option.some.inj look_eq]
      exact ⟨fun up => by simp [Strain.daughter, none], rfl⟩
    · rw [Option.some.inj look_eq]
      exact ⟨fun up => by simp [Strain.daughter, none], rfl⟩
    · have before := mem_of_look look_eq.symm
      rw [look_of_mem before] at look_eq
      rw [Option.some.inj look_eq]
      exact ⟨simple.unlinked _, simple.waited _⟩
  refine ⟨⟨fun j => (each j).1, fun j => (each j).2⟩, ?_⟩
  have fresh := inRange.orderly.isFresh ⟨name, here⟩
  rw [leave_of_divides (i := ⟨name, here⟩) draws lives (kind := .divisionLength) trivial past]
  change (insert (Name.daughter name false) (insert (Name.daughter name true)
    (state.alive.erase name))).card = _
  have second : Name.daughter name true ∉ state.alive.erase name := fun mem =>
    fresh true (Finset.mem_of_mem_erase mem)
  have first : Name.daughter name false ∉ insert (Name.daughter name true)
      (state.alive.erase name) := fun mem => by
    rcases Finset.mem_insert.mp mem with same | mem
    · simp [Name.daughter] at same
    · exact fresh false (Finset.mem_of_mem_erase mem)
  rw [Finset.card_insert_of_notMem first, Finset.card_insert_of_notMem second,
    Finset.card_erase_of_mem here]
  have := Finset.card_pos.mpr ⟨name, here⟩
  omega

variable (sound : model.isSound) (covered : model.isCovered)
  (inRange : ∃ reach, InRange limits reach state)
include sound covered inRange

/-- **Such a state passes its events.** -/
theorem passesEvents_of_isPlain : model.coupled.PassesEvents draws state := by
  intro motion solves i due
  have same := postureAt_zero sound covered inRange le_rfl solves
  have due := (isDue_iff_of_eq same i).mp due
  have past := due_divisionLength plain simple wait_pos due
  refine ⟨.inl .divisionLength, fun other here => ?_, not_onEdge plain _ _ _, ?_⟩
  · by_contra different
    exact absurd (here.trans_eq (excess_eq_excessOf same i other))
      (not_le.mpr (excessOf_neg plain simple wait_pos i different))
  obtain ⟨_, within⟩ := inRange
  have divides : (model.strain (state.cell i).mark.strain).divisionLength ≠ none := fun none => by
    have past := past.trans_eq (marginOf_eq (state := state) i .divisionLength)
    simp only [margin, strainOf, settled, none, Option.elim_none] at past
    linarith
  obtain ⟨δ, δ_pos, beyond⟩ := exists_past_divisionLength sound covered within (draws := draws) i
    past (lengthening_pos plain within i divides)
  have solves' := isSolution_solutionOf sound covered within δ_pos.le
  refine ⟨δ, δ_pos, solutionOf state δ, solves', fun t t_mem => ?_⟩
  have along := postureAt_eq_advance sound covered within solves' ⟨t_mem.1.le, t_mem.2⟩
  exact (beyond t t_mem).trans_eq (excess_eq_excessOf along i _).symm

/-- **It keeps them apart.** -/
theorem keepsApart_of_isPlain : model.coupled.KeepsApart draws state := by
  intro motion solves i due j different due' next next_eq further solves' j' own cause
  have same := postureAt_zero sound covered inRange le_rfl solves
  obtain rfl := next_eq.trans (after_eq_leave same i)
  have due := (isDue_iff_of_eq same i).mp due
  have due' := (isDue_iff_of_eq same j).mp due'
  obtain ⟨_, within⟩ := inRange
  have same' := postureAt_zero sound covered (within.leave due) le_rfl solves'
  refine (iff_of_eq (congrArg (0 ≤ ·) (excess_eq_excessOf same' j' cause))).trans
    (Iff.trans ?_ (iff_of_eq (congrArg (0 ≤ ·) (excess_eq_excessOf same j cause).symm)))
  rw [own]
  by_cases joint : cause = .inl .joint
  · subst joint
    exact iff_of_false
      (not_le.mpr (excessOf_neg plain (leave_isPlain plain simple wait_pos within due).1 wait_pos _
        nofun))
      (not_le.mpr (excessOf_neg plain simple wait_pos _ nofun))
  · exact iff_of_eq (congrArg (0 ≤ ·) (excessOf_congr (leave_t draws) leave_c
      (look_leave_other within due due' fun eq => different (Subtype.ext eq.symm)) joint))

/-- What events at one instant leave is such a state too. -/
theorem isPlain_of_leaves {now : model.State} (leaves : model.coupled.Leaves draws state now) :
    IsPlain now ∧ ∃ reach, InRange limits reach now := by
  induction leaves with
  | none => exact ⟨simple, inRange⟩
  | @event now _ motion solves i due before =>
    obtain ⟨simple, inRange⟩ := before
    have same := postureAt_zero sound covered inRange le_rfl solves
    obtain ⟨_, within⟩ := inRange
    have due := (isDue_iff_of_eq same i).mp due
    have left := after_eq_leave (draws := draws) same i
    exact left ▸ ⟨(leave_isPlain plain simple wait_pos within due).1, within.leave due⟩

end State

/-! ### Along a history -/

section History

variable (plain : model.onlyDivides) (sound : model.isSound) (covered : model.isCovered)
  (wait_pos : ∀ event, 0 < (draws event).1)
include plain sound covered wait_pos

omit sound covered wait_pos in
/-- Nothing else begins while the cells grow. -/
theorem isPlain_posture (simple : IsPlain state) {T : ℝ} {motion : MotionFrom state}
    (solves : model.coupled.IsSolution T state motion) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    IsPlain (motion.posture state.t t).toState := by
  have unlinked (s) (s_mem : s ∈ Icc 0 T) (i up) : (motion.cell s i).mark.links up = 0 := by
    rw [solves.mark s s_mem i]
    exact simple.unlinked i up
  refine ⟨unlinked t t_mem, fun i => funext fun sort => ?_⟩
  refine ((solves.waits i sort).eq t t_mem).trans ?_
  have none : (motion.cell 0 i).waited sort = 0 := by
    rw [solves.cell_start]
    exact congrFun (simple.waited i) sort
  rw [none, zero_add]
  refine intervalIntegral.integral_zero_ae (.of_forall fun s s_mem => ?_)
  rw [uIoc_of_le t_mem.1] at s_mem
  exact hazard_eq_zero plain (now := motion.posture state.t s) i
    (unlinked s ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩ i) sort

variable {start : model.State} (simple : IsPlain start)
  (inRange : ∃ reach, InRange limits reach start) {T : ℝ} {N : ℕ} {stretch : ℕ → model.Stretch}
  (history : model.coupled.IsHistory draws start T N stretch)
include simple inRange history

omit sound covered in
/-- **Along a history every event adds one cell**, and nothing else begins. -/
theorem isPlain_stretch (j : ℕ) (j_le : j ≤ N) : IsPlain (stretch j).start ∧
    (∃ reach, InRange limits reach (stretch j).start) ∧
      (stretch j).start.alive.card = start.alive.card + j := by
  induction j with
  | zero =>
    rw [history.starts]
    exact ⟨simple, inRange, rfl⟩
  | succ j step =>
    obtain ⟨simple, ⟨_, within⟩, card⟩ := step (by omega)
    have solves := history.solves j (by omega)
    have last : (stretch j).length ∈ Icc 0 (stretch j).length :=
      ⟨history.length_nonneg j (by omega), le_rfl⟩
    obtain ⟨_, within⟩ := exists_inRange solves within last
    have simple := isPlain_posture plain simple solves last
    have same := postureAt_eq_settled solves last
    obtain ⟨i, next, eq⟩ := history.jumps j (by omega)
    have due := (isDue_iff_of_eq same i).mp next.1
    have left := eq.trans (after_eq_leave same i)
    obtain ⟨simple', card'⟩ := leave_isPlain plain simple wait_pos within due
    rw [left]
    refine ⟨simple', within.leave due, card'.trans ?_⟩
    change (stretch j).start.alive.card + 1 = _
    omega

/-- **Such a history crosses cleanly**, if no event falls just at its end. -/
theorem crossesCleanly_of_length_pos (length_pos : 0 < N → 0 < (stretch N).length) :
    model.coupled.CrossesCleanly draws N stretch := by
  have ends (j) (j_lt : j < N) : IsPlain (stretch j).stop ∧
      ∃ reach, InRange limits reach (stretch j).stop := by
    obtain ⟨simple, ⟨_, within⟩, -⟩ := isPlain_stretch plain wait_pos simple inRange history j
      j_lt.le
    have solves := history.solves j j_lt.le
    have last : (stretch j).length ∈ Icc 0 (stretch j).length :=
      ⟨history.length_nonneg j j_lt.le, le_rfl⟩
    exact ⟨isPlain_posture plain simple solves last, exists_inRange solves within last⟩
  refine ⟨fun j j_lt now leaves => ?_, fun j j_lt now leaves => ?_, length_pos⟩ <;>
  · obtain ⟨simple, inRange⟩ := ends j j_lt
    obtain ⟨simple, inRange⟩ := isPlain_of_leaves plain simple wait_pos sound covered inRange leaves
    first
    | exact passesEvents_of_isPlain plain simple wait_pos sound covered inRange
    | exact keepsApart_of_isPlain plain simple wait_pos sound covered inRange

end History

end MicroSimulator.Model
