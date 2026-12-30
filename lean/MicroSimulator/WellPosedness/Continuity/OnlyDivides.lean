module

public import MicroSimulator.Document.Check.OnlyDivides /- onlyDivides_facts -/
public import MicroSimulator.WellPosedness.Continuity.Crossing /- exists_past_divisionLength -/

/-!
# Cells that only grow and divide cross their thresholds cleanly

A history depends continuously on its start where it crosses its events cleanly. Each event then has
one cause, which is past its threshold right after, no number drawn for it falls on an edge, and
events at one instant do not disturb each other. This module proves all of this for the documents
that `Model.onlyDivides` recognizes.

In such a document no cell waits for a random event, `hazard_eq_zero`, and the size at which it
divides is the only threshold that a cell can reach, `margin_neg`. Nothing presses on a cell, so its
length changes by growth alone, `L' = μ L` with a rate `μ` above a positive number,
`lengthening_pos`. Its volume grows with its length. It is therefore past the threshold right after
it reaches it, `exists_past_size`. The events of two cells are kept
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

/-- The only condition that a cell can meet is one on which it divides. -/
theorem margin_neg (unlinked : ∀ up, (now.cell i).mark.links up = 0) {kind : model.Condition}
    (other : ¬ kind.Divides) : model.margin now i kind < 0 := by
  obtain ⟨off, facts⟩ := onlyDivides_facts plain
  have fact := facts (now.cell i).mark.strain
  cases kind with
  | divisionLength | divisionCondition => exact absurd trivial other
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

/-- **A cell that divides always gets longer.** -/
theorem lengthening_pos {reach : ℝ} (inRange : InRange limits reach state)
    (i : state.alive) (divides : (model.strain (state.cell i).mark.strain).divisionLength ≠ none ∨
      (model.strain (state.cell i).mark.strain).divisionCondition ≠ none) :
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

omit plain in
/-- A cell that meets a condition to divide is of a strain that states one. -/
theorem exists_rule (i : state.alive) (past : 0 ≤ marginOf state i .divisionCondition) :
    ∃ rule, (model.strain (state.cell i).mark.strain).divisionCondition = some rule := by
  refine Option.ne_none_iff_exists'.mp fun none => ?_
  have := (past.trans_eq (marginOf_eq i _)).trans (min_le_left _ _)
  simp only [strainOf, settled, none, Strain.marginOf, Option.elim_none] at this
  linarith

omit plain in
/-- A cell that is due to divide is of a strain that states where its cells do. -/
theorem states_of_margin (i : state.alive) {kind : model.Condition} (divides : kind.Divides)
    (past : 0 ≤ marginOf state i kind) :
    (model.strain (state.cell i).mark.strain).divisionLength ≠ none ∨
      (model.strain (state.cell i).mark.strain).divisionCondition ≠ none := by
  cases kind with
  | divisionLength =>
    refine .inl fun none => ?_
    rw [marginOf_eq] at past
    simp only [margin, strainOf, settled, none, Option.elim_none] at past
    linarith
  | divisionCondition =>
    exact .inr (Option.ne_none_iff_exists'.mpr (exists_rule i past))
  | death | change | joint | detach => exact absurd divides id

/-- **A cell meets one of the two conditions on which cells divide**, as its strain states one. -/
theorem divides_unique (i : state.alive) {kind other : model.Condition} (divides : kind.Divides)
    (divides' : other.Divides) (past : 0 ≤ marginOf state i kind)
    (past' : 0 ≤ marginOf state i other) : other = kind := by
  have fact := (onlyDivides_facts plain).2 (state.cell i).mark.strain
  have both (length : 0 ≤ marginOf state i .divisionLength)
      (condition : 0 ≤ marginOf state i .divisionCondition) : False := by
    obtain ⟨rule, stated⟩ := exists_rule i condition
    have length := length.trans_eq (marginOf_eq i _)
    simp only [margin, strainOf, settled, (fact.divisionCondition rule stated).2,
      Option.elim_none] at length
    linarith
  cases kind <;> cases other <;> first
    | rfl
    | exact absurd divides id
    | exact absurd divides' id
    | exact (both past past').elim
    | exact (both past' past).elim

/-- **A cell that divides at a size is past it at once.** -/
theorem exists_past_size (sound : model.isSound) (covered : model.isCovered) {reach : ℝ}
    (inRange : InRange limits reach state) (i : state.alive) {kind : model.Condition}
    (divides : kind.Divides) (past : 0 ≤ marginOf state i kind) :
    ∃ δ > 0, ∀ t ∈ Ioc 0 δ, 0 < marginOf (advance state t) i kind := by
  have longer := lengthening_pos plain inRange i (states_of_margin i divides past)
  obtain ⟨off, facts⟩ := onlyDivides_facts plain
  cases kind with
  | death | change | joint | detach => exact absurd divides id
  | divisionLength =>
    exact exists_past_divisionLength sound covered inRange (draws := fun _ => (0, 0)) i past longer
  | divisionCondition =>
    obtain ⟨rule, stated⟩ := exists_rule i past
    obtain ⟨δ, δ_pos, more⟩ := exists_longer sound covered inRange i longer
    refine ⟨δ, δ_pos, fun t t_mem => ?_⟩
    have more := more t t_mem
    obtain ⟨radius, mark, -⟩ := advance_cell sound covered inRange t_mem.1.le i
    obtain ⟨_, later⟩ := inRange.advance sound covered t_mem.1.le
    have rest := Cell.pressed_eq (inRange.unpressed off i)
    have rest' := Cell.pressed_eq (later.unpressed off i)
    rw [marginOf_eq i] at past
    rw [marginOf_eq (state := advance state t) i]
    have room := past.trans (min_le_right _ _)
    have size := past.trans (min_le_left _ _)
    refine lt_min ?_ ?_
    · have stated' : (model.strainOf (settled (advance state t)) i).divisionCondition =
          some rule := (congrArg (fun mark : Mark model.names =>
            (model.strain mark.strain).divisionCondition) mark).trans stated
      have sized := ((facts _).divisionCondition rule stated).1
      unfold Expression.isSize at sized
      split at sized
      swap
      · exact absurd sized (by simp)
      next op terminal number =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at sized
      -- how far a cell is past the size, before and after
      have margin_eq (now : model.Posture) (i : now.alive)
          (stated : (model.strainOf now i).divisionCondition =
            some (.binary op (.cell terminal) (.constant number))) :
          (model.strainOf now i).marginOf (model.reading now i)
            (model.strainOf now i).divisionCondition =
              (if terminal = .length then (now.rod i).l else (now.cell i).rest.B) - number := by
        rw [stated]
        rcases sized with ⟨rfl | rfl, rfl | rfl⟩ <;>
          simp [Strain.marginOf, Expression.margin, Expression.isSteady, Expression.value, scope,
            reading]
      rw [margin_eq (settled state) i stated] at size
      rw [margin_eq (settled (advance state t)) i stated']
      refine size.trans_lt (sub_lt_sub_right ?_ _)
      split_ifs
      · exact more
      · change (state.cell i).rest.B < ((advance state t).cell i).rest.B
        rw [rest, rest'] at more
        unfold Rod.B
        rw [radius]
        have := (state.cell i).rest.r_pos
        exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    · change 0 < ((advance state t).cell i).pressed.l - 2 * ((advance state t).cell i).rest.r
      change 0 ≤ (state.cell i).pressed.l - 2 * (state.cell i).rest.r at room
      rw [radius]
      linarith

variable (simple : IsPlain state) (wait_pos : ∀ event, 0 < (draws event).1)
include simple wait_pos

/-- An event is due to a cell only on a condition on which it divides. -/
theorem excessOf_neg (name : Name) {cause : model.Condition ⊕ model.names.Chance}
    (other : ∀ kind, cause = .inl kind → ¬ kind.Divides) : excessOf draws state name cause < 0 := by
  by_cases here : name ∈ state.alive
  · rw [excessOf_eq ⟨name, here⟩]
    cases cause with
    | inl kind =>
      exact margin_neg plain (now := settled state) ⟨name, here⟩ (simple.unlinked _)
        (other kind rfl)
    | inr sort =>
      change (state.cell ⟨name, here⟩).waited sort - draws.wait name _ sort < 0
      rw [simple.waited, Pi.zero_apply, zero_sub]
      exact neg_neg_of_pos (wait_pos _)
  · cases cause <;> simp [excessOf, marginOf, here]

/-- So that is what is due. -/
theorem exists_divides {name : Name} (due : IsDueTo draws state name) :
    ∃ kind : model.Condition, kind.Divides ∧ 0 ≤ marginOf state name kind := by
  obtain ⟨cause, past⟩ := due
  by_contra! none
  refine absurd past
    (not_le.mpr (excessOf_neg plain simple wait_pos name fun kind same divides => ?_))
  subst same
  exact absurd past (not_le.mpr (none kind divides))

/-- **The event of a cell leaves two in its place**, and nothing else begins. -/
theorem leave_isPlain {reach : ℝ} (inRange : InRange limits reach state) {name : Name}
    (due : IsDueTo draws state name) : IsPlain (leave draws state name) ∧
      (leave draws state name).alive.card = state.alive.card + 1 := by
  have here := due.mem
  obtain ⟨kind, divides, past⟩ := exists_divides plain simple wait_pos due
  have lives : marginOf state name .death < 0 :=
    excessOf_neg plain simple wait_pos name (cause := .inl .death) (by simp [Condition.Divides])
  have found := look_leave_of_divides (draws := draws) (i := ⟨name, here⟩) lives divides past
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
  rw [leave_of_divides (i := ⟨name, here⟩) draws lives divides past]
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
  obtain ⟨kind, divides, past⟩ := exists_divides plain simple wait_pos due
  refine ⟨.inl kind, fun other here => ?_, not_onEdge plain _ _ _, ?_⟩
  · have here := here.trans_eq (excess_eq_excessOf same i other)
    by_contra different
    refine absurd here (not_le.mpr (excessOf_neg plain simple wait_pos i fun other' eq divides' =>
      different ?_))
    subst eq
    exact congrArg _ (divides_unique (state := state) plain i divides divides' past here)
  obtain ⟨_, within⟩ := inRange
  obtain ⟨δ, δ_pos, beyond⟩ := exists_past_size plain sound covered within i divides past
  have solves' := isSolution_solutionOf sound covered within δ_pos.le
  refine ⟨δ, δ_pos, solutionOf state δ, solves', fun t t_mem => ?_⟩
  have along := postureAt_eq_advance sound covered within solves' ⟨t_mem.1.le, t_mem.2⟩
  exact (beyond t t_mem).trans_eq (excess_eq_excessOf (draws := draws) along i (.inl kind)).symm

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
  have never (kind : model.Condition) : (.inl .joint : model.Condition ⊕ model.names.Chance) =
      .inl kind → ¬ kind.Divides := fun same => Sum.inl_injective same ▸ id
  by_cases joint : cause = .inl .joint
  · subst joint
    exact iff_of_false
      (not_le.mpr (excessOf_neg plain (leave_isPlain plain simple wait_pos within due).1 wait_pos _
        never))
      (not_le.mpr (excessOf_neg plain simple wait_pos _ never))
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
