module

public import MicroSimulator.WellPosedness.Clean.Relength /- drawsLengths_facts, withLength -/
public import MicroSimulator.WellPosedness.Continuity.Crossing /- excessOf_congr -/

/-!
# Colonies whose cells divide at drawn lengths

In a document that `Model.drawsLengths` recognizes, a cell meets two conditions at most, that she
is as long as the length drawn for her and the one on which she dies, `marginOf_neg_of_drawn`. The
states that such a colony can come to are described by `IsSimple`. No cell is linked or hangs by a
joint, none has waited for an event that never comes, and the length at which each divides is one
that could be drawn and leaves room for two daughters. The names matter as well. A cell is named
after a founder or as the daughter of another, and no cell of the colony descends from another, so a
name that is gone never comes back.

A colony stays such a one while time passes, `IsSimple.advance`. An event leaves nothing of a cell
that dies, two daughters, or the cell after a random event, `look_leave_cases`, and the colony is
such a one again, `IsSimple.leave`. A daughter can be born longer than where she divides, and then
she divides at once. In a strain whose cells die this is excluded: if no cell is too long,
`HasShortDaughters`, a daughter is shorter than where she divides, `daughter_short`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {draws : Draws model.names.Chance}
  {state : model.State}

/-- **The sorts of random event that never come**: no link binds, and no particle is shed. -/
def IsIdle : model.names.Chance → Prop
  | .bind _ | .shed _ => True
  | .tumble | .react .. | .meet _ | .unbind _ => False

/-- **States of a colony whose cells divide at drawn lengths**, and to which little else happens. -/
structure IsSimple (limits : model.Limits) (state : model.State) : Prop where
  /-- the state is in range -/
  inRange : ∃ reach, InRange limits reach state
  /-- every name is that of a founder, or that of a daughter -/
  named : ∀ i ∈ state.alive, (∃ n, i = [n]) ∨
    ∃ parent : Name, parent ≠ [] ∧ ∃ second, i = parent.daughter second
  /-- no cell descends from another -/
  apart : ∀ i ∈ state.alive, ∀ j ∈ state.alive, i <+: j → i = j
  /-- no pole has a link -/
  unlinked : ∀ i up, (state.cell i).mark.links up = 0
  /-- no cell has begun to wait for what never comes -/
  idle : ∀ i sort, IsIdle sort → (state.cell i).waited sort = 0
  /-- no cell hangs by a joint -/
  free : ∀ i, (state.cell i).mark.tips.upper = none
  /-- a cell divides where she has room, at a length that could be drawn -/
  lengths : ∀ i length, (model.strain (state.cell i).mark.strain).divisionLength = some length →
    ∀ lower upper, length = ⟨.uniform lower upper, none, none⟩ →
      2 * ((model.rangeOf (state.cell i).mark.strain).greatestRadius : ℝ) ≤
        (state.cell i).mark.divisionLength ∧
      ((model.strain (state.cell i).mark.strain).addsLength = false →
        (state.cell i).mark.divisionLength ≤ (upper : ℝ))

/-- **No cell is so long that a daughter could divide at once**, in a strain in which none may. -/
def HasShortDaughters (state : model.State) : Prop :=
  ∀ i length, (model.strain (state.cell i).mark.strain).divisionLength = some length →
    ∀ lower upper, length = ⟨.uniform lower upper, none, none⟩ →
      (model.strain (state.cell i).mark.strain).mayBeLong = false →
        (state.cell i).pressed.l ≤
          lower + 2 * ((model.rangeOf (state.cell i).mark.strain).leastRadius : ℝ)

section Margins

variable (drawn : model.drawsLengths) (simple : IsSimple limits state)
include drawn simple

/-- **Such a cell meets two conditions at most**, that on her length and that on which she dies. -/
theorem marginOf_neg_of_drawn (name : Name) {kind : model.Condition}
    (other : kind ≠ .divisionLength) (stays : kind ≠ .death) : marginOf state name kind < 0 := by
  by_cases here : name ∈ state.alive
  swap
  · simp [marginOf, here]
  have fact := (drawsLengths_facts drawn).2 (state.cell ⟨name, here⟩).mark.strain
  by_cases joint : kind = .joint
  · subst joint
    exact marginOf_joint_of_free ⟨name, here⟩ (simple.free _)
  rw [marginOf_eq ⟨name, here⟩]
  cases kind with
  | divisionLength => exact absurd rfl other
  | joint => exact absurd rfl joint
  | divisionCondition =>
    refine (min_le_left _ _).trans_lt ?_
    change (model.strain (state.cell ⟨name, here⟩).mark.strain).marginOf _
      (model.strain (state.cell ⟨name, here⟩).mark.strain).divisionCondition < 0
    rw [fact.divisionCondition]
    simp [Strain.marginOf]
  | death => exact absurd rfl stays
  | change k =>
    change (model.strain (state.cell ⟨name, here⟩).mark.strain).marginOf _
      ((model.strain (state.cell ⟨name, here⟩).mark.strain).changeCondition k) < 0
    simp [Strain.changeCondition, fact.transitions, Strain.marginOf]
  | detach up =>
    change model.slipping (state.cell ⟨name, here⟩).mark _ up < 0
    simp [slipping, simple.unlinked]

/-- How far a cell is past the length at which she divides. -/
theorem marginOf_divisionLength (i : state.alive) {length : Distribution}
    (divides : (model.strain (state.cell i).mark.strain).divisionLength = some length) :
    marginOf state i .divisionLength =
      (state.cell i).pressed.l - (state.cell i).mark.divisionLength := by
  have thick := simple.inRange.choose_spec.greatest_radius i
  obtain ⟨lower, upper, even, -⟩ :=
    ((drawsLengths_facts drawn).2 (state.cell i).mark.strain).divisionLength length divides
  have room := (simple.lengths i length divides lower upper even).1
  rw [marginOf_eq]
  change (model.strain (state.cell i).mark.strain).divisionLength.elim (-1) _ = _
  rw [divides]
  exact min_eq_left (sub_le_sub_left ((mul_le_mul_of_nonneg_left thick zero_le_two).trans room) _)

omit drawn simple in
/-- A cell of a strain that states no length does not come to one. -/
theorem marginOf_divisionLength_none (i : state.alive)
    (none : (model.strain (state.cell i).mark.strain).divisionLength = none) :
    marginOf state i .divisionLength = -1 := by
  rw [marginOf_eq]
  change (model.strain (state.cell i).mark.strain).divisionLength.elim (-1) _ = _
  rw [none]
  rfl

omit drawn simple in
/-- A cell of a strain that states no condition on which its cells die is not due to. -/
theorem marginOf_death_of_none (i : state.alive)
    (none : (model.strain (state.cell i).mark.strain).death = none) :
    marginOf state i .death < 0 := by
  rw [marginOf_eq]
  change (model.strain (state.cell i).mark.strain).marginOf _
    (model.strain (state.cell i).mark.strain).death < 0
  rw [none]
  simp [Strain.marginOf]

/-- Where no cell is past the length at which she divides, none is too long. -/
theorem hasShortDaughters_of_below
    (below : ∀ i : state.alive, marginOf state i .divisionLength ≤ 0) :
    HasShortDaughters state := by
  intro i length divides lower upper even limited
  have adds : (model.strain (state.cell i).mark.strain).addsLength = false := by
    simp only [Strain.mayBeLong, Bool.or_eq_false_iff] at limited
    exact limited.1
  obtain ⟨lower', upper', even', -, -, short, -⟩ :=
    ((drawsLengths_facts drawn).2 (state.cell i).mark.strain).divisionLength length divides
  have most := (simple.lengths i length divides lower upper even).2 adds
  have near := below i
  rw [marginOf_divisionLength drawn simple i divides] at near
  subst even
  simp only [Distribution.mk.injEq, Spread.uniform.injEq, and_true] at even'
  obtain ⟨rfl, rfl⟩ := even'
  have short := short.resolve_left (by simp [limited])
  have : (upper : ℝ) - 2 * ((model.rangeOf (state.cell i).mark.strain).leastRadius : ℝ) ≤
      lower := by exact_mod_cast short
  linarith

/-- A cell becomes nothing else before she divides. -/
theorem becoming_of_drawn (i : state.alive) : becoming state i = state.cell i :=
  becoming_of_not (fun _ => marginOf_neg_of_drawn drawn simple i (by simp) (by simp))
    (marginOf_neg_of_drawn drawn simple i (by simp) (by simp))
    fun _ => marginOf_neg_of_drawn drawn simple i (by simp) (by simp)

end Margins

/-! ### An event -/

section Event

variable (drawn : model.drawsLengths) (simple : IsSimple limits state)
include drawn simple

open Classical in
/-- **What an event leaves**: nothing of a cell that dies, two daughters, or the cell after a random
event, and nothing else is other than it was. -/
theorem look_leave_cases {name : Name} (due : IsDueTo draws state name) :
    (0 ≤ marginOf state name .death ∧ ∀ other, look (leave draws state name) other =
      if other = name then none else look state other) ∨
    (marginOf state name .death < 0 ∧ ∃ room, 0 ≤ marginOf state name .divisionLength ∧ ∀ other,
      look (leave draws state name) other =
        if other = Name.daughter name false then
          some ((model.strain (state.cell ⟨name, due.mem⟩).mark.strain).daughter
            (draws.ofDivision name) (state.cell ⟨name, due.mem⟩) name room false)
        else if other = Name.daughter name true then
          some ((model.strain (state.cell ⟨name, due.mem⟩).mark.strain).daughter
            (draws.ofDivision name) (state.cell ⟨name, due.mem⟩) name room true)
        else if other = name then none else look state other) ∨
    (marginOf state name .death < 0 ∧ marginOf state name .divisionLength < 0 ∧ ∃ sort,
      sortOf (fun sort => 0 ≤ excessOf draws state name (.inr sort)) = some sort ∧
      0 ≤ excessOf draws state name (.inr sort) ∧ ∀ other,
        look (leave draws state name) other =
          if other = name then some (struckOf draws state ⟨name, due.mem⟩ sort)
          else look state other) := by
  rcases le_or_gt 0 (marginOf state name .death) with dies | lives
  · refine .inl ⟨dies, fun other => ?_⟩
    rw [show leave draws state name = _ from leave_of_dies (i := ⟨name, due.mem⟩) draws dies]
    exact look_remove ⟨name, due.mem⟩ other
  refine .inr ?_
  rcases le_or_gt 0 (marginOf state name .divisionLength) with past | before
  · have room := room_of_margin (i := ⟨name, due.mem⟩) (kind := .divisionLength) trivial past
    refine .inl ⟨lives, room, past, fun other => ?_⟩
    refine (look_leave_of_divides (draws := draws) (i := ⟨name, due.mem⟩) lives
      (kind := .divisionLength) trivial past other).trans ?_
    have same := becoming_of_drawn drawn simple ⟨name, due.mem⟩
    have daughters (second) : (model.strain (becoming state ⟨name, due.mem⟩).mark.strain).daughter
        (draws.ofDivision name) (becoming state ⟨name, due.mem⟩) name room second =
          (model.strain (state.cell ⟨name, due.mem⟩).mark.strain).daughter
            (draws.ofDivision name) (state.cell ⟨name, due.mem⟩) name room second := by
      congr 1
      rw [same]
    rw [← daughters, ← daughters]
  · have stays (kind : model.Condition) : marginOf state name kind < 0 := by
      by_cases same : kind = .divisionLength
      · exact same ▸ before
      by_cases dies : kind = .death
      exacts [dies ▸ lives, marginOf_neg_of_drawn drawn simple name same dies]
    obtain ⟨sort, happens⟩ := due.exists_sortOf stays
    have past : 0 ≤ excessOf draws state name (.inr sort) := by
      obtain ⟨other, eq, past⟩ := exists_sortOf
        (due := fun sort => 0 ≤ excessOf draws state name (.inr sort)) (by
          obtain ⟨kind | sort, past⟩ := due
          exacts [absurd past (not_le.mpr (stays kind)), ⟨sort, past⟩])
      exact Option.some.inj (eq.symm.trans happens) ▸ past
    refine .inr ⟨lives, before, sort, happens, past, fun other => ?_⟩
    rw [show leave draws state name = _ from
      leave_of_sortOf (i := ⟨name, due.mem⟩) draws stays happens, look_chanceOf]
    have none : bornOf draws state ⟨name, due.mem⟩ sort = none := by
      have fact := (drawsLengths_facts drawn).2 (state.cell ⟨name, due.mem⟩).mark.strain
      cases sort <;> simp [bornOf, shedBy, fact.shedding]
    simp [none]

/-! ### The daughters -/

section Daughters

variable {names : Vocabulary} (strain : Strain names) (u : ℕ → unitInterval) {parent : names.Cell}
  {name : Name} {room : 2 * parent.rest.r ≤ parent.pressed.l} (second : Bool)

omit drawn simple in
/-- Each daughter gets a part, and neither gets all. -/
theorem part_mem : strain.part u second ∈ Ioo 0 1 := by
  have share : 0 < strain.share u ∧ strain.share u < 1 := by
    unfold Strain.share
    dsimp only
    split_ifs with within
    exacts [within, by norm_num]
  unfold Strain.part
  cases second
  · exact share
  · exact ⟨by simpa using share.2, by simpa using share.1⟩

omit drawn simple in
/-- **A daughter is as long under her load as her part of her parent.** -/
theorem pressed_daughter (ordered : parent.IsPressed) :
    (strain.daughter u parent name room second).pressed.l = strain.daughterLength u parent second ∧
      0 ≤ strain.daughterLength u parent second ∧
      strain.daughterLength u parent second ≤ parent.pressed.l - 2 * parent.rest.r ∧
      (2 * parent.rest.r < parent.pressed.l →
        strain.daughterLength u parent second < parent.pressed.l - 2 * parent.rest.r) := by
  have part := part_mem strain u second
  have length_nonneg : 0 ≤ strain.daughterLength u parent second :=
    mul_nonneg part.1.le (by linarith)
  have load_nonneg : 0 ≤ strain.part u second * parent.C := mul_nonneg part.1.le ordered.1
  refine ⟨?_, length_nonneg, mul_le_of_le_one_left (by linarith) part.2.le,
    fun more => mul_lt_of_lt_one_left (by linarith) part.2⟩
  change max ((strain.daughter u parent name room second).rest.l +
    -(strain.daughter u parent name room second).C) 0 = _
  rw [strain.l_daughter, strain.C_daughter, max_eq_left (add_nonneg length_nonneg load_nonneg),
    add_neg_cancel_right, max_eq_left length_nonneg]

end Daughters

/-- **The length drawn for a daughter leaves room**, and she is born shorter than it where that
length is added to her own, or where her strain allows no other. -/
theorem daughter_short (i : state.alive) {length : Distribution}
    (divides : (model.strain (state.cell i).mark.strain).divisionLength = some length)
    (u : ℕ → unitInterval)
    (room : 2 * (state.cell i).rest.r ≤ (state.cell i).pressed.l) (second : Bool) :
    let daughter := (model.strain (state.cell i).mark.strain).daughter u (state.cell i) i room
      second
    ((HasShortDaughters state ∧ (model.strain (state.cell i).mark.strain).mayBeLong = false) ∨
        (model.strain (state.cell i).mark.strain).addsLength →
      daughter.pressed.l < daughter.mark.divisionLength) ∧
      ∀ lower upper, length = ⟨.uniform lower upper, none, none⟩ →
        2 * ((model.rangeOf (state.cell i).mark.strain).greatestRadius : ℝ) ≤
          daughter.mark.divisionLength ∧
        ((model.strain (state.cell i).mark.strain).addsLength = false →
          daughter.mark.divisionLength ≤ (upper : ℝ)) := by
  intro daughter
  obtain ⟨_, inRange⟩ := simple.inRange
  obtain ⟨born, l_nonneg, l_le, l_lt⟩ := pressed_daughter
    (model.strain (state.cell i).mark.strain) u second (name := (i : Name)) (room := room)
      (inRange.orderly.pressed i)
  have thin := inRange.least_radius i
  have thick := (state.cell i).rest.r_pos.trans_le (inRange.greatest_radius i)
  have D_eq := (model.strain (state.cell i).mark.strain).divisionLength_daughter u (state.cell i)
    (i : Name) room second
  obtain ⟨lower, upper, even, less, wide, -⟩ :=
    ((drawsLengths_facts drawn).2 (state.cell i).mark.strain).divisionLength length divides
  have unit := (drawFor u second 3).2
  have wide :
      (2 : ℝ) * ((model.rangeOf (state.cell i).mark.strain).greatestRadius : ℝ) ≤ lower := by
    exact_mod_cast wide
  have less : (lower : ℝ) < upper := by exact_mod_cast less
  subst even
  unfold Strain.nextDivision at D_eq
  rw [divides] at D_eq
  change daughter.pressed.l = _ at born
  change daughter.mark.divisionLength = (if (model.strain (state.cell i).mark.strain).addsLength
    then _ else 0) + ((lower : ℝ) + (upper - lower) * drawFor u second 3) at D_eq
  set v : ℝ := (drawFor u second 3 : ℝ)
  have drawn_ge : (lower : ℝ) ≤ lower + (upper - lower) * v := by
    have := mul_nonneg (sub_nonneg.mpr less.le) unit.1
    linarith
  have drawn_le : (lower : ℝ) + (upper - lower) * v ≤ upper := by
    have := mul_le_of_le_one_right (sub_nonneg.mpr less.le) unit.2
    linarith
  rw [born, D_eq]
  split_ifs with adds
  · refine ⟨fun _ => by linarith, fun a b same => ⟨by linarith, fun not => ?_⟩⟩
    exact absurd adds (by simp [not])
  · refine ⟨fun fit => ?_, fun a b same => ⟨by linarith, fun _ => ?_⟩⟩
    · obtain ⟨short, limited⟩ := fit.resolve_right adds
      have near := short i _ divides lower upper rfl limited
      have shorter : (model.strain (state.cell i).mark.strain).daughterLength u (state.cell i)
          second < lower := by
        rcases room.eq_or_lt with least | more
        · linarith
        · linarith [l_lt more]
      linarith
    simp only [Distribution.mk.injEq, Spread.uniform.injEq, and_true] at same
    rw [← same.2]
    linarith

end Event

/-! ### Such a colony stays one -/

section Stays

variable (drawn : model.drawsLengths) (simple : IsSimple limits state)
include drawn simple

/-- **While time passes** a colony stays such a one. -/
theorem IsSimple.advance (sound : model.isSound) (covered : model.isCovered) {t : ℝ}
    (t_nonneg : 0 ≤ t) : IsSimple limits (Model.advance state t) := by
  obtain ⟨_, inRange⟩ := simple.inRange
  have marks (i : state.alive) := (advance_cell sound covered inRange t_nonneg i).2.1
  refine ⟨inRange.advance sound covered t_nonneg, simple.named, simple.apart, fun i up => ?_,
    fun i sort idle => ?_, fun i => ?_, fun i => ?_⟩
  · exact (congrArg (fun mark : Mark model.names => mark.links up) (marks i)).trans
      (simple.unlinked i up)
  · have solves := isSolution_solutionOf sound covered inRange t_nonneg
    refine ((solves.waits i sort).eq t ⟨t_nonneg, le_rfl⟩).trans ?_
    have start : ((solutionOf state t).cell 0 i).waited sort = 0 := by
      rw [solves.cell_start]
      exact simple.idle i sort idle
    have none (s) : model.hazard ((solutionOf state t).posture state.t s) i sort = 0 := by
      obtain ⟨weak, facts⟩ := drawsLengths_facts drawn
      cases sort with
      | bind => simp [hazard, binding, linkLaw, weak]
      | shed => simp [hazard, shedding, strainOf, (facts _).shedding, Strain.valueOf]
      | tumble | react | meet | unbind => exact idle.elim
    rw [start, zero_add]
    exact (intervalIntegral.integral_congr fun s _ => none s).trans
      intervalIntegral.integral_zero
  · exact (congrArg (fun mark : Mark model.names => mark.tips.upper) (marks i)).trans
      (simple.free i)
  · have same := simple.lengths i
    rw [← marks i] at same
    exact same

omit drawn in
/-- What never comes is not due. -/
theorem IsSimple.not_isIdle (wait_pos : ∀ event, 0 < (draws event).1) (i : state.alive)
    {sort : model.names.Chance} (past : 0 ≤ excessOf draws state i (.inr sort)) :
    ¬ IsIdle sort := by
  intro idle
  have wait : 0 < draws.wait i (state.cell i) sort := wait_pos _
  refine absurd (past.trans_eq (excessOf_eq i _)) (not_le.mpr ?_)
  change (state.cell i).waited sort - _ < 0
  rw [simple.idle i sort idle, zero_sub]
  exact neg_neg_of_pos wait

/-- **An event leaves such a colony** if no cell is too long. -/
theorem IsSimple.leave (wait_pos : ∀ event, 0 < (draws event).1) {name : Name}
    (due : IsDueTo draws state name) :
    IsSimple limits (Model.leave draws state name) := by
  classical
  obtain ⟨reach, inRange⟩ := simple.inRange
  have fact := (drawsLengths_facts drawn).2 (state.cell ⟨name, due.mem⟩).mark.strain
  have name_ne : name ≠ [] := by
    rcases simple.named name due.mem with ⟨n, rfl⟩ | ⟨parent, -, second, rfl⟩ <;>
      simp [Name.daughter]
  rcases look_leave_cases drawn simple due with
    ⟨-, found⟩ | ⟨-, room, past, found⟩ | ⟨-, -, sort, -, past, found⟩
  · have old (j) (alive : j ∈ (Model.leave draws state name).alive) : j ∈ state.alive := by
      have here := (look_of_mem alive).symm.trans (found j)
      split_ifs at here
      exact mem_of_look here.symm
    have cell_of (j : (Model.leave draws state name).alive) :
        ∃ i : state.alive, (Model.leave draws state name).cell j = state.cell i := by
      have here := (look_of_mem j.2).symm.trans (found j)
      split_ifs at here
      exact ⟨⟨j, old j j.2⟩, Option.some.inj (here.trans (look_of_mem (old j j.2)))⟩
    refine ⟨inRange.leave due, fun j alive => simple.named j (old j alive),
      fun i i_mem j j_mem => simple.apart i (old i i_mem) j (old j j_mem),
      fun j up => ?_, fun j other idle => ?_, fun j => ?_, fun j => ?_⟩
    all_goals obtain ⟨i, eq⟩ := cell_of j; rw [eq]
    exacts [simple.unlinked i up, simple.idle i other idle, simple.free i, simple.lengths i]
  · have cases_of (j) (alive : j ∈ (Model.leave draws state name).alive) :
        (∃ second, j = Name.daughter name second) ∨ (j ≠ name ∧ j ∈ state.alive) := by
      have here := (look_of_mem alive).symm.trans (found j)
      split_ifs at here with first second own
      exacts [.inl ⟨false, first⟩, .inl ⟨true, second⟩, .inr ⟨own, mem_of_look here.symm⟩]
    have cell_of (j : (Model.leave draws state name).alive) :
        (∃ second, (Model.leave draws state name).cell j =
          (model.strain (state.cell ⟨name, due.mem⟩).mark.strain).daughter
            (draws.ofDivision name) (state.cell ⟨name, due.mem⟩) name room second) ∨
        ∃ i : state.alive, (Model.leave draws state name).cell j = state.cell i := by
      have here := (look_of_mem j.2).symm.trans (found j)
      split_ifs at here with first second own
      · exact .inl ⟨false, Option.some.inj here⟩
      · exact .inl ⟨true, Option.some.inj here⟩
      · have old := mem_of_look here.symm
        exact .inr ⟨⟨j, old⟩, Option.some.inj (here.trans (look_of_mem old))⟩
    have divides : ∃ length, (model.strain
        (state.cell ⟨name, due.mem⟩).mark.strain).divisionLength = some length := by
      refine Option.ne_none_iff_exists'.mp fun none => ?_
      rw [marginOf_divisionLength_none ⟨name, due.mem⟩ none] at past
      linarith
    obtain ⟨length, divides⟩ := divides
    refine ⟨inRange.leave due, fun j alive => ?_, fun i i_mem j j_mem before => ?_,
      fun j up => ?_, fun j sort idle => ?_, fun j => ?_, fun j => ?_⟩
    · rcases cases_of j alive with ⟨second, eq⟩ | ⟨-, old⟩
      exacts [.inr ⟨name, name_ne, second, eq⟩, simple.named j old]
    · rcases cases_of i i_mem with ⟨second, rfl⟩ | ⟨i_ne, i_old⟩ <;>
      rcases cases_of j j_mem with ⟨second', rfl⟩ | ⟨j_ne, j_old⟩
      · exact before.eq_of_length (by simp [Name.daughter])
      · exact absurd (simple.apart name due.mem j j_old
          ((List.prefix_append _ _).trans before)).symm j_ne
      · rcases List.prefix_concat_iff.mp before with eq | short
        · exact eq
        · exact absurd (simple.apart i i_old name due.mem short) i_ne
      · exact simple.apart i i_old j j_old before
    · rcases cell_of j with ⟨second, eq⟩ | ⟨i, eq⟩ <;> rw [eq]
      · simp [Strain.daughter, simple.unlinked]
      · exact simple.unlinked i up
    · rcases cell_of j with ⟨second, eq⟩ | ⟨i, eq⟩ <;> rw [eq]
      · rfl
      · exact simple.idle i sort idle
    · rcases cell_of j with ⟨second, eq⟩ | ⟨i, eq⟩ <;> rw [eq]
      · cases second <;>
          simp [Strain.daughter, Tips.daughter, Strain.growsInChains, fact.jointStrength,
            simple.free]
      · exact simple.free i
    · rcases cell_of j with ⟨second, eq⟩ | ⟨i, eq⟩ <;> rw [eq]
      · intro length' divides' lower upper even
        obtain rfl : length' = length := Option.some.inj (divides'.symm.trans divides)
        exact (daughter_short drawn simple ⟨name, due.mem⟩ divides _ room second).2 lower
          upper even
      · exact simple.lengths i
  · have cell_of (j : (Model.leave draws state name).alive) :
        (Model.leave draws state name).cell j = struckOf draws state ⟨name, due.mem⟩ sort ∨
        ∃ i : state.alive, (Model.leave draws state name).cell j = state.cell i := by
      have here := (look_of_mem j.2).symm.trans (found j)
      split_ifs at here with own
      · exact .inl (Option.some.inj here)
      · have old := mem_of_look here.symm
        exact .inr ⟨⟨j, old⟩, Option.some.inj (here.trans (look_of_mem old))⟩
    have old (j) (alive : j ∈ (Model.leave draws state name).alive) : j ∈ state.alive := by
      have here := (look_of_mem alive).symm.trans (found j)
      split_ifs at here with own
      exacts [own ▸ due.mem, mem_of_look here.symm]
    have never := simple.not_isIdle wait_pos ⟨name, due.mem⟩ past
    have struck : (∀ up, (struckOf draws state ⟨name, due.mem⟩ sort).mark.links up = 0) ∧
        (∀ other, IsIdle other →
          (struckOf draws state ⟨name, due.mem⟩ sort).waited other = 0) ∧
        (struckOf draws state ⟨name, due.mem⟩ sort).mark.tips.upper = none ∧
        (struckOf draws state ⟨name, due.mem⟩ sort).mark.strain =
          (state.cell ⟨name, due.mem⟩).mark.strain ∧
        (struckOf draws state ⟨name, due.mem⟩ sort).mark.divisionLength =
          (state.cell ⟨name, due.mem⟩).mark.divisionLength := by
      have mark := model.mark_struck (state.cell ⟨name, due.mem⟩) sort
        (draws.ofChance name (state.cell ⟨name, due.mem⟩) sort)
      have waited := (model.isStruck_struck (state.cell ⟨name, due.mem⟩) sort
        (draws.ofChance name (state.cell ⟨name, due.mem⟩) sort)).waited_eq
      unfold struckOf
      rw [mark, waited]
      have links := simple.unlinked ⟨name, due.mem⟩
      have free := simple.free ⟨name, due.mem⟩
      have still : ∀ target, (model.strain (state.cell ⟨name, due.mem⟩).mark.strain).mayMeet
          target = false := fun target => by simp [Strain.mayMeet, fact.transitions]
      refine ⟨fun up => ?_, fun other idle => ?_, ?_, ?_, rfl⟩
      · cases sort with
        | bind up' => exact absurd trivial never
        | unbind up' =>
          by_cases same : up = up' <;>
            simp [markAfter, linksAfter, links, same]
        | _ => exact links up
      · exact (Function.update_of_ne (fun same : other = sort => never (same ▸ idle)) _ _).trans
          (simple.idle _ other idle)
      · cases sort with
        | meet target => simp [markAfter, tipsAfter, strainAfter, still, tipsIn, free]
        | _ => exact free
      · cases sort with
        | meet target => simp [markAfter, strainAfter, still]
        | _ => rfl
    obtain ⟨links, waits, free, strain, length⟩ := struck
    refine ⟨inRange.leave due, fun j alive => simple.named j (old j alive),
      fun i i_mem j j_mem => simple.apart i (old i i_mem) j (old j j_mem),
      fun j up => ?_, fun j other idle => ?_, fun j => ?_, fun j => ?_⟩
    all_goals rcases cell_of j with eq | ⟨i, eq⟩ <;> rw [eq]
    exacts [links up, simple.unlinked i up, waits other idle, simple.idle i other idle, free,
      simple.free i, by rw [strain, length]; exact simple.lengths ⟨name, due.mem⟩, simple.lengths i]

/-- **An event leaves no cell too long** if none was. -/
theorem HasShortDaughters.leave {name : Name} (due : IsDueTo draws state name)
    (short : HasShortDaughters state) :
    HasShortDaughters (Model.leave draws state name) := by
  classical
  intro j length divides lower upper even adds
  have here := look_of_mem j.2
  rcases look_leave_cases drawn simple due with
    ⟨-, found⟩ | ⟨-, room, past, found⟩ | ⟨-, -, sort, -, -, found⟩
  · rw [found] at here
    split_ifs at here
    have old := mem_of_look here
    have eq := Option.some.inj (here.symm.trans (look_of_mem old))
    rw [eq] at divides adds ⊢
    exact short ⟨j, old⟩ length divides lower upper even adds
  · have daughter (second) (eq : (Model.leave draws state name).cell j =
        (model.strain (state.cell ⟨name, due.mem⟩).mark.strain).daughter
          (draws.ofDivision name) (state.cell ⟨name, due.mem⟩) name room second) :
        ((Model.leave draws state name).cell j).pressed.l ≤
          lower + 2 * ((model.rangeOf
            ((Model.leave draws state name).cell j).mark.strain).leastRadius : ℝ) := by
      rw [eq] at divides adds ⊢
      have near := short ⟨name, due.mem⟩ length divides lower upper even adds
      obtain ⟨_, inRange⟩ := simple.inRange
      obtain ⟨born, -, l_le, -⟩ := pressed_daughter
        (model.strain (state.cell ⟨name, due.mem⟩).mark.strain) (draws.ofDivision name)
          second (name := name) (room := room) (inRange.orderly.pressed ⟨name, due.mem⟩)
      have := (state.cell ⟨name, due.mem⟩).rest.r_pos
      refine le_trans ?_ near
      rw [born]
      linarith
    rw [found] at here
    split_ifs at here with first second own
    · exact daughter false (Option.some.inj here).symm
    · exact daughter true (Option.some.inj here).symm
    · have old := mem_of_look here
      have eq := Option.some.inj (here.symm.trans (look_of_mem old))
      rw [eq] at divides adds ⊢
      exact short ⟨j, old⟩ length divides lower upper even adds
  · rw [found] at here
    split_ifs at here with own
    · have eq := (Option.some.inj here).symm
      have mark := model.mark_struck (state.cell ⟨name, due.mem⟩) sort
        (draws.ofChance name (state.cell ⟨name, due.mem⟩) sort)
      have fact := (drawsLengths_facts drawn).2 (state.cell ⟨name, due.mem⟩).mark.strain
      have strain : (struckOf draws state ⟨name, due.mem⟩ sort).mark.strain =
          (state.cell ⟨name, due.mem⟩).mark.strain := by
        refine (congrArg (·.strain) mark).trans ?_
        cases sort with
        | meet target => simp [markAfter, strainAfter, Strain.mayMeet, fact.transitions]
        | _ => rfl
      have long : (struckOf draws state ⟨name, due.mem⟩ sort).pressed.l =
          (state.cell ⟨name, due.mem⟩).pressed.l := by cases sort <;> rfl
      rw [eq, strain] at divides adds
      rw [eq, strain, long]
      exact short ⟨name, due.mem⟩ length divides lower upper even adds
    · have old := mem_of_look here
      have eq := Option.some.inj (here.symm.trans (look_of_mem old))
      rw [eq] at divides adds ⊢
      exact short ⟨j, old⟩ length divides lower upper even adds

end Stays

end MicroSimulator.Model
