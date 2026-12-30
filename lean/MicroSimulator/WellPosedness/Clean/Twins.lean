module

public import MicroSimulator.WellPosedness.Clean.Simple /- IsSimple, look_leave_cases -/

/-!
# Two colonies that differ in one number

Every event of a colony has a number that was drawn for it alone. For the division of a cell this is
the length at which she divides, and for a random event it is how long she has to wait. The cell is
on the way to the event, `Awaits`. She has come so far, which is her length or how long she has
waited, `course`, and the event comes when this reaches the number, `threshold`. The difference is
`past`, and such an event is due where it is not negative, `isDueTo_iff_past`. The one other thing
that can come to a cell is her death, on a condition that the document states.

Change that number for one event and leave all else as it is. The draws of the two colonies are then
`Twins`. All other events are as far off in one as in the other, `past_relength`. When one of those
comes, it leaves the two alike again, `leave_twins`. The length of a daughter is drawn as her parent
divides, by the numbers of the parent. So a change of it shows only once she is born, as another
length at which she will divide.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {draws draws' : Draws model.names.Chance}
  {state : model.State}

/-! ### What is drawn, and when it is reached -/

/-- **What is drawn for one event of a cell**: her division, or one of her random events by its sort
and its number. -/
abbrev Key (model : Model) := Name × Option (model.names.Chance × ℕ)

/-- **A cell is on the way to an event**: she is alive, and it is the next one of its sort. -/
def Awaits (state : model.State) : Key model → Prop
  | (name, none) => ∃ cell ∈ look state name, (model.strain cell.mark.strain).divisionLength ≠ none
  | (name, some (sort, count)) => ∃ cell ∈ look state name, cell.chances sort = count

/-- **How far she has come**: her length, or for how long she has waited. -/
noncomputable def course (state : model.State) : Key model → ℝ
  | (name, none) => (look state name).elim 0 (·.pressed.l)
  | (name, some (sort, _)) => (look state name).elim 0 (·.waited sort)

/-- **The level at which the event comes.** -/
noncomputable def threshold (draws : Draws model.names.Chance) (state : model.State) : Key model → ℝ
  | (name, none) => (look state name).elim 0 (·.mark.divisionLength)
  | (name, some event) => (draws (name, some event)).1

open Classical in
/-- **How far she is past that level**, negative where she is not on the way to it. -/
noncomputable def past (draws : Draws model.names.Chance) (state : model.State) (key : Key model) :
    ℝ :=
  if Awaits state key then course state key - threshold draws state key else -1

/-- What is past its level is awaited. -/
theorem awaits_of_past {key : Key model} (due : 0 ≤ past draws state key) : Awaits state key := by
  by_contra not
  rw [past, ite_eq_right not] at due
  linarith

section Due

variable (drawn : model.drawsLengths) (simple : IsSimple limits state)
include drawn simple

/-- The margin of the length of a cell says how far she is past it. -/
theorem past_division (name : Name) :
    past draws state (name, none) = marginOf state name .divisionLength := by
  by_cases here : name ∈ state.alive
  swap
  · simp [past, Awaits, look_of_notMem here, marginOf, here]
  cases divides : (model.strain (state.cell ⟨name, here⟩).mark.strain).divisionLength with
  | none =>
    rw [marginOf_divisionLength_none ⟨name, here⟩ divides]
    simp [past, Awaits, look_of_mem here, divides]
  | some length =>
    rw [marginOf_divisionLength drawn simple ⟨name, here⟩ divides]
    simp [past, Awaits, look_of_mem here, divides, course, threshold]

omit drawn simple in
/-- So does her wait. -/
theorem past_chance (i : state.alive) (sort : model.names.Chance) :
    past draws state (i, some (sort, (state.cell i).chances sort)) =
      excessOf draws state i (.inr sort) := by
  rw [excessOf_eq i]
  simp [past, Awaits, look_of_mem i.2, course, threshold]
  rfl

/-- **An event is due where a cell is to die or is at a level that was drawn.** -/
theorem isDueTo_iff_past {name : Name} :
    IsDueTo draws state name ↔ 0 ≤ marginOf state name .death ∨
      ∃ event, 0 ≤ past draws state (name, event) := by
  constructor
  · intro due
    have here := due.mem
    obtain ⟨kind | sort, reached⟩ := due
    · by_cases same : kind = .divisionLength
      · subst same
        exact .inr ⟨none, reached.trans_eq (past_division drawn simple name).symm⟩
      by_cases dies : kind = .death
      · exact .inl (dies ▸ reached)
      · exact absurd reached (not_le.mpr (marginOf_neg_of_drawn drawn simple name same dies))
    · exact .inr ⟨_, reached.trans_eq (past_chance ⟨name, here⟩ sort).symm⟩
  · rintro (dies | ⟨event, reached⟩)
    · exact ⟨.inl .death, dies⟩
    match event with
    | none => exact ⟨.inl .divisionLength, reached.trans_eq (past_division drawn simple name)⟩
    | some (sort, count) =>
      obtain ⟨cell, found, rfl⟩ := awaits_of_past reached
      have here := mem_of_look found
      obtain rfl : state.cell ⟨name, here⟩ = cell :=
        Option.some.inj ((look_of_mem here).symm.trans found)
      exact ⟨.inr sort, reached.trans_eq (past_chance ⟨name, here⟩ sort)⟩

end Due

/-! ### Twins -/

/-- **Draws that differ in what is drawn for one event.** That is a wait, or the length at which a
cell divides. The function `f` gives the lengths of the second in place of those of the first. -/
structure Twins (key : Key model) (f : Name → Fin model.names.strains → ℝ → ℝ)
    (draws draws' : Draws model.names.Chance) : Prop where
  /-- all other lengths are the same -/
  keeps : ∀ name s D, (name, none) ≠ key → f name s D = D
  /-- so are all other waits -/
  waits : ∀ event ≠ key, (draws' event).1 = (draws event).1
  /-- so is what a random event does -/
  chance : ∀ name event, (draws' (name, some event)).2 = (draws (name, some event)).2
  /-- so is what a division does, but for the lengths at which the daughters divide -/
  division : ∀ name n, n ≠ 7 → n ≠ 8 → (draws' (name, none)).2 n = (draws (name, none)).2 n
  /-- and those are as the function says -/
  lengths : ∀ name ≠ [], ∀ second s l,
    (model.strain s).nextDivision (drawFor (draws' (name, none)).2 second 3) l =
      f (Name.daughter name second) s
        ((model.strain s).nextDivision (drawFor (draws (name, none)).2 second 3) l)

section Cells

variable {f : Name → Fin model.names.strains → ℝ → ℝ}

/-- What is found in a state with other lengths. -/
theorem look_relength (name : Name) : look (relength f state) name =
    (look state name).map fun cell => withLength cell (newLength f name cell.mark) := by
  by_cases here : name ∈ state.alive
  · rw [look_of_mem here]
    exact look_of_mem (state := relength f state) here
  · rw [look_of_notMem here]
    exact look_of_notMem (state := relength f state) here

/-- The same is awaited there. -/
theorem awaits_relength (key : Key model) : Awaits (relength f state) key ↔ Awaits state key := by
  obtain ⟨name, _ | ⟨sort, count⟩⟩ := key <;>
    simp only [Awaits, look_relength, Option.mem_def, Option.map_eq_some_iff] <;>
    exact ⟨fun ⟨_, ⟨cell, found, eq⟩, own⟩ => ⟨cell, found, by subst eq; exact own⟩,
      fun ⟨cell, found, own⟩ => ⟨_, ⟨cell, found, rfl⟩, own⟩⟩

/-- Each cell has come as far. -/
theorem course_relength (key : Key model) : course (relength f state) key = course state key := by
  obtain ⟨name, _ | ⟨sort, count⟩⟩ := key <;> simp only [course, look_relength] <;>
    cases look state name <;> rfl

variable {key : Key model} (twins : Twins key f draws draws')
include twins

/-- **All other events are as far off.** -/
theorem past_relength {other : Key model} (different : other ≠ key) :
    past draws' (relength f state) other = past draws state other := by
  have same : threshold draws' (relength f state) other = threshold draws state other := by
    obtain ⟨name, _ | event⟩ := other
    · simp only [threshold, look_relength]
      cases look state name with
      | none => rfl
      | some cell => exact twins.keeps name _ _ different
    · exact twins.waits _ different
  unfold past
  rw [course_relength, same]
  by_cases here : Awaits state other
  · rw [ite_eq_left here, ite_eq_left ((awaits_relength other).mpr here)]
  · rw [ite_eq_right here, ite_eq_right (mt (awaits_relength other).mp here)]

/-- A daughter differs in nothing but her length. -/
theorem daughter_twins {name : Name} (name_ne : name ≠ []) {parent : model.names.Cell} (D : ℝ)
    (room : 2 * parent.rest.r ≤ parent.pressed.l) (second : Bool) :
    let strain := model.strain parent.mark.strain
    let daughter := strain.daughter (draws.ofDivision name) parent name room second
    strain.daughter (draws'.ofDivision name) (withLength parent D) name room second =
      withLength daughter (newLength f (Name.daughter name second) daughter.mark) := by
  intro strain daughter
  have zero : draws'.ofDivision name 0 = draws.ofDivision name 0 :=
    twins.division name 0 (by norm_num) (by norm_num)
  have same (side : Bool) (k : ℕ) (other : k ≠ 3) :
      drawFor (draws'.ofDivision name) side k = drawFor (draws.ofDivision name) side k := by
    refine twins.division name _ ?_ ?_ <;> cases side <;> simp only [Bool.toNat] <;> grind
  have share : strain.share (draws'.ofDivision name) = strain.share (draws.ofDivision name) := by
    simp only [Strain.share, zero]
  have division : strain.division (draws'.ofDivision name) parent.pressed room =
      strain.division (draws.ofDivision name) parent.pressed room := by
    simp only [Strain.division, zero]
  have wobble (side) : strain.wobble (draws'.ofDivision name) side =
      strain.wobble (draws.ofDivision name) side := by
    simp only [Strain.wobble, same side 0 (by norm_num), same side 1 (by norm_num),
      same side 2 (by norm_num)]
  have axis (side) : strain.drawnAxis (draws'.ofDivision name) side =
      strain.drawnAxis (draws.ofDivision name) side := by
    exact congrArg (tumbleDirection _) (funext fun k => same side (4 + k) (by omega))
  have turn (side) : strain.turn (draws'.ofDivision name) parent.rest.p side =
      strain.turn (draws.ofDivision name) parent.rest.p side := by
    unfold Strain.turn Strain.newAxis Strain.drawnAcross
    rw [wobble, axis]
  have inherits (side) : strain.inherits (draws'.ofDivision name) parent.q side =
      strain.inherits (draws.ofDivision name) parent.q side := by
    funext s
    unfold Strain.inherits
    rw [same side (6 + s) (by omega)]
  have deal (n) : dealFor (draws'.ofDivision name) model.names n =
      dealFor (draws.ofDivision name) model.names n :=
    funext fun m => same false _ (by omega)
  have deals (x held side) : strain.deals (draws'.ofDivision name) x held side =
      strain.deals (draws.ofDivision name) x held side := by
    funext p
    simp only [Strain.deals, Strain.moleculesFor, deal]
  have biomass : strain.biomassShare (draws'.ofDivision name) parent =
      strain.biomassShare (draws.ofDivision name) parent := by
    simp only [Strain.biomassShare, share]
  have held (side) : strain.keepsHeld (draws'.ofDivision name) parent side =
      strain.keepsHeld (draws.ofDivision name) parent side := by
    unfold Strain.keepsHeld Strain.pastSplit
    rw [share]
  have length := twins.lengths name name_ne second parent.mark.strain
    (strain.daughterLength (draws.ofDivision name) parent second)
  have here := strain.divisionLength_daughter (draws.ofDivision name) parent name room second
  have next : (strain.daughter (draws'.ofDivision name) parent name room second).mark.divisionLength
      = newLength f (Name.daughter name second) daughter.mark := by
    refine (strain.divisionLength_daughter _ parent name room second).trans ?_
    have part : strain.daughterLength (draws'.ofDivision name) parent second =
        strain.daughterLength (draws.ofDivision name) parent second := by
      simp only [Strain.daughterLength, Strain.part, share]
    rw [part]
    exact length.trans (congrArg (f (Name.daughter name second) parent.mark.strain) here.symm)
  rw [← next]
  change strain.daughter (draws'.ofDivision name) parent name room second = _
  simp only [daughter, Strain.daughter, withLength, division, turn, inherits, biomass, deals, held]

/-- **An event leaves the two alike**, if it is not the one for which they drew differently. -/
theorem leave_twins (drawn : model.drawsLengths) (simple : IsSimple limits state)
    (simple' : IsSimple limits (relength f state)) {name : Name}
    (due : IsDueTo draws state name) (due' : IsDueTo draws' (relength f state) name)
    (before : past draws state key < 0) (before' : past draws' (relength f state) key < 0) :
    leave draws' (relength f state) name = relength f (leave draws state name) := by
  classical
  have name_ne : name ≠ [] := by
    rcases simple.named name due.mem with ⟨n, rfl⟩ | ⟨parent, -, second, rfl⟩ <;>
      simp [Name.daughter]
  have alike (event) : 0 ≤ past draws' (relength f state) (name, event) ↔
      0 ≤ past draws state (name, event) := by
    by_cases own : (name, event) = key
    · exact iff_of_false (not_le.mpr (own ▸ before')) (not_le.mpr (own ▸ before))
    · rw [past_relength twins own]
  have division : 0 ≤ marginOf (relength f state) name .divisionLength ↔
      0 ≤ marginOf state name .divisionLength := by
    rw [← past_division drawn simple' (draws := draws'), ← past_division drawn simple
      (draws := draws)]
    exact alike none
  have dying := marginOf_death_relength drawn f state name
  refine eq_of_look ?_ ?_ fun other => ?_
  · rw [leave_t]
    exact (leave_t (state := state) (name := name) draws).symm
  · rw [leave_c]
    exact (leave_c (draws := draws) (state := state) (name := name)).symm
  rw [look_relength]
  rcases look_leave_cases drawn simple due with
    ⟨dies, found⟩ | ⟨lives, room, reached, found⟩ | ⟨lives, short, sort, one, -, found⟩
  · rcases look_leave_cases drawn simple' due' with ⟨-, found'⟩ | ⟨lives', -⟩ | ⟨lives', -⟩
    · rw [found, found', look_relength]
      split_ifs <;> rfl
    all_goals exact absurd (dies.trans_eq dying.symm) (not_le.mpr lives')
  · rcases look_leave_cases drawn simple' due' with
      ⟨dies', -⟩ | ⟨-, room', -, found'⟩ | ⟨-, short', -⟩
    · exact absurd (dies'.trans_eq dying) (not_le.mpr lives)
    swap
    · exact absurd (division.mpr reached) (not_le.mpr short')
    rw [found, found', look_relength]
    have daughter := daughter_twins twins name_ne
      (newLength f name (state.cell ⟨name, due.mem⟩).mark) room
    split_ifs with first second own
    · exact congrArg some (first ▸ daughter false)
    · exact congrArg some (second ▸ daughter true)
    · rfl
    · rfl
  · rcases look_leave_cases drawn simple' due' with
      ⟨dies', -⟩ | ⟨-, -, reached', -⟩ | ⟨-, -, sort', one', -, found'⟩
    · exact absurd (dies'.trans_eq dying) (not_le.mpr lives)
    · exact absurd (division.mp reached') (not_le.mpr short)
    have same : sort' = sort := by
      refine Option.some.inj (one'.symm.trans (Eq.trans (congrArg sortOf ?_) one))
      funext sort
      exact propext ((iff_of_eq (congrArg (0 ≤ ·)
        (past_chance (state := relength f state) ⟨name, due.mem⟩ sort).symm)).trans
          ((alike _).trans (iff_of_eq (congrArg (0 ≤ ·) (past_chance ⟨name, due.mem⟩ sort)))))
    subst same
    rw [found, found', look_relength]
    split_ifs with own
    · subst own
      refine congrArg some ?_
      have numbers : draws'.ofChance other (state.cell ⟨other, due.mem⟩) sort' =
          draws.ofChance other (state.cell ⟨other, due.mem⟩) sort' := twins.chance other _
      have fact := (drawsLengths_facts drawn).2 (state.cell ⟨other, due.mem⟩).mark.strain
      have strain : (struckOf draws state ⟨other, due.mem⟩ sort').mark.strain =
          (state.cell ⟨other, due.mem⟩).mark.strain := by
        refine (congrArg (·.strain) (model.mark_struck _ sort' _)).trans ?_
        cases sort' with
        | meet target => simp [markAfter, strainAfter, Strain.mayMeet, fact.transitions]
        | _ => rfl
      have length : newLength f other (struckOf draws state ⟨other, due.mem⟩ sort').mark =
          newLength f other (state.cell ⟨other, due.mem⟩).mark := by
        unfold newLength
        rw [strain]
        exact congrArg (f other _) (congrArg (·.divisionLength) (model.mark_struck _ sort' _))
      change _ = withLength _ (newLength f other _)
      rw [length]
      refine (congrArg (model.struck _ sort') numbers).trans ?_
      cases sort' <;> rfl
    · rfl

end Cells

end MicroSimulator.Model
