module

public import MicroSimulator.Coupling.History /- IsJoined, Stretch -/
public import MicroSimulator.Coupling.Waits /- IsEndless, most -/
public import MicroSimulator.Document.Meaning /- Model.coupled, jump -/
public import MicroSimulator.Document.Start /- IsStart -/

/-!
# Events do not pile up

A history could fail to reach a time because infinitely many events fall before it. In a colony of
a document they do not.

## Divisions and deaths

Division conserves the biomass of a colony, and a cell of radius `r` has a
biomass of at least `2πr³`, so a colony of biomass `B` has at most `B / 2πr³` cells. Follow the
number

  `2 B - m n`,  with `m = 2πr₀³` for the least radius `r₀`,

for a colony of `n` cells. It is at least `m n`. A division takes `m` from it, since it adds a cell
and no biomass. A cell that leaves takes twice its own biomass from `2 B` and gives `m` back, which
takes at least `m` as well. Only growth adds to it. So a colony that starts with the biomass `B₀`
and gains `G` has at most `2 (B₀ + G) / m` such events. A random event changes
neither `B` nor `n`.

## Changes of strain

A change of strain changes neither `B` nor `n`. But the changes of a sound document have no loop, so
a cell has only so many left, `Model.changesLeft`, and a daughter no more than `Model.mostLeft`.

## Random events

A cell whose random events of one sort have a rate of at most `Λ` has been through waits of at most
`Λ T` in the time `T`, and for almost all draws only so many waits are so short, `Draws.most`. A
cell therefore has only so many random events left, `Draws.remaining`. When it divides, its
daughters begin anew, but only so many divisions are left. `State.potential` adds up the most events
that can still come: for each cell the random events and the changes that it has left, and, for as
many divisions as are left, one for its end and all that its daughters may have. Every event lowers
it, so there are no more events than it says at the start, which is `Model.card_events_le`.

## Names

This needs the names of daughters to be new, and `Model.IsOrderly` is what a history keeps to make
them so.
-/

@[expose] public section

open Set

namespace MicroSimulator

namespace State

variable {σ : Type*} {device : Device σ} {κ ξ η M : Type*} (state : State device κ ξ η M)

/-- **Orderly states.** No cell is thinner than `r₀`, the compression of each is in order, no wait
is negative, and a cell that descends from another comes from an event that has happened. -/
structure IsOrderly (r₀ : ℝ) : Prop where
  /-- no cell is thinner -/
  thick : ∀ i, r₀ ≤ (state.cell i).rest.r
  /-- the compression of a cell is in order -/
  pressed : ∀ i, (state.cell i).IsPressed
  /-- no wait is negative -/
  waited_nonneg : ∀ i sort, 0 ≤ (state.cell i).waited sort
  /-- a cell that descends from another comes from an event that has happened -/
  descends : ∀ i j : state.alive, ∀ k rest, (j : Name) = (i : Name) ++ k :: rest →
    k < 2 * (state.cell i).events

variable {state} {r₀ : ℝ}

/-- The daughters of a cell of an orderly state have new names. -/
theorem IsOrderly.isFresh (orderly : state.IsOrderly r₀) (i : state.alive) : state.IsFresh i := by
  intro second mem
  have := orderly.descends i ⟨_, mem⟩ (2 * (state.cell i).events + second.toNat) [] rfl
  omega

/-- The biomass of a cell of an orderly state is at least `2πr₀³`. -/
theorem IsOrderly.le_B (orderly : state.IsOrderly r₀) (r₀_pos : 0 < r₀) (i : state.alive) :
    2 * Real.pi * r₀ ^ 3 ≤ (state.cell i).rest.B := by
  have thick := orderly.thick i
  have l_nonneg := (state.cell i).rest.l_nonneg
  have r_pos := (state.cell i).rest.r_pos
  have cube := pow_le_pow_left₀ r₀_pos.le thick 3
  have more : 0 ≤ Real.pi * (state.cell i).rest.r ^ 2 * (state.cell i).rest.l := by positivity
  unfold Rod.B
  nlinarith [Real.pi_pos]

/-- An orderly state has biomass for all its cells. -/
theorem IsOrderly.card_le (orderly : state.IsOrderly r₀) (r₀_pos : 0 < r₀) :
    2 * Real.pi * r₀ ^ 3 * state.alive.card ≤ state.biomass := by
  have := Finset.card_nsmul_le_sum Finset.univ (fun i => (state.cell i).rest.B) _
    fun i _ => orderly.le_B r₀_pos i
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm] at this
  exact this

/-! ### A cell leaves -/

/-- A cell that leaves takes its biomass with it. -/
theorem biomass_remove (i : state.alive) :
    (state.remove i).biomass = state.biomass - (state.cell i).rest.B := by
  have := state.sum_remove i fun _ cell => cell.rest.B
  exact eq_sub_of_add_eq' this

/-- A state stays orderly when a cell leaves. -/
theorem IsOrderly.remove (orderly : state.IsOrderly r₀) (i : state.alive) :
    (state.remove i).IsOrderly r₀ where
  thick _ := orderly.thick _
  pressed _ := orderly.pressed _
  waited_nonneg _ := orderly.waited_nonneg _
  descends j k := orderly.descends ⟨j, Finset.mem_of_mem_erase j.2⟩
    ⟨k, Finset.mem_of_mem_erase k.2⟩

/-! ### A random event strikes a cell -/

/-- What each cell is after a random event of some cell: as it was, or what the event makes of
it. -/
theorem cell_strike (i : state.alive) (cell : Cell ξ η M) (j : state.alive) :
    ((state.strike i cell).cell j = cell ∧ j = i) ∨
      (state.strike i cell).cell j = state.cell j := by
  by_cases same : j = i
  · subst same
    exact .inl ⟨state.cell_strike_self _ _, rfl⟩
  · exact .inr (state.cell_strike_of_ne i cell same)

section Strike

variable [DecidableEq η] {i : state.alive} {cell : Cell ξ η M} {sort : η}
  (struck : cell.IsStruck (state.cell i) sort)
include struck

/-- A state stays orderly when a random event strikes a cell. -/
theorem IsOrderly.strike (orderly : state.IsOrderly r₀) :
    (state.strike i cell).IsOrderly r₀ := by
  refine ⟨fun (j : state.alive) => ?_, fun (j : state.alive) => ?_,
    fun (j : state.alive) sort' => ?_, fun (j : state.alive) (k : state.alive) => ?_⟩
  · rcases cell_strike i cell j with ⟨eq, _⟩ | eq <;> rw [eq]
    exacts [(orderly.thick i).trans_eq struck.r_eq.symm, orderly.thick j]
  · rcases cell_strike i cell j with ⟨eq, _⟩ | eq <;> rw [eq]
    · unfold Cell.IsPressed
      rw [struck.C_eq, struck.l_eq]
      exact orderly.pressed i
    · exact orderly.pressed j
  · rcases cell_strike i cell j with ⟨eq, _⟩ | eq <;> rw [eq]
    · rw [struck.waited_eq]
      simp only [Cell.struck]
      by_cases same : sort' = sort
      · rw [same, Function.update_self]
      · rw [Function.update_of_ne same]
        exact orderly.waited_nonneg i sort'
    · exact orderly.waited_nonneg j sort'
  · rcases cell_strike i cell j with ⟨eq, same⟩ | eq <;> rw [eq]
    · rw [struck.events_eq, same]
      exact orderly.descends i k
    · exact orderly.descends j k

/-- A random event leaves the biomass of the colony as it is. -/
theorem biomass_strike : (state.strike i cell).biomass = state.biomass := by
  refine Finset.sum_congr rfl fun (j : state.alive) _ => ?_
  rcases cell_strike i cell j with ⟨eq, same⟩ | eq <;> rw [eq]
  unfold Rod.B
  rw [struck.l_eq, struck.r_eq, same]

end Strike

/-! ### A cell divides -/

/-- A rod that is made longer by a compression leaves room for it. -/
theorem _root_.MicroSimulator.Cell.isPressed_lengthened (rod : Rod) {C : ℝ} (C_nonneg : 0 ≤ C)
    {q : ξ → ℝ} {mark : M} {events : ℕ} {chances : η → ℕ} {waited : η → ℝ} :
    (⟨rod.lengthened C, C, q, mark, events, chances, waited⟩ : Cell ξ η M).IsPressed :=
  ⟨C_nonneg, (le_add_of_nonneg_left rod.l_nonneg).trans (le_max_left _ _)⟩

/-- What a cell is after a division: a daughter, or a cell that was there. -/
private theorem divide_cases {i : state.alive} (division : Division (state.cell i).pressed)
    (turn : Bool → ℝ³) (q : Bool → ξ → ℝ) (mark : Bool → M)
    (j : (state.divide i division turn q mark).alive) :
    (∃ second, (j : Name) = Name.daughter i (state.cell i).events second ∧
      ((state.divide i division turn q mark).cell j).rest.r = (state.cell i).rest.r ∧
      ((state.cell i).IsPressed → ((state.divide i division turn q mark).cell j).IsPressed) ∧
      ((state.divide i division turn q mark).cell j).waited = 0) ∨
    ∃ alive : ↑j ∈ state.alive, (j : Name) ≠ i ∧
      (state.divide i division turn q mark).cell j = state.cell ⟨j, alive⟩ := by
  have j_mem := j.2
  simp only [divide, Finset.mem_insert, Finset.mem_erase] at j_mem
  by_cases first : (j : Name) = Name.daughter i (state.cell i).events false
  · refine .inl ⟨false, first, ?_⟩
    simp only [divide, ite_eq_left first]
    exact ⟨rfl, fun pressed => Cell.isPressed_lengthened _
      (mul_nonneg division.α_pos.le pressed.1), trivial⟩
  by_cases second : (j : Name) = Name.daughter i (state.cell i).events true
  · refine .inl ⟨true, second, ?_⟩
    simp only [divide, ite_eq_right first, ite_eq_left second]
    exact ⟨rfl, fun pressed => Cell.isPressed_lengthened _
      (mul_nonneg (sub_nonneg.mpr division.α_lt_one.le) pressed.1), trivial⟩
  have old := (j_mem.resolve_left first).resolve_left second
  refine .inr ⟨old.2, old.1, ?_⟩
  simp only [divide, ite_eq_right first, ite_eq_right second, dite_eq_left old.2]

/-- A state stays orderly when a cell divides. -/
theorem IsOrderly.divide (orderly : state.IsOrderly r₀) (i : state.alive)
    (division : Division (state.cell i).pressed) (turn : Bool → ℝ³) (q : Bool → ξ → ℝ)
    (mark : Bool → M) : (state.divide i division turn q mark).IsOrderly r₀ := by
  have cases := divide_cases division turn q mark
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun a b k rest descends => ?_⟩
  · rcases cases j with ⟨_, _, r_eq, _⟩ | ⟨_, _, same⟩
    · exact r_eq ▸ orderly.thick i
    · exact same ▸ orderly.thick _
  · rcases cases j with ⟨_, _, _, pressed, _⟩ | ⟨_, _, same⟩
    · exact pressed (orderly.pressed i)
    · exact same ▸ orderly.pressed _
  · rcases cases j with ⟨_, _, _, _, waited⟩ | ⟨_, _, same⟩
    · exact waited.ge
    · exact same ▸ orderly.waited_nonneg _
  rcases cases a with ⟨second, a_eq, _⟩ | ⟨a_alive, a_ne, a_same⟩ <;>
    rcases cases b with ⟨second', b_eq, _⟩ | ⟨b_alive, _, _⟩
  · -- both are daughters, whose names are as long
    have := congrArg List.length descends
    simp [a_eq, b_eq, Name.daughter] at this
  · -- a cell that was there does not descend from a new name
    have := orderly.descends i ⟨b, b_alive⟩ (2 * (state.cell i).events + second.toNat) (k :: rest)
      (by simp [descends, a_eq, Name.daughter])
    omega
  · -- a daughter descends from what its parent descends from
    rw [a_same]
    rcases rest.eq_nil_or_concat with rfl | ⟨rest, last, rfl⟩
    · have : (i : Name) ++ [2 * (state.cell i).events + second'.toNat] = ↑a ++ [k] :=
        b_eq.symm.trans descends
      exact absurd (List.append_inj' this rfl).1.symm a_ne
    · have : (i : Name) ++ [2 * (state.cell i).events + second'.toNat] =
          (↑a ++ k :: rest) ++ [last] := by
        refine b_eq.symm.trans (descends.trans ?_)
        simp
      exact orderly.descends ⟨a, a_alive⟩ i k rest (List.append_inj' this rfl).1
  · rw [a_same]
    exact orderly.descends ⟨a, a_alive⟩ ⟨b, b_alive⟩ k rest descends

/-- A division makes one cell more, where the names of the daughters are new. -/
theorem card_divide {i : state.alive} (division : Division (state.cell i).pressed)
    (turn : Bool → ℝ³) (q : Bool → ξ → ℝ) (mark : Bool → M) (fresh : state.IsFresh i) :
    (state.divide i division turn q mark).alive.card = state.alive.card + 1 := by
  have second_new : Name.daughter i (state.cell i).events true ∉ state.alive.erase i :=
    fun mem => fresh true (Finset.mem_of_mem_erase mem)
  have first_new : Name.daughter i (state.cell i).events false ∉
      insert (Name.daughter i (state.cell i).events true) (state.alive.erase i) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨(Name.daughter_ne _ _).symm, fun mem => fresh false (Finset.mem_of_mem_erase mem)⟩
  change (insert _ (insert _ (state.alive.erase i))).card = _
  rw [Finset.card_insert_of_notMem first_new, Finset.card_insert_of_notMem second_new,
    Finset.card_erase_of_mem i.2]
  have := Finset.card_pos.mpr ⟨_, i.2⟩
  omega

/-! ### A cell changes its mark -/

/-- What a cell is after a change of some cell: as it was, or that cell with its new mark and one
event more. -/
theorem cell_change (i : state.alive) (mark : M) (j : state.alive) :
    ((state.change i mark).cell j =
        { state.cell i with mark := mark, events := (state.cell i).events + 1 } ∧ j = i) ∨
      (state.change i mark).cell j = state.cell j := by
  by_cases same : j = i
  · subst same
    exact .inl ⟨cell_change_self _ _ _, rfl⟩
  · exact .inr (cell_change_of_ne _ _ _ same)

/-- A state stays orderly when a cell changes its mark. -/
theorem IsOrderly.change (orderly : state.IsOrderly r₀) (i : state.alive) (mark : M) :
    (state.change i mark).IsOrderly r₀ := by
  have cases := state.cell_change i mark
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j k n rest descends => ?_⟩
  · rcases cases j with ⟨eq, _⟩ | eq <;> rw [eq]
    exacts [orderly.thick i, orderly.thick j]
  · rcases cases j with ⟨eq, _⟩ | eq <;> rw [eq]
    exacts [orderly.pressed i, orderly.pressed j]
  · rcases cases j with ⟨eq, _⟩ | eq <;> rw [eq]
    exacts [orderly.waited_nonneg i, orderly.waited_nonneg j]
  · have less := orderly.descends j k n rest descends
    rcases cases j with ⟨eq, same⟩ | eq <;> rw [eq]
    · rw [same] at less
      change n < 2 * ((state.cell i).events + 1)
      omega
    · exact less

/-- A change of a mark takes no biomass and brings none. -/
theorem biomass_change (i : state.alive) (mark : M) :
    (state.change i mark).biomass = state.biomass :=
  Finset.sum_congr (s₁ := (Finset.univ : Finset state.alive)) rfl fun j _ => by
    rcases state.cell_change i mark j with ⟨eq, rfl⟩ | eq <;> rw [eq]

/-! ### How many events are left -/

section Potential

variable [Fintype η]

/-- **The most events that can come of the end of a cell**, if `D` divisions and deaths are left and
no cell changes its strain more than `R` times: its end, and all events of its daughters. -/
noncomputable def _root_.MicroSimulator.Draws.afterEnd (draws : Draws η) (R : ℕ) (W : ℝ) :
    ℕ → Name → ℕ → ℕ
  | 0, _, _ => 0
  | D + 1, name, events => 1 + ∑ second : Bool, (draws.remaining (name.daughter events second) W 0 +
      (R + ∑ k ∈ Finset.range (R + 1), draws.afterEnd R W D (name.daughter events second) k))

/-- With more divisions left more events can come. -/
theorem _root_.MicroSimulator.Draws.afterEnd_le_succ (draws : Draws η) (R : ℕ) (W : ℝ) (D : ℕ)
    (name : Name) (events : ℕ) :
    draws.afterEnd R W D name events ≤ draws.afterEnd R W (D + 1) name events := by
  induction D generalizing name events with
  | zero => exact Nat.zero_le _
  | succ D step =>
    exact Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Nat.add_le_add_left
      (Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => step _ _) _) _) _

/-- **The most events that can come of a cell besides its random events**, if it can change its
strain `r` times more: these changes, and its end after any number of them. -/
noncomputable def _root_.MicroSimulator.Draws.afterChances (draws : Draws η) (R : ℕ) (W : ℝ)
    (D r : ℕ) (name : Name) (events : ℕ) : ℕ :=
  r + ∑ k ∈ Finset.range (r + 1), draws.afterEnd R W D name (events + k)

/-- With more divisions left more events can come. -/
theorem _root_.MicroSimulator.Draws.afterChances_le_succ (draws : Draws η) (R : ℕ) (W : ℝ)
    (D r : ℕ) (name : Name) (events : ℕ) :
    draws.afterChances R W D r name events ≤ draws.afterChances R W (D + 1) r name events :=
  Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => draws.afterEnd_le_succ R W D _ _) _

/-- With more changes left more events can come. -/
theorem _root_.MicroSimulator.Draws.afterChances_mono (draws : Draws η) (R : ℕ) (W : ℝ) (D : ℕ)
    {r r' : ℕ} (le : r ≤ r') (name : Name) (events : ℕ) :
    draws.afterChances R W D r name events ≤ draws.afterChances R W D r' name events :=
  Nat.add_le_add le (Finset.sum_le_sum_of_subset
    (Finset.range_subset_range.mpr (Nat.succ_le_succ le)))

/-- **A change leaves fewer events.** -/
theorem _root_.MicroSimulator.Draws.afterChances_change (draws : Draws η) (R : ℕ) (W : ℝ) (D : ℕ)
    {r r' : ℕ} (less : r' < r) (name : Name) (events : ℕ) :
    draws.afterChances R W D r' name (events + 1) + 1 ≤
      draws.afterChances R W D r name events := by
  refine le_trans ?_ (draws.afterChances_mono R W D (Nat.succ_le_of_lt less) name events)
  unfold Draws.afterChances
  rw [Finset.sum_range_succ' _ (r' + 1)]
  simp only [Nat.add_assoc, Nat.add_comm 1]
  omega

/-- The end of a cell is among what can come of it. -/
theorem _root_.MicroSimulator.Draws.afterEnd_le (draws : Draws η) (R : ℕ) (W : ℝ) (D r : ℕ)
    (name : Name) (events : ℕ) :
    draws.afterEnd R W D name events ≤ draws.afterChances R W D r name events :=
  (Finset.single_le_sum (f := fun k => draws.afterEnd R W D name (events + k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos r))).trans
      (Nat.le_add_left _ _)

/-- **The most events that can still come** in a colony whose cells each go through waits of at most
`W` in all, if `D` divisions and deaths are left, and a cell with the mark `mark` can change it
`left mark` times, which is at most `R`. -/
noncomputable def potential (draws : Draws η) (left : M → ℕ) (R : ℕ) (W : ℝ) (D : ℕ)
    (state : State device κ ξ η M) : ℕ :=
  ∑ i : state.alive, (draws.remaining i W (state.cell i).chances +
    draws.afterChances R W D (left (state.cell i).mark) i (state.cell i).events)

variable {draws : Draws η} {left : M → ℕ} {R : ℕ} {W : ℝ} {D : ℕ}

/-- **A random event lowers the potential**, if it leaves as many changes of the mark. -/
theorem potential_strike [DecidableEq η] {i : state.alive} {cell : Cell ξ η M} {sort : η}
    (struck : cell.IsStruck (state.cell i) sort) (same : left cell.mark = left (state.cell i).mark)
    (fewer : (state.cell i).chances sort < draws.most i sort W) :
    potential draws left R W D (state.strike i cell) + 1 ≤ potential draws left R W D state := by
  have less : draws.remaining i W cell.chances + 1 ≤ draws.remaining i W (state.cell i).chances :=
    struck.chances_eq ▸ Draws.remaining_update fewer
  refine Nat.succ_le_of_lt (Finset.sum_lt_sum (s := (Finset.univ : Finset state.alive))
    (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩)
  · rcases cell_strike i cell j with ⟨eq, own⟩ | eq <;> rw [eq]
    rw [same, struck.events_eq, own]
    omega
  · rw [state.cell_strike_self i cell, same, struck.events_eq]
    omega

/-- **A change that leaves fewer lowers the potential.** -/
theorem potential_change {i : state.alive} {mark : M}
    (fewer : left mark < left (state.cell i).mark) :
    potential draws left R W D (state.change i mark) + 1 ≤ potential draws left R W D state := by
  have less := draws.afterChances_change R W D fewer i (state.cell i).events
  refine Nat.succ_le_of_lt (Finset.sum_lt_sum (s := (Finset.univ : Finset state.alive))
    (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩)
  · rcases state.cell_change i mark j with ⟨eq, rfl⟩ | eq <;> rw [eq]
    dsimp only
    omega
  · rw [state.cell_change_self i mark]
    dsimp only
    omega

/-- With more divisions left the potential is no less. -/
private theorem potential_le_succ :
    potential draws left R W D state ≤ potential draws left R W (D + 1) state :=
  Finset.sum_le_sum fun _ _ => Nat.add_le_add_left (draws.afterChances_le_succ R W D _ _ _) _

/-- **A cell that leaves lowers the potential.** -/
theorem potential_remove (i : state.alive) :
    potential draws left R W D (state.remove i) + 1 ≤ potential draws left R W (D + 1) state := by
  have sum := state.sum_remove i fun name cell => draws.remaining name W cell.chances +
    draws.afterChances R W (D + 1) (left cell.mark) name cell.events
  have less : potential draws left R W D (state.remove i) ≤ _ := potential_le_succ
  have one : 1 ≤ draws.afterChances R W (D + 1) (left (state.cell i).mark) i
      (state.cell i).events :=
    (Nat.le_add_right 1 _).trans (draws.afterEnd_le R W (D + 1) _ _ _)
  unfold potential at less ⊢
  omega

/-- **A division lowers the potential.** -/
theorem potential_divide (left_le : ∀ mark, left mark ≤ R) {i : state.alive}
    (division : Division (state.cell i).pressed)
    (turn : Bool → ℝ³) (q : Bool → ξ → ℝ) (mark : Bool → M) (fresh : state.IsFresh i) :
    potential draws left R W D (state.divide i division turn q mark) + 1 ≤
      potential draws left R W (D + 1) state := by
  obtain ⟨daughter, born, sum⟩ := exists_sum_divide (fun name cell =>
    draws.remaining name W cell.chances +
      draws.afterChances R W D (left cell.mark) name cell.events)
      division turn q mark fresh
  simp only [(born _).1, (born _).2] at sum
  have others := Finset.add_sum_erase (Finset.univ : Finset state.alive)
    (fun j => draws.remaining j W (state.cell j).chances +
      draws.afterChances R W D (left (state.cell j).mark) j (state.cell j).events)
        (Finset.mem_univ i)
  have others' := Finset.add_sum_erase (Finset.univ : Finset state.alive)
    (fun j => draws.remaining j W (state.cell j).chances +
      draws.afterChances R W (D + 1) (left (state.cell j).mark) j (state.cell j).events)
        (Finset.mem_univ i)
  have less : ∑ j ∈ (Finset.univ : Finset state.alive).erase i,
      (draws.remaining j W (state.cell j).chances +
        draws.afterChances R W D (left (state.cell j).mark) j (state.cell j).events) ≤
      ∑ j ∈ (Finset.univ : Finset state.alive).erase i,
        (draws.remaining j W (state.cell j).chances +
          draws.afterChances R W (D + 1) (left (state.cell j).mark) j (state.cell j).events) :=
    Finset.sum_le_sum fun _ _ => Nat.add_le_add_left (draws.afterChances_le_succ R W D _ _ _) _
  have parent : draws.afterEnd R W (D + 1) i (state.cell i).events =
      1 + ∑ second : Bool, (draws.remaining (Name.daughter i (state.cell i).events second) W 0 +
        (R + ∑ k ∈ Finset.range (R + 1),
          draws.afterEnd R W D (Name.daughter i (state.cell i).events second) k)) := rfl
  have parent_le := draws.afterEnd_le R W (D + 1) (left (state.cell i).mark) i
    (state.cell i).events
  have born_le (second : Bool) : draws.afterChances R W D (left (daughter second).mark)
      (Name.daughter i (state.cell i).events second) 0 ≤ R + ∑ k ∈ Finset.range (R + 1),
        draws.afterEnd R W D (Name.daughter i (state.cell i).events second) k := by
    refine (draws.afterChances_mono R W D (left_le _) _ _).trans (le_of_eq ?_)
    simp only [Draws.afterChances, Nat.zero_add]
  have first := born_le false
  have second := born_le true
  rw [Fintype.sum_bool] at parent
  unfold potential
  beta_reduce at others others'
  omega

end Potential

end State

namespace Model

variable {model : Model} {r₀ : ℝ}

/-- **A cell that is due dies, divides, or changes its strain.** -/
theorem change_of_due {now : model.Posture} {i : now.alive}
    (lives : ¬ 0 ≤ model.margin now i .death)
    (whole : ¬ (2 * (now.cell i).rest.r ≤ (now.cell i).pressed.l ∧
      (0 ≤ model.margin now i .divisionLength ∨ 0 ≤ model.margin now i .divisionCondition)))
    (due : ∃ kind, 0 ≤ model.margin now i kind) :
    ∃ k, 0 ≤ model.margin now i (.change k) := by
  obtain ⟨kind, past⟩ := due
  cases kind with
  | divisionLength =>
    unfold margin at past
    cases states : (model.strainOf now i).divisionLength with
    | none =>
      rw [states] at past
      norm_num at past
    | some length =>
      have room : 2 * (now.cell i).rest.r ≤ (now.cell i).pressed.l := by
        rw [states] at past
        linarith [(le_min_iff.mp past).2]
      exact absurd ⟨room, .inl past⟩ whole
  | divisionCondition =>
    have room : 2 * (now.cell i).rest.r ≤ (now.cell i).pressed.l := by
      linarith [(le_min_iff.mp past).2]
    exact absurd ⟨room, .inr past⟩ whole
  | death => exact absurd past lives
  | change k => exact ⟨k, past⟩

/-- **An event that is due and keeps its cell** is a change of strain. -/
theorem change_of_kept {now : model.Posture} {i : now.alive}
    (due : ∃ kind, 0 ≤ model.margin now i kind) {u : ℕ → unitInterval}
    {j : (model.jump now i u).alive} (own : (i : Name) = j) :
    ∃ k, 0 ≤ model.margin now i (.change k) := by
  have mem : (i : Name) ∈ (model.jump now i u).alive := own ▸ j.2
  unfold jump at mem
  dsimp only at mem
  split_ifs at mem with leaves divides
  · exact absurd rfl (Finset.ne_of_mem_erase mem)
  · simp only [State.divide, Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false,
      false_and, or_false] at mem
    rcases mem with same | same <;>
      exact absurd (congrArg List.length same) (by simp [Name.daughter])
  · exact change_of_due leaves divides due

/-- **The most events that can still come** in a colony of a document. -/
noncomputable abbrev potential (draws : Draws model.names.Chance) (W : ℝ) (D : ℕ)
    (state : model.State) : ℕ :=
  State.potential draws (fun mark => model.changesLeft mark.strain) model.mostLeft W D state

/-- **What an event on a condition leaves**: an orderly state with a lower potential. A division or
a death leaves less of `2 B - m n`, by at least `m`, and one division or death less to come. A
change of strain leaves both as they are. -/
theorem jump_le (lineal : model.isLineal) (r₀_pos : 0 < r₀) {now : model.Posture}
    (orderly : now.IsOrderly r₀) {i : now.alive} (due : ∃ kind, 0 ≤ model.margin now i kind)
    (u : ℕ → unitInterval) :
    (model.jump now i u).IsOrderly r₀ ∧
      ((2 * (model.jump now i u).biomass -
            2 * Real.pi * r₀ ^ 3 * (model.jump now i u).alive.card + 2 * Real.pi * r₀ ^ 3 ≤
            2 * now.biomass - 2 * Real.pi * r₀ ^ 3 * now.alive.card ∧
          ∀ (draws : Draws model.names.Chance) W D, potential draws W D (model.jump now i u) + 1 ≤
            potential draws W (D + 1) now.toState) ∨
        (2 * (model.jump now i u).biomass -
            2 * Real.pi * r₀ ^ 3 * (model.jump now i u).alive.card =
            2 * now.biomass - 2 * Real.pi * r₀ ^ 3 * now.alive.card ∧
          ∀ (draws : Draws model.names.Chance) W D, potential draws W D (model.jump now i u) + 1 ≤
            potential draws W D now.toState)) := by
  unfold jump
  dsimp only
  split_ifs with leaves divides
  · refine ⟨orderly.remove i, .inl ⟨?_, fun _ _ _ => State.potential_remove i⟩⟩
    have mass := orderly.le_B r₀_pos i
    have card : ((now.toState.remove i).alive.card : ℝ) = now.alive.card - 1 := by
      change ((now.alive.erase i).card : ℝ) = _
      rw [Finset.card_erase_of_mem i.2, Nat.cast_sub (Finset.card_pos.mpr ⟨_, i.2⟩), Nat.cast_one]
    rw [State.biomass_remove, card]
    linarith
  · refine ⟨orderly.divide _ _ _ _ _, .inl ⟨?_, fun _ _ _ =>
      State.potential_divide (fun mark => changesLeft_le mark.strain) _ _ _ _
        (orderly.isFresh i)⟩⟩
    rw [State.biomass_divide _ _ _ _ (orderly.pressed i) (orderly.isFresh i),
      State.card_divide _ _ _ _ (orderly.isFresh i)]
    push_cast
    linarith
  · refine ⟨orderly.change i _, .inr ⟨?_, fun _ _ _ => State.potential_change
      (changesLeft_nextOf_lt lineal (change_of_due leaves divides due))⟩⟩
    rw [State.biomass_change]
    rfl

/-- **What an event that is due leaves**: what its condition does, or, where no condition is met,
what a random event of some sort does, once the cell has waited for one as long as was drawn. -/
theorem after_cases {draws : Draws model.names.Chance} {now : model.Posture} {i : now.alive}
    (due : model.events.IsDue draws now i) :
    ((∃ kind, 0 ≤ model.margin now i kind) ∧
        model.events.after draws now i = model.jump now i (draws.ofCondition i (now.cell i))) ∨
      ((¬ ∃ kind, 0 ≤ model.margin now i kind) ∧ ∃ sort,
        draws.wait i (now.cell i) sort ≤ (now.cell i).waited sort ∧
          model.events.after draws now i =
            model.chance now i sort (draws.ofChance i (now.cell i) sort)) := by
  by_cases some : ∃ kind, 0 ≤ model.margin now i kind
  · exact .inl ⟨some, ite_eq_left some⟩
  · obtain ⟨cause, past⟩ := due
    cases cause with
    | inl kind => exact absurd ⟨kind, past⟩ some
    | inr sort =>
      have waits : ∃ sort, 0 ≤ model.events.excess draws now i (.inr sort) := ⟨sort, past⟩
      exact .inr ⟨some, waits.choose, sub_nonneg.mp waits.choose_spec,
        (ite_eq_right some).trans (dite_eq_left waits)⟩

section Runs

variable {draws : Draws model.names.Chance} {start : model.State} {N : ℕ}
  {stretch : ℕ → Stretch model.device (Fin model.names.signals) (Fin model.names.species)
    model.names.Chance (Mark model.names)}

/-- **What a cell has been through of its waits** for the random events of a sort: those of the
events it has had, and the part of the next. -/
noncomputable def passed (draws : Draws model.names.Chance) (state : model.State)
    (i : state.alive) (sort : model.names.Chance) : ℝ :=
  draws.waitsBefore i sort ((state.cell i).chances sort) + (state.cell i).waited sort

/-- After an event on a condition each cell is new or waits as it did. -/
theorem cell_jump (now : model.Posture) (i : now.alive) (u : ℕ → unitInterval)
    (j : (model.jump now i u).alive) :
    (((model.jump now i u).cell j).chances = 0 ∧ ((model.jump now i u).cell j).waited = 0) ∨
      ∃ alive : (j : Name) ∈ now.alive,
        ((model.jump now i u).cell j).chances = (now.cell ⟨j, alive⟩).chances ∧
          ((model.jump now i u).cell j).waited = (now.cell ⟨j, alive⟩).waited := by
  suffices all : ∀ next : model.State, model.jump now i u = next → ∀ j : next.alive,
      ((next.cell j).chances = 0 ∧ (next.cell j).waited = 0) ∨
        ∃ alive : (j : Name) ∈ now.alive, (next.cell j).chances = (now.cell ⟨j, alive⟩).chances ∧
          (next.cell j).waited = (now.cell ⟨j, alive⟩).waited from all _ rfl j
  unfold jump
  dsimp only
  split_ifs with leaves divides
  · rintro _ rfl j
    exact .inr ⟨Finset.mem_of_mem_erase j.2, rfl, rfl⟩
  · rintro _ rfl ⟨j, j_mem⟩
    unfold State.divide
    dsimp only
    by_cases first : j = Name.daughter i (now.cell i).events false
    · simp only [ite_eq_left first, true_and, true_or]
    by_cases second : j = Name.daughter i (now.cell i).events true
    · simp only [ite_eq_right first, ite_eq_left second, true_and, true_or]
    have alive : j ∈ now.alive := by simp_all [State.divide]
    simp only [ite_eq_right first, ite_eq_right second, dite_eq_left alive]
    exact .inr ⟨alive, trivial, trivial⟩
  · rintro _ rfl (j : now.alive)
    refine .inr ⟨j.2, ?_⟩
    rcases State.cell_change (state := now.toState) i (model.changed now i).mark j with
      ⟨eq, rfl⟩ | eq <;> rw [eq] <;> exact ⟨rfl, rfl⟩

/-- **What an event changes.** The state stays orderly, no cell has been through more of its waits,
and the potential falls. A division or a death takes a share of the biomass, or a cell, away from
the level that allows more of them, and a random event leaves that level as it is. -/
theorem after_le (lineal : model.isLineal) (r₀_pos : 0 < r₀) (endless : draws.IsEndless)
    {now : model.Posture} (orderly : now.IsOrderly r₀) {i : now.alive}
    (due : model.events.IsDue draws now i)
    {L W : ℝ} (L_nonneg : 0 ≤ L) (L_le : L ≤ W)
    (passed_le : ∀ (j : now.alive) sort, passed draws now.toState j sort ≤ L) :
    (model.events.after draws now i).IsOrderly r₀ ∧
      (∀ j sort, passed draws (model.events.after draws now i) j sort ≤ L) ∧
      ((2 * (model.events.after draws now i).biomass -
            2 * Real.pi * r₀ ^ 3 * (model.events.after draws now i).alive.card +
              2 * Real.pi * r₀ ^ 3 ≤
            2 * now.biomass - 2 * Real.pi * r₀ ^ 3 * now.alive.card ∧
          ∀ D, potential draws W D (model.events.after draws now i) + 1 ≤
            potential draws W (D + 1) now.toState) ∨
        (2 * (model.events.after draws now i).biomass -
            2 * Real.pi * r₀ ^ 3 * (model.events.after draws now i).alive.card =
            2 * now.biomass - 2 * Real.pi * r₀ ^ 3 * now.alive.card ∧
          ∀ D, potential draws W D (model.events.after draws now i) + 1 ≤
            potential draws W D now.toState)) := by
  rcases after_cases due with ⟨some, after_eq⟩ | ⟨_, sort, long, after_eq⟩ <;> rw [after_eq]
  · obtain ⟨orderly', less⟩ := jump_le lineal r₀_pos orderly some
      (draws.ofCondition i (now.cell i))
    refine ⟨orderly', fun j sort => ?_, less.imp (.imp_right (· draws W)) (.imp_right (· draws W))⟩
    unfold passed
    rcases cell_jump now i _ j with ⟨none, new⟩ | ⟨alive, chances, waited⟩
    · rw [none, new]
      simpa [Draws.waitsBefore] using L_nonneg
    · rw [chances, waited]
      exact passed_le ⟨j, alive⟩ sort
  · have struck := model.isStruck_struck (now.cell i) sort (draws.ofChance i (now.cell i) sort)
    have whole := (Draws.waitsBefore_succ_le long).trans (passed_le i sort)
    refine ⟨orderly.strike struck, fun (j : now.alive) other => ?_, .inr ⟨?_, fun D =>
      State.potential_strike struck (congrArg
      (fun mark : Mark model.names => model.changesLeft mark.strain) (model.mark_struck _ _ _))
        (Nat.lt_of_succ_lt (endless.lt_most (whole.trans L_le)))⟩⟩
    · unfold passed
      rcases State.cell_strike (state := now.toState) i
        (model.struck (now.cell i) sort (draws.ofChance i (now.cell i) sort)) j with
        ⟨eq, rfl⟩ | eq
      · refine le_of_eq_of_le (congrArg (fun cell : model.names.Cell =>
          draws.waitsBefore j other (cell.chances other) + cell.waited other) eq) ?_
        rw [struck.chances_eq, struck.waited_eq]
        simp only [Cell.struck]
        by_cases same : other = sort
        · subst same
          rwa [Function.update_self, Function.update_self, add_zero]
        · rw [Function.update_of_ne same, Function.update_of_ne same]
          exact passed_le j other
      · exact (congrArg (fun cell : model.names.Cell =>
          draws.waitsBefore j other (cell.chances other) + cell.waited other) eq).trans_le
            (passed_le j other)
    · exact congrArg (fun B => 2 * B - 2 * Real.pi * r₀ ^ 3 * now.alive.card)
        (State.biomass_strike struck)

/-- A stretch keeps a state orderly. -/
private theorem isOrderly_posture {stretch : Stretch model.device (Fin model.names.signals)
      (Fin model.names.species) model.names.Chance (Mark model.names)}
    (solves : model.coupled.IsSolution stretch.length stretch.start stretch.motion)
    (length_nonneg : 0 ≤ stretch.length) (orderly : stretch.start.IsOrderly r₀) :
    (stretch.posture stretch.length).IsOrderly r₀ := by
  have last : stretch.length ∈ Icc 0 stretch.length := ⟨length_nonneg, le_rfl⟩
  refine ⟨fun i => ?_, solves.isPressed last, fun i sort => ?_, fun i j k rest descends => ?_⟩
  · exact (orderly.thick i).trans_eq (solves.radius _ last i).symm
  · refine le_of_le_of_eq ?_ ((solves.waits i sort).eq _ last).symm
    rw [solves.cell_start]
    exact add_nonneg (orderly.waited_nonneg i sort)
      (intervalIntegral.integral_nonneg length_nonneg fun _ _ =>
        model.events.hazard_nonneg _ _ _)
  · exact (orderly.descends i j k rest descends).trans_eq
      (congrArg (2 * ·) (solves.events _ last i).symm)

/-- **Events do not pile up.** Let the random events of a run have rates of at most `Λ`, let its
stretches gain at most the biomass `G`, and let them last for at most the time `T`. The run has at
most as many events as the potential of its start, for waits of at most `U + Λ T` and as many
divisions and deaths as the biomass allows. -/
theorem card_events_le (lineal : model.isLineal) (r₀_pos : 0 < r₀)
    (endless : draws.IsEndless) (orderly : start.IsOrderly r₀)
    (run : model.coupled.IsJoined draws start N stretch) {G Λ T U : ℝ} {D : ℕ}
    (gain : ∀ n ≤ N + 1, ∑ j ∈ Finset.range n,
      ((stretch j).stop.biomass - (stretch j).start.biomass) ≤ G)
    (enough : 2 * (start.biomass + G) ≤ D * (2 * Real.pi * r₀ ^ 3)) (Λ_nonneg : 0 ≤ Λ)
    (U_nonneg : 0 ≤ U) (hazard_le : ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, ∀ i sort,
      model.hazard ((stretch j).posture t) i sort ≤ Λ)
    (passed_le : ∀ i sort, passed draws start i sort ≤ U)
    (short : ∑ j ∈ Finset.range (N + 1), (stretch j).length ≤ T) :
    N ≤ potential draws (U + Λ * T) D start := by
  set m := 2 * Real.pi * r₀ ^ 3 with m_eq
  have m_pos : 0 < m := by positivity
  let level (state : model.State) : ℝ := 2 * state.biomass - m * state.alive.card
  have level_nonneg {state : model.State} (orderly : state.IsOrderly r₀) : 0 ≤ level state := by
    have cells := orderly.card_le r₀_pos
    have some : 0 ≤ m * state.alive.card := by positivity
    simp only [level]
    linarith
  have part {n : ℕ} (n_le : n ≤ N + 1) : ∑ j ∈ Finset.range n, (stretch j).length ≤ T :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr n_le)
      fun j j_mem _ => run.length_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp j_mem))).trans
        short
  have each : ∀ n ≤ N, (stretch n).start.IsOrderly r₀ ∧
      (∀ i sort, passed draws (stretch n).start i sort ≤
        U + Λ * ∑ j ∈ Finset.range n, (stretch j).length) ∧
      ∃ d E, d + E = D ∧
        level (stretch n).start + d * m ≤ level start +
          2 * ∑ j ∈ Finset.range n, ((stretch j).stop.biomass - (stretch j).start.biomass) ∧
        n + potential draws (U + Λ * T) E (stretch n).start ≤
          potential draws (U + Λ * T) D start := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [run.starts]
      exact ⟨orderly, by simpa using passed_le, 0, D, by simp, by simp, by simp⟩
    | succ n ih =>
      intro n_lt
      have n_le := (Nat.lt_of_succ_le n_lt).le
      obtain ⟨before, waited, d, E, sum, count, left⟩ := ih n_le
      have solves := run.solves n n_le
      have length_nonneg := run.length_nonneg n n_le
      have last : (stretch n).length ∈ Icc 0 (stretch n).length := ⟨length_nonneg, le_rfl⟩
      have after := isOrderly_posture solves length_nonneg before
      -- the stretch
      have waited' : ∀ i sort, passed draws (stretch n).stop i sort ≤
          U + Λ * ∑ j ∈ Finset.range (n + 1), (stretch j).length := by
        intro i sort
        have law := solves.waits i sort
        have more : ∫ t in 0..(stretch n).length, model.coupled.events.hazard
            ((stretch n).motion.posture (stretch n).start.t t) i sort ≤ Λ * (stretch n).length := by
          have := intervalIntegral.integral_mono_on length_nonneg
            (law.integrable_of_mem last) (intervalIntegrable_const (c := Λ))
              fun t t_mem => hazard_le n n_le t t_mem i sort
          simpa [mul_comm] using this
        have waited_eq := law.eq _ last
        rw [solves.cell_start] at waited_eq
        have old : draws.waitsBefore i sort (((stretch n).start.cell i).chances sort) +
          ((stretch n).start.cell i).waited sort ≤ _ := waited i sort
        change draws.waitsBefore i sort
          (((stretch n).motion.cell (stretch n).length i).chances sort) +
            ((stretch n).motion.cell (stretch n).length i).waited sort ≤ _
        rw [solves.chances _ last i, waited_eq, Finset.sum_range_succ, mul_add]
        linarith
      have left' : n + potential draws (U + Λ * T) E (stretch n).stop ≤
          potential draws (U + Λ * T) D start := by
        refine le_of_eq_of_le (congrArg (n + ·) ?_) left
        refine Finset.sum_congr (s₁ := (Finset.univ : Finset (stretch n).start.alive)) rfl
          fun i _ => ?_
        change draws.remaining i _ ((stretch n).motion.cell (stretch n).length i).chances +
          draws.afterChances _ _ E
            (model.changesLeft ((stretch n).motion.cell (stretch n).length i).mark.strain) i
              ((stretch n).motion.cell (stretch n).length i).events = _
        rw [solves.chances _ last i, solves.events _ last i, solves.mark _ last i]
      have count' : level (stretch n).stop + d * m ≤ level start +
          2 * ∑ j ∈ Finset.range (n + 1),
            ((stretch j).stop.biomass - (stretch j).start.biomass) := by
        have alive : (stretch n).stop.alive.card = (stretch n).start.alive.card := rfl
        rw [Finset.sum_range_succ]
        simp only [level, alive] at count ⊢
        linarith
      -- the event
      obtain ⟨i, next, start_eq⟩ := run.jumps n (Nat.lt_of_succ_le n_lt)
      have lengths_nonneg : 0 ≤ ∑ j ∈ Finset.range (n + 1), (stretch j).length :=
        Finset.sum_nonneg fun j j_mem => run.length_nonneg j
          ((Nat.lt_succ_iff.mp (Finset.mem_range.mp j_mem)).trans n_le)
      obtain ⟨orderly', passed', change⟩ := after_le lineal r₀_pos endless after next.1
        (add_nonneg U_nonneg (mul_nonneg Λ_nonneg lengths_nonneg))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (part (Nat.le_succ_of_le n_lt)) Λ_nonneg))
        waited'
      have start_eq' : (stretch (n + 1)).start = model.events.after draws _ i := start_eq
      rw [← start_eq'] at orderly' passed' change
      refine ⟨orderly', passed', ?_⟩
      rcases change with ⟨less, falls⟩ | ⟨same, falls⟩
      · have count'' : level (stretch (n + 1)).start + (d + 1 : ℕ) * m ≤ level start +
            2 * ∑ j ∈ Finset.range (n + 1),
              ((stretch j).stop.biomass - (stretch j).start.biomass) := by
          have less' : level (stretch (n + 1)).start + m ≤ level (stretch n).stop := less
          push_cast
          linarith
        -- a division or a death was left
        have fits : d + 1 ≤ D := by
          have nonneg := level_nonneg orderly'
          have cells : 0 ≤ m * start.alive.card := by positivity
          have gain := gain (n + 1) (Nat.le_succ_of_le n_lt)
          have : ((d + 1 : ℕ) : ℝ) * m ≤ D * m := by
            refine le_trans ?_ enough
            have level_eq : level start = 2 * start.biomass - m * start.alive.card := rfl
            linarith
          exact_mod_cast le_of_mul_le_mul_right this m_pos
        obtain ⟨E, rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
        have potential' : _ + 1 ≤ potential _ _ _ (stretch n).stop := falls E
        exact ⟨d + 1, E, by omega, count'', by omega⟩
      · have same' : level (stretch (n + 1)).start = level (stretch n).stop := same
        have potential' : _ + 1 ≤ potential _ _ _ (stretch n).stop := falls E
        exact ⟨d, E, sum, by rw [same']; exact count', by omega⟩
  obtain ⟨_, _, _, _, _, _, left⟩ := each N le_rfl
  omega

end Runs

/-- **The starts of a sound model are orderly**, for the least of the radii of its strains. -/
theorem IsStart.isOrderly {state : model.State} (allowed : model.IsStart state)
    (thin : ∀ s, r₀ ≤ ((model.rangeOf s).leastRadius : ℝ)) : state.IsOrderly r₀ :=
  ⟨fun i => (thin _).trans (allowed.least_radius i),
    allowed.pressed, fun i _ => (congrFun (allowed.waited_eq i) _).ge, allowed.descends⟩

end Model

end MicroSimulator
