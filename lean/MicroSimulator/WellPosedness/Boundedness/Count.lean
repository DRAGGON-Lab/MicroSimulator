module

public import MicroSimulator.Coupling.History.History /- IsJoined, Stretch -/
public import MicroSimulator.Coupling.History.Waits /- IsEndless, most -/
public import MicroSimulator.Document.Meaning.Basic /- Model.coupled, jump -/
public import MicroSimulator.WellPosedness.Boundedness.Switches /- HasLeft, mostLeft -/
public import MicroSimulator.WellPosedness.Equations.InRange /- IsOrderly -/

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

A cell that sheds a particle adds its biomass as well as a cell. The biomass that a colony sheds in
a run, `Model.shedOver`, is therefore counted with what it gains, and since each particle has a
biomass of at least `m`, it bounds the number of particles.

## Changes of strain and joints

A change of strain changes neither `B` nor `n`, and nor does a joint that lets go. But changes on
conditions take time, since the levels of a cell change at bounded speeds, and a cell has one joint
at its upper tip and two poles with links. So it has only so many of these events left,
`Model.HasLeft`. A random event may leave it with as many as any cell has, `Model.mostLeft`, and so
may its birth.

## Random events

A cell whose random events of one sort have a rate of at most `Λ` has been through waits of at most
`Λ T` in the time `T`, and for almost all draws only so many waits are so short, `Draws.most`. A
cell therefore has only so many random events left, `Draws.remaining`. When it divides, its
daughters begin anew, but only so many divisions are left. `State.potential` adds up the most events
that can still come: for each cell the random events and the changes that it has left, and, for as
many divisions as are left, one for its end and all that its daughters may have. Every event lowers
it but the birth of a particle, which adds the events that may come of the particle. So there are no
more events than it says at the start and for the particles, which is `Model.card_events_le`.

## Names

This needs the names of daughters to be new. They are, because a living cell descends from another
only through what that one has shed, and what is shed has other names than daughters. A history
keeps this, `State.IsOrderly`. What a cell sheds next has a new name as well, since the name counts
what the cell has shed.
-/

@[expose] public section

open Set

namespace MicroSimulator

namespace State

variable {σ : Type*} {device : Device σ} {κ ξ η M : Type*} {state : State device κ ξ η M} {r₀ : ℝ}

/-! ### A cell leaves -/

/-- A cell that leaves takes its biomass with it. -/
theorem biomass_remove (i : state.alive) :
    (state.remove i).biomass = state.biomass - (state.cell i).rest.B := by
  have := state.sum_remove i fun _ cell => cell.rest.B
  exact eq_sub_of_add_eq' this

/-- A state stays orderly when a cell leaves. -/
theorem IsOrderly.remove [Encodable η] (orderly : state.IsOrderly r₀) (i : state.alive) :
    (state.remove i).IsOrderly r₀ where
  thick _ := orderly.thick _
  pressed _ := orderly.pressed _
  waited_nonneg _ := orderly.waited_nonneg _
  apart j k := orderly.apart ⟨j, Finset.mem_of_mem_erase j.2⟩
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

/-- A random event leaves no cell with fewer behind it. -/
theorem chances_le_strike (j : state.alive) (other : η) :
    (state.cell j).chances other ≤ ((state.strike i cell).cell j).chances other := by
  rcases cell_strike i cell j with ⟨eq, rfl⟩ | eq <;> rw [eq]
  rw [struck.chances_eq]
  by_cases same : other = sort
  · subst same
    simp [Cell.struck]
  · simp [Cell.struck, Function.update_of_ne same]

/-- A state stays orderly when a random event strikes a cell. -/
theorem IsOrderly.strike [Encodable η] (orderly : state.IsOrderly r₀) :
    (state.strike i cell).IsOrderly r₀ := by
  refine ⟨fun (j : state.alive) => ?_, fun (j : state.alive) => ?_,
    fun (j : state.alive) sort' => ?_, fun (a : state.alive) b k rest descends => ?_⟩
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
  · obtain ⟨other, count, less, same⟩ := orderly.apart a b k rest descends
    exact ⟨other, count, less.trans_le (chances_le_strike struck a other), same⟩

/-- **A state stays orderly when a cell sheds another** that is itself in order, under the name that
is next. -/
theorem IsOrderly.shed [Encodable η] (orderly : state.IsOrderly r₀) {born : Cell ξ η M}
    (thick : r₀ ≤ born.rest.r) (pressed : born.IsPressed) (waited : born.waited = 0) :
    (state.shed i cell (Name.shed i (Encodable.encode sort) ((state.cell i).chances sort))
      born).IsOrderly r₀ := by
  have strikes := orderly.strike struck
  set name := Name.shed i (Encodable.encode sort) ((state.cell i).chances sort) with name_eq
  set next := state.shed i cell name born with next_eq
  have cases (j : next.alive) : (∃ before : ↑j ∈ state.alive,
      next.cell j = (state.strike i cell).cell ⟨j, before⟩) ∨
        next.cell j = born ∧ (j : Name) = name := by
    by_cases before : ↑j ∈ state.alive
    exacts [.inl ⟨before, state.cell_shed_of_mem i cell j before⟩,
      .inr (state.cell_shed_of_notMem i cell j before)]
  refine ⟨fun j => ?_, fun j => ?_, fun j other => ?_, fun a b k rest descends => ?_⟩
  · rcases cases j with ⟨before, eq⟩ | ⟨eq, _⟩ <;> rw [eq]
    exacts [strikes.thick ⟨j, before⟩, thick]
  · rcases cases j with ⟨before, eq⟩ | ⟨eq, _⟩ <;> rw [eq]
    exacts [strikes.pressed ⟨j, before⟩, pressed]
  · rcases cases j with ⟨before, eq⟩ | ⟨eq, _⟩ <;> rw [eq]
    exacts [strikes.waited_nonneg ⟨j, before⟩ other, (congrFun waited other).ge]
  rcases cases a with ⟨a_mem, a_eq⟩ | ⟨_, a_name⟩ <;>
    rcases cases b with ⟨b_mem, _⟩ | ⟨_, b_name⟩
  · rw [a_eq]
    exact strikes.apart ⟨a, a_mem⟩ ⟨b, b_mem⟩ k rest descends
  · -- what is shed descends from its parent, and from what that one descends from
    rw [a_eq]
    rcases rest.eq_nil_or_concat with rfl | ⟨rest, last, rfl⟩
    · have ends := List.append_inj' (b_name.symm.trans descends) rfl
      have own : (⟨a, a_mem⟩ : (state.strike i cell).alive) = i := Subtype.ext ends.1.symm
      refine ⟨sort, (state.cell i).chances sort, ?_, (List.cons.inj ends.2).1.symm⟩
      have more : (state.cell i).chances sort < cell.chances sort := by
        rw [struck.chances_eq]
        simp [Cell.struck]
      exact more.trans_eq (congrArg (fun cell : Cell ξ η M => cell.chances sort)
        ((state.cell_strike_self i cell).symm.trans (congrArg (state.strike i cell).cell own.symm)))
    · have : (i : Name) ++ [Name.shedNumber (Encodable.encode sort) ((state.cell i).chances sort)] =
          (↑a ++ k :: rest) ++ [last] := by
        refine b_name.symm.trans (descends.trans ?_)
        simp
      exact strikes.apart ⟨a, a_mem⟩ i k rest (List.append_inj' this rfl).1
  · -- nothing descends from what is new
    obtain ⟨other, count, less, same⟩ := orderly.apart i ⟨b, b_mem⟩
      (Name.shedNumber (Encodable.encode sort) ((state.cell i).chances sort)) (k :: rest)
      (descends.trans (by rw [a_name, name_eq, Name.shed]; simp))
    obtain ⟨sort_eq, count_eq⟩ := Name.shedNumber_inj.mp same
    cases Encodable.encode_injective sort_eq
    omega
  · have := congrArg List.length descends
    simp [a_name, b_name] at this

/-- A random event leaves the biomass of the colony as it is. -/
theorem biomass_strike : (state.strike i cell).biomass = state.biomass := by
  refine Finset.sum_congr rfl fun (j : state.alive) _ => ?_
  rcases cell_strike i cell j with ⟨eq, same⟩ | eq <;> rw [eq]
  unfold Rod.B
  rw [struck.l_eq, struck.r_eq, same]

end Strike

/-- **A cell that sheds another** adds the biomass of the new one. -/
theorem biomass_shed [DecidableEq η] {i : state.alive} {cell : Cell ξ η M} {sort : η}
    (struck : cell.IsStruck (state.cell i) sort) {name : Name} {born : Cell ξ η M}
    (new : name ∉ state.alive) :
    (state.shed i cell name born).biomass = state.biomass + born.rest.B := by
  rw [← biomass_strike struck, add_comm]
  exact state.sum_shed i cell (fun _ cell => cell.rest.B) new

/-! ### A cell divides -/

/-- A rod that is made longer by a compression leaves room for it. -/
theorem _root_.MicroSimulator.Cell.isPressed_lengthened (rod : Rod) {C : ℝ} (C_nonneg : 0 ≤ C)
    {q : ξ → ℝ} {mark : M} {chances : η → ℕ} {waited : η → ℝ} :
    (⟨rod.lengthened C, C, q, mark, chances, waited⟩ : Cell ξ η M).IsPressed :=
  ⟨C_nonneg, (le_add_of_nonneg_left rod.l_nonneg).trans (le_max_left _ _)⟩

/-- What a cell is after a division: a daughter, or a cell that was there. -/
theorem divide_cases {i : state.alive} (division : Division (state.cell i).pressed)
    (turn : Bool → ℝ³) (q : Bool → ξ → ℝ) (mark : Bool → M)
    (j : (state.divide i division turn q mark).alive) :
    (∃ second, (j : Name) = Name.daughter i second ∧
      ((state.divide i division turn q mark).cell j).rest.r = (state.cell i).rest.r ∧
      ((state.cell i).IsPressed → ((state.divide i division turn q mark).cell j).IsPressed) ∧
      ((state.divide i division turn q mark).cell j).waited = 0) ∨
    ∃ alive : ↑j ∈ state.alive, (j : Name) ≠ i ∧
      (state.divide i division turn q mark).cell j = state.cell ⟨j, alive⟩ := by
  have j_mem := j.2
  simp only [divide, Finset.mem_insert, Finset.mem_erase] at j_mem
  by_cases first : (j : Name) = Name.daughter i false
  · refine .inl ⟨false, first, ?_⟩
    simp only [divide, ite_eq_left first]
    exact ⟨rfl, fun pressed => Cell.isPressed_lengthened _
      (mul_nonneg division.α_pos.le pressed.1), trivial⟩
  by_cases second : (j : Name) = Name.daughter i true
  · refine .inl ⟨true, second, ?_⟩
    simp only [divide, ite_eq_right first, ite_eq_left second]
    exact ⟨rfl, fun pressed => Cell.isPressed_lengthened _
      (mul_nonneg (sub_nonneg.mpr division.α_lt_one.le) pressed.1), trivial⟩
  have old := (j_mem.resolve_left first).resolve_left second
  refine .inr ⟨old.2, old.1, ?_⟩
  simp only [divide, ite_eq_right first, ite_eq_right second, dite_eq_left old.2]

/-- A state stays orderly when a cell divides. -/
theorem IsOrderly.divide [Encodable η] (orderly : state.IsOrderly r₀) (i : state.alive)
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
  rcases cases a with ⟨second, a_eq, _⟩ | ⟨a_alive, a_ne, a_cell⟩ <;>
    rcases cases b with ⟨second', b_eq, _⟩ | ⟨b_alive, _, _⟩
  · -- both are daughters, whose names are as long
    have := congrArg List.length descends
    simp [a_eq, b_eq, Name.daughter] at this
  · -- a cell that was there does not descend from a new name
    obtain ⟨_, _, _, same⟩ := orderly.apart i ⟨b, b_alive⟩ second.toNat (k :: rest)
      (by simp [descends, a_eq, Name.daughter])
    exact absurd same (Name.toNat_ne_shedNumber _ _ _)
  · -- a daughter descends from what its parent descends from
    rw [a_cell]
    rcases rest.eq_nil_or_concat with rfl | ⟨rest, last, rfl⟩
    · have : (i : Name) ++ [second'.toNat] = ↑a ++ [k] := b_eq.symm.trans descends
      exact absurd (List.append_inj' this rfl).1.symm a_ne
    · have : (i : Name) ++ [second'.toNat] = (↑a ++ k :: rest) ++ [last] := by
        refine b_eq.symm.trans (descends.trans ?_)
        simp
      exact orderly.apart ⟨a, a_alive⟩ i k rest (List.append_inj' this rfl).1
  · rw [a_cell]
    exact orderly.apart ⟨a, a_alive⟩ ⟨b, b_alive⟩ k rest descends

/-- A division makes one cell more, where the names of the daughters are new. -/
theorem card_divide {i : state.alive} (division : Division (state.cell i).pressed)
    (turn : Bool → ℝ³) (q : Bool → ξ → ℝ) (mark : Bool → M) (fresh : state.IsFresh i) :
    (state.divide i division turn q mark).alive.card = state.alive.card + 1 := by
  have second_new : Name.daughter i true ∉ state.alive.erase i :=
    fun mem => fresh true (Finset.mem_of_mem_erase mem)
  have first_new : Name.daughter i false ∉
      insert (Name.daughter i true) (state.alive.erase i) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨(Name.daughter_ne _).symm, fun mem => fresh false (Finset.mem_of_mem_erase mem)⟩
  change (insert _ (insert _ (state.alive.erase i))).card = _
  rw [Finset.card_insert_of_notMem first_new, Finset.card_insert_of_notMem second_new,
    Finset.card_erase_of_mem i.2]
  have := Finset.card_pos.mpr ⟨_, i.2⟩
  omega

/-! ### A cell changes its mark -/

/-- What a cell is after a change of some cell: as it was, or that cell with its new
mark. -/
theorem cell_change (i : state.alive) (mark : M) (j : state.alive) :
    ((state.change i mark).cell j = { state.cell i with mark := mark } ∧ j = i) ∨
      (state.change i mark).cell j = state.cell j := by
  by_cases same : j = i
  · subst same
    exact .inl ⟨cell_change_self _ _ _, rfl⟩
  · exact .inr (cell_change_of_ne _ _ _ same)

/-- A state stays orderly when a cell changes its mark. -/
theorem IsOrderly.change [Encodable η] (orderly : state.IsOrderly r₀) (i : state.alive)
    (mark : M) :
    (state.change i mark).IsOrderly r₀ := by
  have cases := state.cell_change i mark
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun a b k rest descends => ?_⟩
  rotate_right
  · have before := orderly.apart a b k rest descends
    rcases cases a with ⟨eq, own⟩ | eq <;> rw [eq]
    · rwa [own] at before
    · exact before
  · rcases cases j with ⟨eq, _⟩ | eq <;> rw [eq]
    exacts [orderly.thick i, orderly.thick j]
  · rcases cases j with ⟨eq, _⟩ | eq <;> rw [eq]
    exacts [orderly.pressed i, orderly.pressed j]
  · rcases cases j with ⟨eq, _⟩ | eq <;> rw [eq]
    exacts [orderly.waited_nonneg i, orderly.waited_nonneg j]

/-- A change of a mark takes no biomass and brings none. -/
theorem biomass_change (i : state.alive) (mark : M) :
    (state.change i mark).biomass = state.biomass :=
  Finset.sum_congr (s₁ := (Finset.univ : Finset state.alive)) rfl fun j _ => by
    rcases state.cell_change i mark j with ⟨eq, rfl⟩ | eq <;> rw [eq]

/-! ### How many events are left -/

section Potential

variable [Fintype η]

/-- **The most events that a cell can have** before it divides or dies, if `n` random events and `c`
changes of its strain are left to it, and each random event may leave it `R` changes. -/
def eventsWithin (R n c : ℕ) : ℕ :=
  n + (c + R * n)

/-- **The most events that can come of the end of a cell**, if `D` divisions and deaths are left and
a cell is born with at most `R` changes of its strain left: its end, and all events of its
daughters. -/
noncomputable def _root_.MicroSimulator.Draws.afterEnd (draws : Draws η) (R : ℕ) (W : ℝ) :
    ℕ → Name → ℕ
  | 0, _ => 0
  | D + 1, name => 1 + ∑ second : Bool,
      (eventsWithin R (draws.remaining (name.daughter second) W 0) R +
        draws.afterEnd R W D (name.daughter second))

/-- **The most events that can come of a new cell**, itself or its line. -/
noncomputable def _root_.MicroSimulator.Draws.ofBirth (draws : Draws η) (R : ℕ) (W : ℝ) (D : ℕ)
    (name : Name) : ℕ :=
  eventsWithin R (draws.remaining name W 0) R + draws.afterEnd R W D name

/-- With more divisions left more events can come. -/
theorem _root_.MicroSimulator.Draws.afterEnd_le_succ (draws : Draws η) (R : ℕ) (W : ℝ) (D : ℕ)
    (name : Name) : draws.afterEnd R W D name ≤ draws.afterEnd R W (D + 1) name := by
  induction D generalizing name with
  | zero => exact Nat.zero_le _
  | succ D step =>
    exact Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Nat.add_le_add_left (step _) _) _

/-- **The most events that can still come** in a colony whose cells each go through waits of at most
`W` in all, if `D` divisions and deaths are left, and the cell of each name can change its mark
`left name` times, which is at most `R`. -/
noncomputable def potential (draws : Draws η) (left : Name → ℕ) (R : ℕ) (W : ℝ) (D : ℕ)
    (state : State device κ ξ η M) : ℕ :=
  ∑ i : state.alive,
    (eventsWithin R (draws.remaining i W (state.cell i).chances) (left i) +
      draws.afterEnd R W D i)

variable {draws : Draws η} {left : Name → ℕ} {R c : ℕ} {W : ℝ} {D : ℕ}

/-- **A random event lowers the potential**, though it may leave the cell with as many changes of
the mark as any has. -/
theorem potential_strike [DecidableEq η] (c_le : c ≤ R) {i : state.alive}
    {cell : Cell ξ η M} {sort : η} (struck : cell.IsStruck (state.cell i) sort)
    (fewer : (state.cell i).chances sort < draws.most i sort W) :
    potential draws (Function.update left i c) R W D (state.strike i cell) + 1 ≤
      potential draws left R W D state := by
  have less : draws.remaining i W cell.chances + 1 ≤ draws.remaining i W (state.cell i).chances :=
    struck.chances_eq ▸ Draws.remaining_update fewer
  have events : eventsWithin R (draws.remaining i W cell.chances) c <
      eventsWithin R (draws.remaining i W (state.cell i).chances) (left i) := by
    have times := Nat.mul_le_mul_left R less
    rw [Nat.mul_add, Nat.mul_one] at times
    unfold eventsWithin
    omega
  refine Nat.succ_le_of_lt (Finset.sum_lt_sum (s := (Finset.univ : Finset state.alive))
    (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩)
  · by_cases own : j = i
    · rw [own, state.cell_strike_self i cell, Function.update_self]
      exact Nat.add_le_add_right events.le _
    · rw [state.cell_strike_of_ne i cell own, Function.update_of_ne (Subtype.coe_injective.ne own)]
  · rw [state.cell_strike_self i cell, Function.update_self]
    exact Nat.add_lt_add_right events _

/-- **What a cell sheds adds what can come of it.** -/
theorem potential_shed [DecidableEq η] {c' : ℕ} (c_le : c ≤ R) (c'_le : c' ≤ R) {i : state.alive}
    {cell born : Cell ξ η M} {sort : η} (struck : cell.IsStruck (state.cell i) sort)
    (fewer : (state.cell i).chances sort < draws.most i sort W) {name : Name}
    (new : name ∉ state.alive) (chances : born.chances = 0) :
    potential draws (Function.update (Function.update left i c) name c') R W D
        (state.shed i cell name born) + 1 ≤
      potential draws left R W D state + draws.ofBirth R W D name := by
  have strikes := potential_strike (left := left) (D := D) c_le struck fewer
  have sum := state.sum_shed i cell (born := born) (fun j cell =>
    eventsWithin R (draws.remaining j W cell.chances)
      (Function.update (Function.update left i c) name c' j) + draws.afterEnd R W D j) new
  have old : ∑ j : (state.strike i cell).alive,
      (eventsWithin R (draws.remaining j W ((state.strike i cell).cell j).chances)
        (Function.update (Function.update left i c) name c' j) + draws.afterEnd R W D j) =
      potential draws (Function.update left i c) R W D (state.strike i cell) :=
    Finset.sum_congr rfl fun j _ => by
      have other : (j : Name) ≠ name := fun same => new (same ▸ j.2)
      rw [Function.update_of_ne other]
  have birth : eventsWithin R (draws.remaining name W born.chances) c' ≤
      eventsWithin R (draws.remaining name W 0) R := by
    rw [chances]
    exact Nat.add_le_add_left (Nat.add_le_add_right c'_le _) _
  rw [old, Function.update_self] at sum
  unfold Draws.ofBirth
  change (∑ j : (state.shed i cell name born).alive, _) + 1 ≤ _
  omega

/-- With more divisions left no fewer events can come of a new cell. -/
theorem _root_.MicroSimulator.Draws.ofBirth_mono (draws : Draws η) (R : ℕ) (W : ℝ) (name : Name) :
    Monotone fun D => draws.ofBirth R W D name :=
  monotone_nat_of_le_succ fun D => Nat.add_le_add_left (draws.afterEnd_le_succ R W D name) _

/-- **A change that leaves fewer lowers the potential.** -/
theorem potential_change {i : state.alive} {mark : M} (fewer : c < left i) :
    potential draws (Function.update left i c) R W D (state.change i mark) + 1 ≤
      potential draws left R W D state := by
  have events (n : ℕ) : eventsWithin R n c < eventsWithin R n (left i) := by
    unfold eventsWithin
    omega
  refine Nat.succ_le_of_lt (Finset.sum_lt_sum (s := (Finset.univ : Finset state.alive))
    (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩)
  · by_cases own : j = i
    · rw [own, state.cell_change_self i mark, Function.update_self]
      exact Nat.add_le_add_right (events _).le _
    · rw [state.cell_change_of_ne i mark own,
        Function.update_of_ne (Subtype.coe_injective.ne own)]
  · rw [state.cell_change_self i mark, Function.update_self]
    exact Nat.add_lt_add_right (events _) _

/-- With more divisions left the potential is no less. -/
private theorem potential_le_succ :
    potential draws left R W D state ≤ potential draws left R W (D + 1) state :=
  Finset.sum_le_sum fun _ _ => Nat.add_le_add_left (draws.afterEnd_le_succ R W D _) _

/-- **A cell that leaves lowers the potential.** -/
theorem potential_remove (i : state.alive) :
    potential draws left R W D (state.remove i) + 1 ≤ potential draws left R W (D + 1) state := by
  have sum := state.sum_remove i fun name cell =>
    eventsWithin R (draws.remaining name W cell.chances) (left name) +
      draws.afterEnd R W (D + 1) name
  have less : potential draws left R W D (state.remove i) ≤ _ := potential_le_succ
  have one : 1 ≤ draws.afterEnd R W (D + 1) i := Nat.le_add_right 1 _
  unfold potential at less ⊢
  omega

/-- **A division lowers the potential**, whatever is left to the daughters. -/
theorem potential_divide {left' : Name → ℕ} {i : state.alive}
    (same : ∀ j : state.alive, left' j = left j)
    (left'_le : ∀ second, left' (Name.daughter i second) ≤ R)
    (division : Division (state.cell i).pressed)
    (turn : Bool → ℝ³) (q : Bool → ξ → ℝ) (mark : Bool → M) (fresh : state.IsFresh i) :
    potential draws left' R W D (state.divide i division turn q mark) + 1 ≤
      potential draws left R W (D + 1) state := by
  rw [show potential draws left R W (D + 1) state = potential draws left' R W (D + 1) state from
    Finset.sum_congr rfl fun j _ => by rw [same j]]
  let each (D : ℕ) (name : Name) (cell : Cell ξ η M) : ℕ :=
    eventsWithin R (draws.remaining name W cell.chances) (left' name) +
      draws.afterEnd R W D name
  obtain ⟨daughter, born, sum⟩ := exists_sum_divide (each D) division turn q mark fresh
  have others := Finset.add_sum_erase (Finset.univ : Finset state.alive)
    (fun j => each D j (state.cell j)) (Finset.mem_univ i)
  have others' := Finset.add_sum_erase (Finset.univ : Finset state.alive)
    (fun j => each (D + 1) j (state.cell j)) (Finset.mem_univ i)
  have less : ∑ j ∈ (Finset.univ : Finset state.alive).erase i, each D j (state.cell j) ≤
      ∑ j ∈ (Finset.univ : Finset state.alive).erase i, each (D + 1) j (state.cell j) :=
    Finset.sum_le_sum fun _ _ => Nat.add_le_add_left (draws.afterEnd_le_succ R W D _) _
  have born_le (second : Bool) : each D (Name.daughter i second) (daughter second) ≤
      eventsWithin R (draws.remaining (Name.daughter i second) W 0) R +
        draws.afterEnd R W D (Name.daughter i second) := by
    simp only [each, born second]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (left'_le second) _) _) _
  have parent : 1 + (each D (Name.daughter i true) (daughter true) +
      each D (Name.daughter i false) (daughter false)) ≤ each (D + 1) i (state.cell i) := by
    refine le_trans ?_ (Nat.le_add_left _ _)
    unfold Draws.afterEnd
    rw [Fintype.sum_bool]
    exact Nat.add_le_add_left (Nat.add_le_add (born_le true) (born_le false)) _
  change (∑ j : (state.divide i division turn q mark).alive,
    each D j ((state.divide i division turn q mark).cell j)) + 1 ≤
      ∑ j : state.alive, each (D + 1) j (state.cell j)
  beta_reduce at others others'
  omega

end Potential

end State

namespace Model

variable {model : Model} {r₀ : ℝ}

/-- **A cell that is due dies, divides, changes its strain, or lets go of its joint or of its
links.** -/
theorem change_of_due {now : model.Posture} {i : now.alive}
    (lives : ¬ 0 ≤ model.margin now i .death)
    (whole : ¬ (2 * (now.cell i).rest.r ≤ (now.cell i).pressed.l ∧
      (0 ≤ model.margin now i .divisionLength ∨ 0 ≤ model.margin now i .divisionCondition)))
    (due : ∃ kind, 0 ≤ model.margin now i kind) :
    (∃ k, 0 ≤ model.margin now i (.change k)) ∨ 0 ≤ model.margin now i .joint ∨
      ∃ up, 0 ≤ model.margin now i (.detach up) := by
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
  | change k => exact .inl ⟨k, past⟩
  | joint => exact .inr (.inl past)
  | detach up => exact .inr (.inr ⟨up, past⟩)

/-- **An event on a condition leaves a state orderly.** -/
theorem isOrderly_jump {now : model.Posture} (orderly : now.IsOrderly r₀) (i : now.alive)
    (u : ℕ → unitInterval) : (model.jump now i u).IsOrderly r₀ := by
  unfold jump
  dsimp only
  split_ifs
  exacts [orderly.remove i, orderly.divide _ _ _ _ _, orderly.change i _]

/-- **The events on conditions that are left to each cell** of a colony, by its name. -/
def AreLeft (watch : model.Watch) (V t₀ T : ℝ) (state : model.State) (left : Name → ℕ) : Prop :=
  ∀ i : state.alive, HasLeft watch V t₀ T state.t (state.cell i).mark
    (watch.trait state.c (state.cell i)) (left i)

/-- **The most events that can still come** in a colony of a document. -/
noncomputable abbrev potential (draws : Draws model.names.Chance) (left : Name → ℕ) (R : ℕ) (W : ℝ)
    (D : ℕ) (state : model.State) : ℕ :=
  State.potential draws left R W D state

/-- **What an event on a condition leaves**: a lower potential. A division or
a death leaves less of `2 B - m n`, by at least `m`, and one division or death less to come. A
change of strain leaves both as they are, and so do a joint and links that let go. -/
theorem jump_le (unwinds : model.unwinds) (r₀_pos : 0 < r₀) {now : model.Posture}
    (orderly : now.IsOrderly r₀) {i : now.alive} (due : ∃ kind, 0 ≤ model.margin now i kind)
    (u : ℕ → unitInterval) {watch : model.Watch}
    (shows : watch.Shows (levelsOf (model.reading now i)) (watch.trait now.c (now.cell i)))
    {V t₀ T : ℝ} (V_nonneg : 0 ≤ V) (later : t₀ ≤ now.t)
    (short : now.t ≤ t₀ + T) {left : Name → ℕ} (areLeft : AreLeft watch V t₀ T now.toState left) :
    ∃ left', AreLeft watch V t₀ T (model.jump now i u) left' ∧
      ((2 * (model.jump now i u).biomass -
            2 * Real.pi * r₀ ^ 3 * (model.jump now i u).alive.card + 2 * Real.pi * r₀ ^ 3 ≤
            2 * now.biomass - 2 * Real.pi * r₀ ^ 3 * now.alive.card ∧
          ∀ (draws : Draws model.names.Chance) W D,
            potential draws left' (mostLeft watch V T) W D (model.jump now i u) + 1 ≤
              potential draws left (mostLeft watch V T) W (D + 1) now.toState) ∨
        (2 * (model.jump now i u).biomass -
            2 * Real.pi * r₀ ^ 3 * (model.jump now i u).alive.card =
            2 * now.biomass - 2 * Real.pi * r₀ ^ 3 * now.alive.card ∧
          (model.jump now i u).biomass = now.biomass ∧
          ∀ (draws : Draws model.names.Chance) W D,
            potential draws left' (mostLeft watch V T) W D (model.jump now i u) + 1 ≤
              potential draws left (mostLeft watch V T) W D now.toState)) := by
  unfold jump
  dsimp only
  split_ifs with leaves divides
  · refine ⟨left, fun j => areLeft ⟨j, Finset.mem_of_mem_erase j.2⟩,
      .inl ⟨?_, fun _ _ _ => State.potential_remove i⟩⟩
    have mass := orderly.le_B r₀_pos i
    have card : ((now.toState.remove i).alive.card : ℝ) = now.alive.card - 1 := by
      change ((now.alive.erase i).card : ℝ) = _
      rw [Finset.card_erase_of_mem i.2, Nat.cast_sub (Finset.card_pos.mpr ⟨_, i.2⟩), Nat.cast_one]
    rw [State.biomass_remove, card]
    linarith
  · have fresh := orderly.isFresh i
    -- what a cell that was there has left, and as much as any for a daughter
    suffices new : ∀ next : model.State, next.t = now.t → next.c = now.c →
        (∀ (j : next.alive) (before : ↑j ∈ now.alive), next.cell j = now.cell ⟨j, before⟩) →
        AreLeft watch V t₀ T next fun name => if before : name ∈ now.alive then left name else
          if new : name ∈ next.alive then
            mostSwitches watch V T + loosenings (next.cell ⟨name, new⟩).mark else 0 by
      refine ⟨_, new _ rfl rfl fun j before => ?_, .inl ⟨?_, fun _ _ _ =>
        State.potential_divide (fun j => dite_eq_left j.2) (fun second => ?_) _ _ _ _ fresh⟩⟩
      · rcases State.divide_cases _ _ _ _ j with ⟨second, name_eq, _⟩ | ⟨_, _, same⟩
        exacts [absurd (name_eq ▸ before) (fresh second), same]
      · rw [State.biomass_divide _ _ _ _ (orderly.pressed i) fresh,
          State.card_divide _ _ _ _ fresh]
        push_cast
        linarith
      · rw [dite_eq_right (fresh second)]
        split_ifs
        exacts [Nat.add_le_add_left (loosenings_le _) _, Nat.zero_le _]
    intro next t_eq c_eq same j
    beta_reduce
    by_cases before : ↑j ∈ now.alive
    · rw [dite_eq_left before, same j before, t_eq, c_eq]
      exact areLeft ⟨j, before⟩
    · rw [dite_eq_right before, dite_eq_left j.2]
      exact hasLeft_most _ _ _ _ _ _ _
  · obtain ⟨c, less, has⟩ := (areLeft i).exists_lt unwinds V_nonneg later short shows
      (change_of_due leaves divides due)
    refine ⟨Function.update left i c, fun (j : now.alive) => ?_,
      .inr ⟨?_, State.biomass_change _ _, fun _ _ _ => State.potential_change less⟩⟩
    · by_cases own : j = i
      · rw [own, State.cell_change_self, Function.update_self]
        exact has
      · rw [State.cell_change_of_ne _ _ _ own,
          Function.update_of_ne (Subtype.coe_injective.ne own)]
        exact areLeft j
    rw [State.biomass_change]
    rfl

/-- **What an event that is due leaves**: what its condition does, or, where no condition is met,
what a random event of some sort does, once the cell has waited for one as long as was drawn. -/
theorem after_cases {draws : Draws model.names.Chance} {now : model.Posture} {i : now.alive}
    (due : model.events.IsDue draws now i) :
    ((∃ kind, 0 ≤ model.margin now i kind) ∧
        model.events.after draws now i = model.jump now i (draws.ofDivision i)) ∨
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

/-- An event takes no time. -/
theorem jump_t (now : model.Posture) (i : now.alive) (u : ℕ → unitInterval) :
    (model.jump now i u).t = now.t := by
  unfold jump
  dsimp only
  split_ifs <;> rfl

/-- So does a random event. -/
theorem after_t (draws : Draws model.names.Chance) (now : model.Posture) (i : now.alive) :
    (model.events.after draws now i).t = now.t := by
  unfold Events.after
  split_ifs
  exacts [jump_t _ _ _, model.chance_t _ _ _ _, rfl]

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
    by_cases first : j = Name.daughter i false
    · simp only [ite_eq_left first, true_and, true_or]
    by_cases second : j = Name.daughter i true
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
the level that allows more of them, and a random event leaves that level as it is. A cell that sheds
adds another, with its biomass and with what can come of it. -/
theorem after_le (unwinds : model.unwinds) (r₀_pos : 0 < r₀)
    (round : ∀ m, r₀ ≤ ((model.strain m).radius : ℚ)) (endless : draws.IsEndless)
    {now : model.Posture} (orderly : now.IsOrderly r₀) {i : now.alive}
    (due : model.events.IsDue draws now i)
    {L W : ℝ} (L_nonneg : 0 ≤ L) (L_le : L ≤ W)
    (passed_le : ∀ (j : now.alive) sort, passed draws now.toState j sort ≤ L)
    {watch : model.Watch}
    (shows : watch.Shows (levelsOf (model.reading now i)) (watch.trait now.c (now.cell i)))
    {V t₀ T : ℝ} (V_nonneg : 0 ≤ V) (later : t₀ ≤ now.t) (short : now.t ≤ t₀ + T)
    {left : Name → ℕ} (areLeft : AreLeft watch V t₀ T now.toState left) :
    (model.events.after draws now i).IsOrderly r₀ ∧
      (∀ j sort, passed draws (model.events.after draws now i) j sort ≤ L) ∧
      ∃ left', AreLeft watch V t₀ T (model.events.after draws now i) left' ∧
      ((2 * (model.events.after draws now i).biomass -
            2 * Real.pi * r₀ ^ 3 * (model.events.after draws now i).alive.card +
              2 * Real.pi * r₀ ^ 3 ≤
            2 * now.biomass - 2 * Real.pi * r₀ ^ 3 * now.alive.card ∧
          ∀ D,
            potential draws left' (mostLeft watch V T) W D (model.events.after draws now i) + 1 ≤
            potential draws left (mostLeft watch V T) W (D + 1) now.toState) ∨
        (2 * (model.events.after draws now i).biomass -
            2 * Real.pi * r₀ ^ 3 * (model.events.after draws now i).alive.card =
            2 * now.biomass - 2 * Real.pi * r₀ ^ 3 * now.alive.card ∧
          (model.events.after draws now i).biomass = now.biomass ∧
          ∀ D,
            potential draws left' (mostLeft watch V T) W D (model.events.after draws now i) + 1 ≤
            potential draws left (mostLeft watch V T) W D now.toState) ∨
        (model.events.after draws now i).alive.card = now.alive.card + 1 ∧
          now.biomass + 2 * Real.pi * r₀ ^ 3 ≤ (model.events.after draws now i).biomass ∧
          ∃ sort, (now.cell i).chances sort < draws.most i sort W ∧
            model.shedsNow (now.cell i).mark.strain ∧
            ∀ D,
            potential draws left' (mostLeft watch V T) W D (model.events.after draws now i) + 1 ≤
              potential draws left (mostLeft watch V T) W D now.toState +
                draws.ofBirth (mostLeft watch V T) W D
                  (Name.shed i (Encodable.encode sort) ((now.cell i).chances sort))) := by
  rcases after_cases due with ⟨some, after_eq⟩ | ⟨_, sort, long, after_eq⟩ <;> rw [after_eq]
  · obtain ⟨left', areLeft', less⟩ := jump_le unwinds r₀_pos orderly some
      (draws.ofDivision i) shows V_nonneg later short areLeft
    refine ⟨isOrderly_jump orderly i _, fun j sort => ?_, left', areLeft',
      less.imp (.imp_right (· draws W)) fun ⟨same, whole, less⟩ =>
        .inl ⟨same, whole, less draws W⟩⟩
    unfold passed
    rcases cell_jump now i _ j with ⟨none, new⟩ | ⟨alive, chances, waited⟩
    · rw [none, new]
      simpa [Draws.waitsBefore] using L_nonneg
    · rw [chances, waited]
      exact passed_le ⟨j, alive⟩ sort
  · have struck := model.isStruck_struck (now.cell i) sort (draws.ofChance i (now.cell i) sort)
    have whole := (Draws.waitsBefore_succ_le long).trans (passed_le i sort)
    have fewer := Nat.lt_of_succ_lt (endless.lt_most (whole.trans L_le))
    have waits (j : now.alive) (other) : passed draws (now.toState.strike i
        (model.struck (now.cell i) sort (draws.ofChance i (now.cell i) sort))) j other ≤ L := by
      unfold passed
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
    -- what is left to the cells that were there
    set after := model.struck (now.cell i) sort (draws.ofChance i (now.cell i) sort)
    set c := mostSwitches watch V T + loosenings after.mark
    have c_le : c ≤ mostLeft watch V T := Nat.add_le_add_left (loosenings_le _) _
    have remain : AreLeft watch V t₀ T (now.toState.strike i after) (Function.update left i c) :=
      fun (j : now.alive) => by
        by_cases own : j = i
        · rw [own, State.cell_strike_self, Function.update_self]
          exact hasLeft_most _ _ _ _ _ _ _
        · rw [State.cell_strike_of_ne _ _ _ own,
            Function.update_of_ne (Subtype.coe_injective.ne own)]
          exact areLeft j
    rcases model.chance_cases now i sort (draws.ofChance i (now.cell i) sort) with
      eq | ⟨m, x, sheds, _, eq⟩ <;> rw [eq]
    · refine ⟨orderly.strike struck, waits, _, remain, .inr (.inl ⟨?_, State.biomass_strike struck,
        fun D => State.potential_strike c_le struck fewer⟩)⟩
      exact congrArg (fun B => 2 * B - 2 * Real.pi * r₀ ^ 3 * now.alive.card)
        (State.biomass_strike struck)
    · have new := orderly.shed_notMem i sort
      have thick : r₀ ≤ (model.particle m x (draws.ofChance i (now.cell i) sort)).rest.r :=
        (round m).trans_eq (model.r_particleRod m x).symm
      have pressed : (model.particle m x (draws.ofChance i (now.cell i) sort)).IsPressed :=
        Cell.isPressed_of_eq rfl
      have orderly' := orderly.shed (sort := sort) struck thick pressed rfl
      set born := model.particle m x (draws.ofChance i (now.cell i) sort)
      refine ⟨orderly', fun j other => ?_, Function.update (Function.update left i c) _
        (mostSwitches watch V T + loosenings born.mark), fun j => ?_, .inr (.inr
          ⟨Finset.card_insert_of_notMem new, ?_, sort, fewer, decide_eq_true ⟨m, sheds⟩, fun D =>
            State.potential_shed c_le (Nat.add_le_add_left (loosenings_le _) _) struck fewer new
              rfl⟩)⟩
      · unfold passed
        by_cases before : ↑j ∈ now.alive
        · rw [now.toState.cell_shed_of_mem i _ j before]
          exact waits ⟨j, before⟩ other
        · rw [(now.toState.cell_shed_of_notMem i _ j before).1]
          simpa [born, Draws.waitsBefore, particle, foundedCell] using L_nonneg
      · by_cases before : ↑j ∈ now.alive
        · have other : (j : Name) ≠ Name.shed i (Encodable.encode sort)
              ((now.cell i).chances sort) := fun same => new (same ▸ before)
          rw [now.toState.cell_shed_of_mem i _ j before, Function.update_of_ne other]
          exact remain ⟨j, before⟩
        · obtain ⟨eq, name_eq⟩ := now.toState.cell_shed_of_notMem i _ j before
          rw [eq, name_eq, Function.update_self]
          exact hasLeft_most _ _ _ _ _ _ _
      · rw [State.biomass_shed struck new]
        exact add_le_add le_rfl (Rod.le_B _ r₀_pos.le thick)

/-- A stretch keeps a state orderly. -/
private theorem isOrderly_posture {stretch : Stretch model.device (Fin model.names.signals)
      (Fin model.names.species) model.names.Chance (Mark model.names)}
    (solves : model.coupled.IsSolution stretch.length stretch.start stretch.motion)
    (length_nonneg : 0 ≤ stretch.length) (orderly : stretch.start.IsOrderly r₀) :
    (stretch.posture stretch.length).IsOrderly r₀ := by
  have last : stretch.length ∈ Icc 0 stretch.length := ⟨length_nonneg, le_rfl⟩
  refine ⟨fun i => ?_, solves.isPressed last, fun i sort => ?_, fun i j k rest descends => ?_⟩
  rotate_right
  · obtain ⟨sort, count, less, same⟩ := orderly.apart i j k rest descends
    exact ⟨sort, count, less.trans_eq (congrFun (solves.chances _ last i) sort).symm, same⟩
  · exact (orderly.thick i).trans_eq (solves.radius _ last i).symm
  · refine le_of_le_of_eq ?_ ((solves.waits i sort).eq _ last).symm
    rw [solves.cell_start]
    exact add_nonneg (orderly.waited_nonneg i sort)
      (intervalIntegral.integral_nonneg length_nonneg fun _ _ =>
        model.events.hazard_nonneg _ _ _)

/-- **The biomass that a run sheds** in its first `n` events. -/
noncomputable def shedOver (stretch : ℕ → Stretch model.device (Fin model.names.signals)
    (Fin model.names.species) model.names.Chance (Mark model.names)) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, max ((stretch (j + 1)).start.biomass - (stretch j).stop.biomass) 0

/-- One event more sheds what it does. -/
theorem shedOver_succ (stretch : ℕ → Stretch model.device (Fin model.names.signals)
    (Fin model.names.species) model.names.Chance (Mark model.names)) (n : ℕ) :
    shedOver stretch (n + 1) = shedOver stretch n +
      max ((stretch (n + 1)).start.biomass - (stretch n).stop.biomass) 0 :=
  Finset.sum_range_succ _ _

/-- What is shed is not negative. -/
theorem shedOver_nonneg (stretch : ℕ → Stretch model.device (Fin model.names.signals)
    (Fin model.names.species) model.names.Chance (Mark model.names)) (n : ℕ) :
    0 ≤ shedOver stretch n :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- More events shed no less. -/
theorem shedOver_mono (stretch : ℕ → Stretch model.device (Fin model.names.signals)
    (Fin model.names.species) model.names.Chance (Mark model.names)) :
    Monotone (shedOver stretch) := fun _ _ le =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr le)
    fun _ _ _ => le_max_right _ _

/-- **Events do not pile up.** Let the random events of a run have rates of at most `Λ`, let the run
gain at most the biomass `G`, with what its cells shed, and let it last for at most the time `T`.
The run has at most as many events as the potential of its start, for waits of at most `U + Λ T` and
as many divisions and deaths as the biomass allows, and `P` more for each of the `S` particles that
it may shed, if no more than `P` can come of one. -/
theorem card_events_le (unwinds : model.unwinds) (r₀_pos : 0 < r₀)
    (round : ∀ m, r₀ ≤ ((model.strain m).radius : ℚ)) (endless : draws.IsEndless)
    (orderly : start.IsOrderly r₀) (run : model.coupled.IsJoined draws start N stretch)
    {watch : model.Watch} (shows : ∀ j ≤ N, ∀ i : (stretch j).stop.alive,
      watch.Shows (levelsOf (model.reading ((stretch j).posture (stretch j).length) i))
        (watch.trait (stretch j).stop.c ((stretch j).stop.cell i)))
    {G Λ T U V : ℝ} {D S P : ℕ}
    (gain : ∀ n ≤ N, ∑ j ∈ Finset.range n,
      ((stretch j).stop.biomass - (stretch j).start.biomass) + shedOver stretch n ≤ G)
    (few : shedOver stretch N ≤ S * (2 * Real.pi * r₀ ^ 3))
    (births : ∀ j < N, ∀ i : (stretch j).stop.alive,
      model.shedsNow ((stretch j).stop.cell i).mark.strain →
        ∀ sort, ∀ count < draws.most i sort (U + Λ * T),
          draws.ofBirth (mostLeft watch V T) (U + Λ * T) D
            (Name.shed i (Encodable.encode sort) count) ≤ P)
    (enough : 2 * (start.biomass + G) ≤ D * (2 * Real.pi * r₀ ^ 3)) (Λ_nonneg : 0 ≤ Λ)
    (U_nonneg : 0 ≤ U) (hazard_le : ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, ∀ i sort,
      model.hazard ((stretch j).posture t) i sort ≤ Λ)
    (passed_le : ∀ i sort, passed draws start i sort ≤ U) (V_nonneg : 0 ≤ V)
    (slow : ∀ j ≤ N, ∀ i v, |watch.trait (stretch j).stop.c ((stretch j).stop.cell i) v -
      watch.trait (stretch j).start.c ((stretch j).start.cell i) v| ≤ V * (stretch j).length)
    (short : ∑ j ∈ Finset.range (N + 1), (stretch j).length ≤ T) :
    N ≤ potential draws (fun _ => mostLeft watch V T) (mostLeft watch V T) (U + Λ * T) D start +
      S * P := by
  set R := mostLeft watch V T with R_eq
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
      (stretch n).start.t = start.t + ∑ j ∈ Finset.range n, (stretch j).length ∧
      ∃ left, AreLeft watch V start.t T (stretch n).start left ∧
      ∃ d E s : ℕ, d + E = D ∧ s * m ≤ shedOver stretch n ∧
        level (stretch n).start + d * m ≤ level start +
          2 * (∑ j ∈ Finset.range n, ((stretch j).stop.biomass - (stretch j).start.biomass) +
            shedOver stretch n) ∧
        n + potential draws left R (U + Λ * T) E (stretch n).start ≤
          potential draws (fun _ => R) R (U + Λ * T) D start + s * P := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [run.starts]
      let left (name : Name) : ℕ := if alive : name ∈ start.alive then
        mostSwitches watch V T + loosenings (start.cell ⟨name, alive⟩).mark else 0
      have left_eq (i : start.alive) : left i =
          mostSwitches watch V T + loosenings (start.cell i).mark := dite_eq_left i.2
      refine ⟨orderly, by simpa using passed_le, by simp, left, fun i => ?_, 0, D, 0, by simp,
        by simp [shedOver], by simp [shedOver], ?_⟩
      · rw [left_eq]
        exact hasLeft_most _ _ _ _ _ _ _
      · have : potential draws left R (U + Λ * T) D start ≤
            potential draws (fun _ => R) R (U + Λ * T) D start :=
          Finset.sum_le_sum fun i _ => Nat.add_le_add_right (Nat.add_le_add_left
            (Nat.add_le_add_right ((left_eq i).trans_le
              (Nat.add_le_add_left (loosenings_le _) _)) _) _) _
        omega
    | succ n ih =>
      intro n_lt
      have n_le := (Nat.lt_of_succ_le n_lt).le
      obtain ⟨before, waited, clock, left, areLeft, d, E, s, sum, particles, count, few'⟩ := ih n_le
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
      have few'' : n + potential draws left R (U + Λ * T) E (stretch n).stop ≤
          potential draws (fun _ => R) R (U + Λ * T) D start + s * P := by
        refine le_of_eq_of_le (congrArg (n + ·) ?_) few'
        refine Finset.sum_congr (s₁ := (Finset.univ : Finset (stretch n).start.alive)) rfl
          fun i _ => ?_
        change State.eventsWithin _
          (draws.remaining i _ ((stretch n).motion.cell (stretch n).length i).chances)
            (left i) + draws.afterEnd _ _ E i = _
        rw [solves.chances _ last i]
      have clock' : (stretch n).stop.t =
          start.t + ∑ j ∈ Finset.range (n + 1), (stretch j).length := by
        change (stretch n).start.t + (stretch n).length = _
        rw [clock, Finset.sum_range_succ, add_assoc]
      have areLeft' : AreLeft watch V start.t T (stretch n).stop left := fun i => by
        have mark_eq : ((stretch n).stop.cell i).mark = ((stretch n).start.cell i).mark :=
          solves.mark _ last i
        rw [mark_eq]
        exact (areLeft i).wait (le_add_of_nonneg_right length_nonneg) fun v =>
          (slow n n_le i v).trans_eq (by
            change _ = V * ((stretch n).start.t + (stretch n).length - (stretch n).start.t)
            ring)
      have count' : level (stretch n).stop + d * m ≤ level start +
          2 * (∑ j ∈ Finset.range (n + 1),
            ((stretch j).stop.biomass - (stretch j).start.biomass) + shedOver stretch n) := by
        have alive : (stretch n).stop.alive.card = (stretch n).start.alive.card := rfl
        rw [Finset.sum_range_succ]
        simp only [level, alive] at count ⊢
        linarith
      -- the event
      obtain ⟨i, next, start_eq⟩ := run.jumps n (Nat.lt_of_succ_le n_lt)
      have lengths_nonneg : 0 ≤ ∑ j ∈ Finset.range (n + 1), (stretch j).length :=
        Finset.sum_nonneg fun j j_mem => run.length_nonneg j
          ((Nat.lt_succ_iff.mp (Finset.mem_range.mp j_mem)).trans n_le)
      obtain ⟨orderly', passed', next_left, areLeft'', change⟩ := after_le unwinds r₀_pos round
        endless after next.1
        (add_nonneg U_nonneg (mul_nonneg Λ_nonneg lengths_nonneg))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (part (Nat.le_succ_of_le n_lt)) Λ_nonneg))
        waited' (shows n n_le i) V_nonneg (clock'.ge.trans' (le_add_of_nonneg_right lengths_nonneg))
        (clock'.trans_le (add_le_add le_rfl (part (Nat.le_succ_of_le n_lt)))) areLeft'
      have start_eq' : (stretch (n + 1)).start = model.events.after draws _ i := start_eq
      rw [← start_eq'] at orderly' passed' areLeft'' change
      rw [← R_eq] at change
      have clock'' : (stretch (n + 1)).start.t =
          start.t + ∑ j ∈ Finset.range (n + 1), (stretch j).length := by
        rw [← clock', start_eq']
        exact after_t _ _ _
      refine ⟨orderly', passed', clock'', next_left, areLeft'', ?_⟩
      have shed : shedOver stretch (n + 1) = shedOver stretch n +
          max ((stretch (n + 1)).start.biomass - (stretch n).stop.biomass) 0 :=
        shedOver_succ stretch n
      have more : shedOver stretch n ≤ shedOver stretch (n + 1) :=
        shedOver_mono stretch (Nat.le_succ n)
      rcases change with ⟨less, falls⟩ | ⟨same, _, falls⟩ |
        ⟨cells, heavier, sort, fewer, sheds, falls⟩
      · have count'' : level (stretch (n + 1)).start + (d + 1 : ℕ) * m ≤ level start +
            2 * (∑ j ∈ Finset.range (n + 1),
              ((stretch j).stop.biomass - (stretch j).start.biomass) +
                shedOver stretch (n + 1)) := by
          have less' : level (stretch (n + 1)).start + m ≤ level (stretch n).stop := less
          push_cast
          linarith
        -- a division or a death was left
        have fits : d + 1 ≤ D := by
          have nonneg := level_nonneg orderly'
          have cells : 0 ≤ m * start.alive.card := by positivity
          have gain := gain (n + 1) n_lt
          have : ((d + 1 : ℕ) : ℝ) * m ≤ D * m := by
            refine le_trans ?_ enough
            have level_eq : level start = 2 * start.biomass - m * start.alive.card := rfl
            linarith
          exact_mod_cast le_of_mul_le_mul_right this m_pos
        obtain ⟨E, rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
        have potential' : _ + 1 ≤ potential _ _ _ _ _ (stretch n).stop := falls E
        exact ⟨d + 1, E, s, by omega, particles.trans more, count'', by omega⟩
      · have same' : level (stretch (n + 1)).start = level (stretch n).stop := same
        have potential' : _ + 1 ≤ potential _ _ _ _ _ (stretch n).stop := falls E
        exact ⟨d, E, s, sum, particles.trans more, by rw [same']; linarith, by omega⟩
      · -- a particle is new
        have cells' : ((stretch (n + 1)).start.alive.card : ℝ) =
            (stretch n).stop.alive.card + 1 := by exact_mod_cast cells
        have heavier' : (stretch n).stop.biomass + m ≤ (stretch (n + 1)).start.biomass := heavier
        have added := le_max_left ((stretch (n + 1)).start.biomass - (stretch n).stop.biomass) 0
        have potential' : potential _ _ _ _ _ (stretch (n + 1)).start + 1 ≤
          potential _ _ _ _ _ (stretch n).stop + _ := falls E
        have birth := (draws.ofBirth_mono R (U + Λ * T) _
          (show E ≤ D by omega)).trans (births n (Nat.lt_of_succ_le n_lt) i sheds sort _ fewer)
        refine ⟨d, E, s + 1, sum, ?_, ?_, ?_⟩
        · push_cast
          linarith
        · simp only [level, cells'] at count' ⊢
          linarith
        · have : (s + 1) * P = s * P + P := by ring
          beta_reduce at birth
          omega
  obtain ⟨_, _, _, _, _, _, _, s, _, particles, _, few'⟩ := each N le_rfl
  have s_le : s ≤ S := by exact_mod_cast le_of_mul_le_mul_right (particles.trans few) m_pos
  have := Nat.mul_le_mul_right P s_le
  omega

end Runs

/-- **The starts of a sound model are orderly**, for the least of the radii of its strains. -/
theorem IsStart.isOrderly {state : model.State} (allowed : model.IsStart state)
    (thin : ∀ s, r₀ ≤ ((model.rangeOf s).leastRadius : ℝ)) : state.IsOrderly r₀ :=
  ⟨fun i => (thin _).trans (allowed.least_radius i),
    allowed.pressed, fun i _ => (congrFun (allowed.waited_eq i) _).ge,
    fun i j k rest descends => absurd descends (allowed.apart i j k rest)⟩

end Model

end MicroSimulator
