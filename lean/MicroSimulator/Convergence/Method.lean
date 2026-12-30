module

public import MicroSimulator.Convergence.Theorem /- IsCleanTo, exists_cap_of_validates -/

/-!
# A method for growing cells

The theorems on runs say what follows if there is a run. Here is a method, and it makes them. It is
for the cells of a document without signals and ports whose mechanics are off. Such cells grow, make
species, divide, die, change strain, react, and shed, and nothing pushes them.

Let `z` be the numbers of the cells, `f` their rates by the laws of the document, and `Δt` the
length of a step. A step of the method, `Model.run`, does two things in turn:

* each cell that is alive where the step begins takes the event that is due to it, if there is one,
  in the order of the names,
* and then all cells go on by `z + Δt f(z)`.

So a cell takes at most one event in a step, and a cell that is born in a step waits for the next.
No solve is needed, and nothing stops early.

**The method makes a run**, `Path.eventually_runs`. The steps between two events are a stretch of a
run without any error, `isSound_legOf`, once no species falls below zero, and near a clean history
none does, `eventually_affords`. Where several cells have an event in one step, each but the first
begins a stretch of no steps. A run asks that a cell go into its event for the one cause that the
history has, and that no event was missed. The first holds because near the history only this cause
is within reach, and the second because the method looks at all cells in every step.

**The method converges**, `everyGrowingModelIsComputed`. For every valid document of this kind and
almost all draws, the state at the time `T` approaches that of the model as `Δt` goes to zero. That
almost all histories are clean is the one thing asked for. The numbers are real numbers, so nothing
is said of rounding. As for all runs, a document whose cells all divide in time is taken with a cap
on the length to which growth takes a cell, `Model.within`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator

namespace Model

open Document

variable {model : Model} {limits : model.Limits} {start : model.State}

/-! ### Steps -/

/-- **The numbers of the cells after `n` steps** of length `Δt`, each of which goes on at the rates
that the cells have where it begins. -/
noncomputable def numbersAfter (start : model.State) (Δt : ℝ) : ℕ → Number start → ℝ
  | 0 => numbersOf start.cell
  | n + 1 => numbersAfter start Δt n +
      Δt • rateBy ((0, numbersAfter start Δt n) : Sensed start) 0

/-- One more step adds the rates, each for the length of the step. -/
theorem numbersAfter_succ (start : model.State) (Δt : ℝ) (n : ℕ) (j : Number start) :
    numbersAfter start Δt (n + 1) j =
      numbersAfter start Δt n j + Δt * rateBy (0, numbersAfter start Δt n) 0 j :=
  rfl

/-- **The cell with the numbers `z`**, whose amounts are the numbers themselves, whatever sign they
have. -/
noncomputable def cellWith (z : Number start → ℝ) (i : start.alive) : model.names.Cell :=
  { cellOf z i with q := fun s => z (i, .species s) / (rodOf z i).B }

/-- **The state after `n` steps** in which no event is taken. -/
noncomputable def stepped (start : model.State) (Δt : ℝ) (n : ℕ) : model.State where
  t := start.t + n * Δt
  alive := start.alive
  cell := cellWith (numbersAfter start Δt n)
  c := start.c

open Classical in
/-- **The cell with a name takes its event**, if one is due. -/
noncomputable def takeDue (draws : Draws model.names.Chance) (state : model.State) (name : Name) :
    model.State :=
  if IsDueTo draws state name then leave draws state name else state

/-- **The method**: `n` steps of length `Δt` from a state. In each step every cell that is alive
where it begins takes the event that is due to it, in the order of the names, and then all cells go
on for the step. -/
noncomputable def run (draws : Draws model.names.Chance) (Δt : ℝ) : ℕ → model.State → model.State
  | 0, state => state
  | n + 1, state => run draws Δt n (stepped (state.alive.sort.foldl (takeDue draws) state) Δt 1)

/-- What is sensed is so by the same cells after some steps, whose axes have length one. -/
theorem cellOf_stepped {Δt : ℝ} {n : ℕ} {z : Number start → ℝ} {i : start.alive}
    (unit : ‖axisOf z i‖ = 1) :
    cellOf (start := stepped start Δt n) z i = cellOf (start := start) z i := by
  have rod : rodOf (start := stepped start Δt n) z i = rodOf (start := start) z i := by
    unfold rodOf
    congr 1
    exact (ite_eq_left unit).trans (ite_eq_left unit).symm
  unfold cellOf
  rw [rod]
  rfl

/-- They read the same, but for the time, which no rule sees. -/
theorem readingOf_stepped {Δt : ℝ} {n : ℕ} {z : Number start → ℝ} {i : start.alive}
    (unit : ‖axisOf z i‖ = 1) :
    readingOf (start := stepped start Δt n) (0, z) i =
      { readingOf (start := start) (0, z) i with t := start.t + n * Δt } := by
  unfold readingOf
  simp only
  rw [cellOf_stepped unit]
  rfl

/-! ### Cells that nothing pushes -/

/-- Random events come at rates that are not negative. -/
theorem hazardOf_nonneg (s : Sensed start) (i : start.alive) (sort : model.names.Chance) :
    0 ≤ hazardOf s i sort := by
  cases sort with
  | tumble =>
    change 0 ≤ tumbleOf s i
    unfold tumbleOf
    split_ifs
    exacts [le_rfl, le_max_right _ _]
  | react strain j =>
    change 0 ≤ reactOf s i strain j
    unfold reactOf
    cases (model.strain strain).reactions j with
    | none => exact le_rfl
    | some reaction =>
      dsimp only [Option.elim]
      split_ifs
      exacts [le_max_right _ _, le_rfl]
  | meet target => exact Strain.meeting_nonneg _ _ _ _ i
  | shed m =>
    exact mul_nonneg (le_max_right _ _) (div_nonneg (Rod.B_pos _).le (Rod.B_pos _).le)
  | bind up =>
    change 0 ≤ bindOf s i up
    unfold bindOf
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (by exact_mod_cast model.environment.adhesion.bindingRate.2)
        (Contacts.touch_mem _ _ _ _).1) (Nat.cast_nonneg _)
  | unbind up =>
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (by exact_mod_cast model.environment.adhesion.unbindingRate.2) (Real.exp_pos _).le)

section Still

variable (still : model.mechanics.enabled = false)
include still

/-- Without mechanics a cell stays where it is, and nothing presses it. -/
theorem rateBy_of_still (s : Sensed start) (i : start.alive) :
    (∀ j, rateBy s 0 (i, .place j) = 0) ∧ (∀ j, rateBy s 0 (i, .axis j) = 0) ∧
      rateBy s 0 (i, .compression) = 0 := by
  have held : model.holds (start.cell i).mark = true := by simp [holds, still]
  refine ⟨fun j => ?_, fun j => ?_, ?_⟩
  · simp [rateBy, changeOf, driftOf, held]
  · simp [rateBy, changeOf, turnOf, held]
  · simp [rateBy, changeOf, pressOf, still]

variable (sound : model.isSound) {reach : ℝ} (inRange : InRange limits reach start) {Δt : ℝ}
  (Δt_nonneg : 0 ≤ Δt)
include sound inRange Δt_nonneg

/-- **What steps keep**: an axis has length one, nothing is pressed, no length is negative, and
neither is a wait. -/
theorem numbersAfter_keeps (n : ℕ) (i : start.alive) :
    axisOf (numbersAfter start Δt n) i = (start.cell i).rest.p ∧
      numbersAfter start Δt n (i, .compression) = 0 ∧
      0 ≤ numbersAfter start Δt n (i, .length) ∧
      ∀ sort, 0 ≤ numbersAfter start Δt n (i, .waited sort) := by
  induction n with
  | zero => exact ⟨rfl, inRange.unpressed still i, (start.cell i).pressed.l_nonneg,
      inRange.orderly.waited_nonneg i⟩
  | succ n before =>
    obtain ⟨axis, press, length, waits⟩ := before
    obtain ⟨-, turns, presses⟩ :=
      rateBy_of_still still ((0, numbersAfter start Δt n) : Sensed start) i
    refine ⟨?_, ?_, ?_, fun sort => ?_⟩
    · rw [← axis]
      ext j
      simp [axisOf, numbersAfter, turns j]
    · simp [numbersAfter, press, presses]
    · refine add_nonneg length (mul_nonneg Δt_nonneg ?_)
      change 0 ≤ growthOf _ i * (cellOf _ i).rest.L - pressOf _ i
      rw [show pressOf (numbersAfter start Δt n) i = 0 by simp [pressOf, still], sub_zero]
      refine mul_nonneg (growthOf_nonneg sound inRange _ i) ?_
      exact (Rod.L_pos _).le
    · refine add_nonneg (waits sort) (mul_nonneg Δt_nonneg ?_)
      exact hazardOf_nonneg _ i sort

/-- **The cells of a step have its numbers.** -/
theorem numbersOf_cellWith (n : ℕ) :
    numbersOf (cellWith (numbersAfter start Δt n)) = numbersAfter start Δt n := by
  funext ⟨i, number⟩
  obtain ⟨axis, press, length, -⟩ := numbersAfter_keeps still sound inRange Δt_nonneg n i
  have unit : ‖axisOf (numbersAfter start Δt n) i‖ = 1 := axis ▸ (start.cell i).rest.unit_p
  cases number with
  | place | waited => rfl
  | axis j => exact congrFun (congrArg WithLp.ofLp (ite_eq_left unit)) j
  | length => exact (pressed_cellOf_l _ i).trans (max_eq_left length)
  | compression =>
    rw [press]
    change compressionOf _ i = 0
    simp [compressionOf, still]
  | species q => exact div_mul_cancel₀ _ (rodOf _ i).B_pos.ne'

omit sound inRange Δt_nonneg in
/-- **The rates after some steps are those of the same numbers before them.** -/
theorem rateBy_stepped {n : ℕ} {z : Number start → ℝ} (unit : ∀ i, ‖axisOf z i‖ = 1) :
    (rateBy (start := stepped start Δt n) (0, z) 0 : Number start → ℝ) =
      rateBy (start := start) (0, z) 0 := by
  funext ⟨i, number⟩
  obtain ⟨place, axis, press⟩ := rateBy_of_still still ((0, z) : Sensed start) i
  obtain ⟨place', axis', press'⟩ :=
    rateBy_of_still (start := stepped start Δt n) still (0, z) i
  have reading := readingOf_stepped (Δt := Δt) (n := n) (unit i)
  have cell := cellOf_stepped (Δt := Δt) (n := n) (unit i)
  have growth : growthOf (start := stepped start Δt n) (0, z) i =
      growthOf (start := start) (0, z) i := by
    unfold growthOf
    rw [reading]
    rfl
  have none : pressOf (start := stepped start Δt n) z i = pressOf (start := start) z i := by
    simp [pressOf, still]
  cases number with
  | place j => exact (place' j).trans (place j).symm
  | axis j => exact (axis' j).trans (axis j).symm
  | compression => exact press'.trans press.symm
  | length =>
    change growthOf (start := stepped start Δt n) (0, z) i *
      (cellOf (start := stepped start Δt n) z i).rest.L - pressOf (start := stepped start Δt n) z i
        = _
    rw [growth, cell, none]
    rfl
  | species q =>
    change rateOf (start := stepped start Δt n) (0, z) i _ *
      (cellOf (start := stepped start Δt n) z i).rest.B = _
    unfold rateOf
    dsimp only
    rw [growth, cell, reading]
    rfl
  | waited sort =>
    change hazardOf (start := stepped start Δt n) (0, z) i sort = hazardOf (start := start) _ i sort
    cases sort with
    | tumble =>
      change tumbleOf (start := stepped start Δt n) (0, z) i = tumbleOf (start := start) _ i
      unfold tumbleOf
      rw [reading]
      rfl
    | react strain j =>
      change reactOf (start := stepped start Δt n) (0, z) i strain j =
        reactOf (start := start) _ i strain j
      unfold reactOf
      rw [reading]
      rfl
    | meet target => rfl
    | shed m =>
      change shedOf (start := stepped start Δt n) (0, z) i m = shedOf (start := start) _ i m
      unfold shedOf
      dsimp only
      rw [reading, cell]
      rfl
    | bind up => rfl
    | unbind up => rfl

/-- **To go on from a step is to take one more.** -/
theorem stepped_stepped (n : ℕ) :
    stepped (stepped start Δt n) Δt 1 = stepped start Δt (n + 1) := by
  have unit (n : ℕ) (i : start.alive) : ‖axisOf (numbersAfter start Δt n) i‖ = 1 :=
    (numbersAfter_keeps still sound inRange Δt_nonneg n i).1 ▸ (start.cell i).rest.unit_p
  have same := numbersOf_cellWith still sound inRange Δt_nonneg n
  have numbers : (numbersAfter (stepped start Δt n) Δt 1 : Number start → ℝ) =
      numbersAfter start Δt (n + 1) := by
    funext j
    have first : (numbersAfter (stepped start Δt n) Δt 0 : Number start → ℝ) =
        numbersAfter start Δt n := same
    refine (numbersAfter_succ (stepped start Δt n) Δt 0 j).trans ?_
    rw [first]
    exact congrArg (fun rate => numbersAfter start Δt n j + Δt * rate)
      (congrFun (rateBy_stepped still (unit n)) j)
  have clock : start.t + n * Δt + (1 : ℕ) * Δt = start.t + (n + 1 : ℕ) * Δt := by
    push_cast
    ring
  have cells : (cellWith (start := stepped start Δt n) (numbersAfter (stepped start Δt n) Δt 1) :
      start.alive → model.names.Cell) = cellWith (numbersAfter start Δt (n + 1)) := by
    funext i
    rw [numbers]
    unfold cellWith
    rw [cellOf_stepped (unit (n + 1) i)]
    have rod := congrArg Cell.rest (cellOf_stepped (Δt := Δt) (n := n) (unit (n + 1) i))
    change rodOf (start := stepped start Δt n) _ i = rodOf (start := start) _ i at rod
    rw [rod]
    rfl
  exact congrArg₂ (fun t cell => (⟨t, start.alive, cell, start.c⟩ : model.State)) clock cells

end Still

/-! ### From one event to the next -/

/-- Steps from a state that has names left to look at, `names`: the method in the middle of its
first step. -/
noncomputable def runFrom (draws : Draws model.names.Chance) (Δt : ℝ) (names : List Name) :
    ℕ → model.State → model.State
  | 0, state => state
  | n + 1, state => run draws Δt n (stepped (names.foldl (takeDue draws) state) Δt 1)

/-- The method begins with all names left. -/
theorem run_eq_runFrom (draws : Draws model.names.Chance) (Δt : ℝ) (n : ℕ) (state : model.State) :
    run draws Δt n state = runFrom draws Δt state.alive.sort n state := by
  cases n <;> rfl

/-- **The names are gone through up to the first that is due.** -/
theorem foldl_takeDue (draws : Draws model.names.Chance) (names : List Name)
    (state : model.State) :
    ((∀ name ∈ names, ¬ IsDueTo draws state name) ∧
      names.foldl (takeDue draws) state = state) ∨
    ∃ (name : Name) (rest : List Name), IsDueTo draws state name ∧
      names.foldl (takeDue draws) state = rest.foldl (takeDue draws) (leave draws state name) := by
  induction names with
  | nil => exact .inl ⟨by simp, rfl⟩
  | cons name rest before =>
    by_cases due : IsDueTo draws state name
    · exact .inr ⟨name, rest, due, by simp [takeDue, due]⟩
    · rcases before with ⟨none, same⟩ | ⟨other, rest', due', same⟩
      · exact .inl ⟨by simpa [due] using none, by simpa [takeDue, due] using same⟩
      · exact .inr ⟨other, rest', due', by simpa [takeDue, due] using same⟩

/-- **The method goes on in steps until an event is due** where one begins, and takes it. If none is
before the end, it is the steps alone. -/
theorem runFrom_stepped (still : model.mechanics.enabled = false) (sound : model.isSound)
    {reach : ℝ} (inRange : InRange limits reach start) {Δt : ℝ} (Δt_nonneg : 0 ≤ Δt)
    (draws : Draws model.names.Chance) (K j : ℕ) (names : List Name) :
    ∃ m ≥ j, m ≤ j + K ∧
      (∀ n, j < n → n < m → ∀ name, ¬ IsDueTo draws (stepped start Δt n) name) ∧
      (j < m → ∀ name ∈ names, ¬ IsDueTo draws (stepped start Δt j) name) ∧
      ((m = j + K ∧ runFrom draws Δt names K (stepped start Δt j) = stepped start Δt m) ∨
        (m < j + K ∧ ∃ (name : Name) (rest : List Name),
          IsDueTo draws (stepped start Δt m) name ∧
          runFrom draws Δt names K (stepped start Δt j) =
            runFrom draws Δt rest (j + K - m) (leave draws (stepped start Δt m) name))) := by
  induction K generalizing j names with
  | zero => exact ⟨j, le_rfl, le_rfl, by omega, by omega, .inl ⟨rfl, rfl⟩⟩
  | succ K before =>
    rcases foldl_takeDue draws names (stepped start Δt j) with
      ⟨none, same⟩ | ⟨name, rest, due, same⟩
    · obtain ⟨m, m_ge, m_le, quiet, first, ends⟩ :=
        before (j + 1) (stepped start Δt (j + 1)).alive.sort
      have on : runFrom draws Δt names (K + 1) (stepped start Δt j) =
          runFrom draws Δt (stepped start Δt (j + 1)).alive.sort K (stepped start Δt (j + 1)) := by
        rw [← run_eq_runFrom, ← stepped_stepped still sound inRange Δt_nonneg j]
        exact congrArg (fun state => run draws Δt K (stepped state Δt 1)) same
      refine ⟨m, by omega, by omega, fun n n_gt n_lt name due => ?_, fun _ => none, ?_⟩
      · rcases (Nat.succ_le_of_lt n_gt).eq_or_lt with rfl | later
        · exact first n_lt name ((Finset.mem_sort _).mpr due.mem) due
        · exact quiet n later n_lt name due
      · rw [on]
        rcases ends with ⟨m_eq, ends⟩ | ⟨m_lt, name, rest, due, ends⟩
        · exact .inl ⟨by omega, ends⟩
        · refine .inr ⟨by omega, name, rest, due, ends.trans ?_⟩
          rw [show j + 1 + K - m = j + (K + 1) - m by omega]
    · refine ⟨j, le_rfl, by omega, by omega, by omega, .inr ⟨by omega, name, rest, due, ?_⟩⟩
      rw [show j + (K + 1) - j = K + 1 by omega]
      exact congrArg (fun state => run draws Δt K (stepped state Δt 1)) same

/-! ### The stretches of the method -/

/-- **What `n` steps are as a stretch of a run.** On the grid of the moment there is nothing. -/
noncomputable def legOf (lone : model.isLone) (now : Moment model) (n : ℕ) : Leg model where
  first := now
  record :=
    { N := n
      held := 0
      p := 0
      fed := 0
      took := 0
      drag := 0
      push := 0
      U := 0
      Q := 0
      Z := numbersAfter now.state now.Δt
      hear := 0
      w := 0
      was := 0
      v := 0
      m := 0
      lam := 0
      c := fun _ => now.c
      φ := 0
      grid := fun _ k => (isEmpty_of_isLone lone).elim k
      D := 0
      ℓ := 0
      b := fun _ => now.b
      over := 0 }
  cell := cellWith (numbersAfter now.state now.Δt n)

/-- It ends in the state after the steps. -/
theorem last_legOf (lone : model.isLone) (now : Moment model) (n : ℕ) :
    (legOf lone now n).last = { now with state := stepped now.state now.Δt n } :=
  rfl

/-- What loses at most half of itself is not negative. -/
private theorem add_nonneg_of_half {z e : ℝ} (some : 0 ≤ z) (half : -e ≤ z / 2) : 0 ≤ z + e := by
  linarith

/-- **Steps are a stretch of a run**, of any size and for any bounds on what they do not use, if
there is no less than nothing of a species where one begins. -/
theorem isSound_legOf (still : model.mechanics.enabled = false) (sound : model.isSound)
    (lone : model.isLone) {now : Moment model} (within : now.state ∈ statesInRange limits)
    (Δt_pos : 0 < now.Δt) (Δt_le : now.Δt ≤ now.d) {n : ℕ}
    (some : ∀ m < n, ∀ i q, 0 ≤ numbersAfter now.state now.Δt m (i, .species q)) (lag : ℕ)
    (H G R α D₁ : ℝ) :
    (legOf lone now n).IsSound limits lag H G R α D₁ := by
  obtain ⟨reach, inRange⟩ := within
  have none := isEmpty_of_isLone lone
  have d_nonneg : 0 ≤ now.d := Δt_pos.le.trans Δt_le
  have keeps := numbersAfter_keeps still sound inRange Δt_pos.le
  have numbers := numbersOf_cellWith still sound inRange Δt_pos.le n
  have still_there {E : Type} [SeminormedAddCommGroup E] (x : E) : ‖x - x‖ ≤ now.d := by
    rwa [sub_self, norm_zero]
  have press (i : now.state.alive) :
      compressionOf (numbersAfter now.state now.Δt n) i = 0 := by simp [compressionOf, still]
  exact {
    run := {
      alone := fun _ => {
        Δt_pos := Δt_pos
        Δt_le := Δt_le
        begins := still_there (numbersOf now.state.cell : Number now.state → ℝ)
        moves := fun m _ => by
          unfold IsAdvanced
          rw [dite_eq_right (by simp [still])]
          have same : numbersAfter now.state now.Δt (m + 1) - numbersAfter now.state now.Δt m -
              now.Δt • rateBy ((0, numbersAfter now.state now.Δt m) : Sensed now.state) 0 = 0 := by
            simp [numbersAfter]
          exact (norm_eq_zero.mpr same).trans_le (mul_nonneg Δt_pos.le d_nonneg) }
      among := fun crowd => absurd lone crowd }
    begins := fun k => none.elim k
    ends := (congrArg (fun z => ‖z - numbersAfter now.state now.Δt n‖) numbers).trans_le
      (still_there _)
    r_eq := fun _ => rfl
    mark_eq := fun _ => rfl
    chances_eq := fun _ => rfl
    pressed := fun i => isPressed_cellOf _ i
    unpressed := fun _ i => press i
    waited_nonneg := fun i => (keeps n i).2.2.2
    stock := {
      begins := fun i q => mul_nonneg (inRange.species_nonneg i q) (Rod.B_pos _).le
      leaves := fun m m_lt i q => ⟨(0, numbersAfter now.state now.Δt m),
        still_there ((0, numbersAfter now.state now.Δt m) : Sensed now.state), rfl,
          add_nonneg_of_half (some m m_lt i q)⟩ }
    stocked := fun i s some => div_nonneg some (Rod.B_pos _).le }

/-- **A cell is as far past a cause after some steps as the stretch has it**, where no amount is
negative. -/
theorem excessOf_stepped {Δt : ℝ} {n : ℕ}
    (unit : ∀ i, ‖axisOf (numbersAfter start Δt n) i‖ = 1)
    (some : ∀ i q, 0 ≤ numbersAfter start Δt n (i, .species q))
    (lone : model.isLone) (draws : Draws model.names.Chance) (i : start.alive)
    (cause : model.Condition ⊕ model.names.Chance) :
    excessOf draws (stepped start Δt n) i cause =
      excessAt draws ((0, numbersAfter start Δt n) : Sensed start) i cause := by
  have none := isEmpty_of_isLone lone
  have cell (j : start.alive) :
      (stepped start Δt n).cell j = cellOf (numbersAfter start Δt n) j := by
    have amounts : (fun q => numbersAfter start Δt n (j, .species q) /
        (rodOf (numbersAfter start Δt n) j).B) = (cellOf (numbersAfter start Δt n) j).q :=
      funext fun q => congrArg (· / _) (max_eq_left (some j q)).symm
    change cellWith (numbersAfter start Δt n) j = _
    unfold cellWith
    rw [amounts]
  cases cause with
  | inr sort => exact dite_eq_left i.2
  | inl kind =>
    refine (marginOf_eq (state := stepped start Δt n) i kind).trans ?_
    have rod (j : start.alive) : ((settled (stepped start Δt n)).rod j).place =
        placeOf (numbersAfter start Δt n) j :=
      (congrArg (fun cell : model.names.Cell => cell.pressed.place) (cell j)).trans
        (place_cellOf _ j (unit j))
    have reading : model.reading (settled (stepped start Δt n)) i =
        { readingOf (start := start) (0, numbersAfter start Δt n) i with
          t := start.t + n * Δt } := by
      unfold reading readingOf
      congr 1
      · exact funext fun k => none.elim k
      · exact cell i
    have condition_eq (condition : Option (Rule model.names)) :
        (strainAt i).marginOf (model.reading (settled (stepped start Δt n)) i) condition =
          conditionOf ((0, numbersAfter start Δt n) : Sensed start) i condition := by
      unfold conditionOf
      rw [reading]
      rfl
    have length := congrArg (fun cell : model.names.Cell => cell.pressed.l) (cell i)
    cases kind with
    | joint =>
      exact congrArg (fun x : start.alive → RodPlace ℝ³ =>
        model.contacts.past (fun j => (start.cell j).mark.who) x i) (funext rod)
    | detach up => exact congrArg (model.slipping (start.cell i).mark · up) (rod i)
    | divisionLength =>
      exact congrArg (fun l : ℝ => (strainAt i).divisionLength.elim (-1) fun _ =>
        min (l - (start.cell i).mark.divisionLength) (l - 2 * (start.cell i).rest.r)) length
    | divisionCondition =>
      exact congrArg₂ (fun margin l : ℝ => min margin (l - 2 * (start.cell i).rest.r))
        (condition_eq _) length
    | death => exact condition_eq _
    | change k => exact condition_eq _

/-! ### The method makes runs -/

/-- After no steps a state in range is as it was. -/
theorem stepped_zero {reach : ℝ} (inRange : InRange limits reach start) (Δt : ℝ) :
    stepped start Δt 0 = start := by
  have cells : (cellWith (numbersOf start.cell) : start.alive → model.names.Cell) =
      start.cell := by
    funext i
    have amounts : (fun q => numbersOf start.cell (i, .species q) /
        (rodOf (numbersOf start.cell) i).B) = (cellOf (numbersOf start.cell) i).q :=
      funext fun q => congrArg (· / _) (max_eq_left
        (mul_nonneg (inRange.species_nonneg i q) (Rod.B_pos _).le)).symm
    unfold cellWith
    rw [amounts]
    exact cellOf_numbersOf (inRange.orderly.pressed i) (fun none => inRange.unpressed none i)
      rfl rfl rfl (inRange.species_nonneg i)
  have clock : start.t + (0 : ℕ) * Δt = start.t := by simp
  exact congrArg₂ (fun t cell => (⟨t, start.alive, cell, start.c⟩ : model.State)) clock cells

section Runs

variable (sound : model.isSound) (covered : model.isCovered) (lone : model.isLone)
  (still : model.mechanics.enabled = false)
include sound covered lone still

/-- **Short steps from near moments use up no species**, for as long as is asked. -/
theorem eventually_affords (inRange : ∃ reach, InRange limits reach start) {T : ℝ}
    (T_pos : 0 < T) :
    ∀ᶠ now in Moment.near limits start, 0 < now.Δt → now.Δt ≤ now.d → ∀ n : ℕ,
      n * now.Δt ≤ T → ∀ i q, 0 ≤ numbersAfter now.state now.Δt n (i, .species q) := by
  obtain ⟨reach, inRange⟩ := inRange
  obtain ⟨R₀, _, keeps⟩ := exists_keeps_stock sound covered inRange T_pos
    (isSolution_solutionOf sound covered inRange T_pos.le) (lag := 1) (H := 1) (G := 0) (α := 1)
      (D₁ := 0) one_pos one_pos (inRange.mono (by linarith))
  filter_upwards [keeps (P := fun _ => True) (.of_forall fun _ => trivial) 1 one_pos,
    Moment.eventually_inRange] with now near within Δt_pos Δt_le n
  obtain ⟨alike, same, -, -, -, near⟩ := near
  rcases now with ⟨g, o, behind, d, Δt, state, c, b⟩
  dsimp only at same
  subst same
  induction n using Nat.strong_induction_on with
  | _ n before =>
    intro lasts
    have sounds := isSound_legOf still sound lone (now := ⟨g, o, behind, d, Δt, alike.state, c, b⟩)
      within Δt_pos Δt_le (n := n) (fun m m_lt => before m m_lt
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m_lt.le) Δt_pos.le).trans lasts))
          1 1 0 R₀ 1 0
    exact (near R₀ le_rfl _ sounds.run sounds.begins lasts).2.2 sounds.stock

/-- **The method makes a run** from every near moment, if the history is clean. It may be in the
middle of a step, with the names `names` left to look at. -/
theorem Path.eventually_runs {draws : Draws model.names.Chance} {T : ℝ} {n : ℕ}
    {stop : model.State} (inRange : ∃ reach, InRange limits reach start)
    (path : Path draws T True start n stop) :
    ∀ᶠ now in Moment.near limits start, 0 < now.Δt → now.Δt ≤ now.d →
      ∀ (K : ℕ) (names : List Name), |now.state.t + K * now.Δt - T| ≤ now.d →
        ∃ legs, ∀ (lag : ℕ) (H G R α D₁ : ℝ), Runs limits draws lag H R α D₁ T G now legs
          { now with state := runFrom draws now.Δt names K now.state } := by
  -- what the steps up to the first event are, whether or not there is one
  have opening {start : model.State} (inRange : ∃ reach, InRange limits reach start)
      (later : start.t ≤ T) :
      ∀ᶠ now in Moment.near limits start, 0 < now.Δt → now.Δt ≤ now.d →
        ∀ (K : ℕ) (names : List Name), |now.state.t + K * now.Δt - T| ≤ now.d →
          ∃ m ≤ K, (∀ (lag : ℕ) (H G R α D₁ : ℝ),
              (legOf lone now m).IsSound limits lag H G R α D₁) ∧
            (legOf lone now m).IsQuiet draws ∧
            (∀ (i : now.state.alive) cause, excessOf draws (stepped now.state now.Δt m) i cause =
              (legOf lone now m).excess draws m i cause) ∧
            ((m = K ∧ runFrom draws now.Δt names K now.state = stepped now.state now.Δt m) ∨
              (m < K ∧ ∃ (name : Name) (rest : List Name),
                IsDueTo draws (stepped now.state now.Δt m) name ∧
                  runFrom draws now.Δt names K now.state = runFrom draws now.Δt rest (K - m)
                    (leave draws (stepped now.state now.Δt m) name))) := by
    have close := inRange
    obtain ⟨_, close⟩ := close
    filter_upwards [eventually_affords sound covered lone still inRange
      (T := T - start.t + 2) (by linarith), Moment.eventually_inRange,
      Moment.eventually_d_lt one_pos, Moment.eventually_clock close one_pos]
      with now affords within ⟨_, d_lt⟩ clock Δt_pos Δt_le K names ends
    obtain ⟨reach, within'⟩ := within
    obtain ⟨m, -, m_le, quiet, -, ends'⟩ := runFrom_stepped still sound within' Δt_pos.le draws K 0
      names
    rw [zero_add] at m_le ends'
    rw [stepped_zero within'] at ends'
    have lasts {k : ℕ} (k_le : k ≤ m) : k * now.Δt ≤ T - start.t + 2 := by
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (k_le.trans m_le)) Δt_pos.le
      linarith [(abs_le.mp ends).2, (abs_lt.mp clock).1]
    have same {k : ℕ} (k_le : k ≤ m) (i : now.state.alive)
        (cause : model.Condition ⊕ model.names.Chance) :=
      excessOf_stepped (start := now.state) (Δt := now.Δt) (n := k)
        (fun i => (numbersAfter_keeps still sound within' Δt_pos.le k i).1 ▸
          (now.state.cell i).rest.unit_p) (affords Δt_pos Δt_le k (lasts k_le)) lone draws i cause
    refine ⟨m, m_le, isSound_legOf still sound lone ⟨reach, within'⟩ Δt_pos Δt_le
      fun k k_lt => affords Δt_pos Δt_le k (lasts k_lt.le), ?_, same le_rfl, ends'⟩
    intro k k_pos k_le before i cause
    have k_lt : k < m := by
      by_contra! more
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr more) Δt_pos.le
      change k * now.Δt + now.d < m * now.Δt at before
      linarith
    have none := not_le.mp fun past => quiet k k_pos k_lt i ⟨cause, past⟩
    rw [same k_le i cause] at none
    exact none.trans (Δt_pos.trans_le Δt_le)
  induction n generalizing start with
  | zero =>
    cases path with
    | rest later quiet =>
    obtain ⟨R₀, _, near⟩ := Leg.exists_rest_near sound covered (H := 1) (α := 1) one_pos one_pos
      inRange later quiet (lag := 1) (G := 0) (D₁ := 0)
    filter_upwards [near R₀ le_rfl univ univ_mem, opening inRange later]
      with now near opening Δt_pos Δt_le K names ends
    obtain ⟨m, m_le, sounds, quiet, same, parts⟩ := opening Δt_pos Δt_le K names ends
    rcases parts with ⟨rfl, final⟩ | ⟨-, name, _, due, -⟩
    · refine ⟨[legOf lone now m], fun lag H G R α D₁ => ?_⟩
      rw [final]
      exact .rest (leg := legOf lone now m) (sounds ..) quiet ends
    · exfalso
      have early : (legOf lone now m).last.state.t ≤ T + now.d := by
        have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr m_le) Δt_pos.le
        change now.state.t + m * now.Δt ≤ _
        linarith [(abs_le.mp ends).2]
      have none := (near (legOf lone now m) rfl (sounds ..) early).1
      obtain ⟨cause, past⟩ := id due
      have := none ⟨name, due.mem⟩ cause
      rw [same ⟨name, due.mem⟩ cause] at past
      have d_pos : 0 < now.d := Δt_pos.trans_le Δt_le
      exact absurd (past.trans_lt this) (not_lt.mpr (neg_nonpos.mpr d_pos.le))
  | succ n step =>
    cases path with
    | @event _ _ t name _ t_nonneg quiet due _ passes after =>
    obtain ⟨passes, before⟩ := passes trivial
    have here : Passes draws (advance start t) := (passes _ .none).1
    have within : ∃ reach, InRange limits reach (advance start t) := by
      obtain ⟨_, inRange⟩ := inRange
      exact inRange.advance sound covered t_nonneg
    have whole := Path.now sound covered within due ⟨passes, before⟩ after
    obtain ⟨R₀, _, first⟩ := Leg.exists_first_near sound covered (H := 1) (α := 1) one_pos one_pos
      inRange t_nonneg quiet due here before (lag := 1) (G := 0) (D₁ := 0)
    -- the method goes on from near what the event leaves, whichever cell comes first
    have good : ∀ᶠ now in Moment.near limits (advance start t),
        ∀ (i : (advance start t).alive) (cause : model.Condition ⊕ model.names.Chance),
          0 ≤ excessOf draws (advance start t) i cause → ∀ here : ↑i ∈ now.state.alive,
            (∀ kind : model.Condition, cause = .inl kind → kind.Divides →
              2 * (now.state.cell ⟨i, here⟩).rest.r ≤ (now.state.cell ⟨i, here⟩).pressed.l) →
              0 < now.Δt → now.Δt ≤ now.d → ∀ (K : ℕ) (names : List Name),
                |(now.leaving draws ⟨i, here⟩ cause).state.t + K * now.Δt - T| ≤ now.d →
                  ∃ legs, ∀ (lag : ℕ) (H G R α D₁ : ℝ), Runs limits draws lag H R α D₁ T G
                    (now.leaving draws ⟨i, here⟩ cause) legs
                      { now with state := (runFrom draws now.Δt names K
                          (now.leaving draws ⟨i, here⟩ cause).state) } := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun cause => ?_
      by_cases past : 0 ≤ excessOf draws (advance start t) i cause
      · have due : IsDueTo draws (advance start t) i := ⟨cause, past⟩
        obtain ⟨cause', one, decided, _⟩ := here i due
        obtain rfl := one cause past
        have only (other) (different : other ≠ cause) :
            excessOf draws (advance start t) i other < 0 :=
          not_le.mp fun past => different (one other past)
        obtain ⟨k, same, rest⟩ := whole.of_due sound covered within due
        obtain rfl : n = k := Nat.succ.inj same
        obtain ⟨_, within⟩ := within
        have near := step (within.leave due) rest
        rw [leave_eq_leaveFor draws past only] at near
        exact (Moment.eventually_leaving draws within i (decided i rfl) past only near).mono
          fun now into _ here room => into here room
      · exact .of_forall fun _ now => absurd now past
    filter_upwards [first R₀ le_rfl _ good, opening inRange (by linarith)]
      with now first opening Δt_pos Δt_le K names ends
    obtain ⟨alive, first⟩ := first
    obtain ⟨m, m_le, sounds, quiet, same, parts⟩ := opening Δt_pos Δt_le K names ends
    obtain ⟨more, first⟩ := first (legOf lone now m) rfl (sounds ..) quiet
    rcases parts with ⟨rfl, -⟩ | ⟨m_lt, name, rest, due, final⟩
    · exact absurd ends more
    let i : now.state.alive := ⟨name, due.mem⟩
    obtain ⟨cause, past⟩ := id due
    have d_pos : 0 < now.d := Δt_pos.trans_le Δt_le
    have reached (cause : model.Condition ⊕ model.names.Chance)
        (past : 0 ≤ excessOf draws (stepped now.state now.Δt m) name cause) :
        -now.d ≤ (legOf lone now m).excess draws m i cause := by
      rw [← same i cause]
      linarith
    obtain ⟨near, there, -⟩ := first i cause (reached cause past)
    -- the cell is due for one cause alone, as it is in the history
    have only (other) (different : other ≠ cause) :
        excessOf draws (stepped now.state now.Δt m) name other < 0 := by
      by_contra! past'
      obtain ⟨cause', one, -⟩ := here name ⟨cause, there⟩
      exact different ((one other (first i other (reached other past')).2.1).trans
        (one cause there).symm)
    have room (kind : model.Condition) (same : cause = .inl kind) (divides : kind.Divides) :
        2 * ((stepped now.state now.Δt m).cell i).rest.r ≤
          ((stepped now.state now.Δt m).cell i).pressed.l :=
      room_of_margin (state := stepped now.state now.Δt m) (i := i) divides
        (by subst same; exact past)
    have left : leave draws (stepped now.state now.Δt m) name =
        leaveFor draws (stepped now.state now.Δt m) i cause :=
      leave_eq_leaveFor (state := stepped now.state now.Δt m) (i := i) draws past only
    have clock : (leaveFor draws (stepped now.state now.Δt m) i cause).t =
        now.state.t + m * now.Δt :=
      t_leaveFor draws (stepped now.state now.Δt m) i cause
    have remains : now.state.t + m * now.Δt + (K - m : ℕ) * now.Δt =
        now.state.t + K * now.Δt := by
      rw [Nat.cast_sub m_le]
      ring
    obtain ⟨legs, runs⟩ := near ⟨i, alive ▸ i.2⟩ cause there i.2 room Δt_pos Δt_le (K - m) rest (by
      change |(leaveFor draws (stepped now.state now.Δt m) i cause).t +
        (K - m : ℕ) * now.Δt - T| ≤ now.d
      rwa [clock, remains])
    refine ⟨legOf lone now m :: legs, fun lag H G R α D₁ => ?_⟩
    rw [final, left]
    refine .event (leg := legOf lone now m) (sounds ..) quiet i cause (reached cause past) room ?_
      fun G' _ _ => runs lag H G' R α D₁
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr m_le) Δt_pos.le
    change now.state.t + m * now.Δt ≤ T + now.d
    linarith [(abs_le.mp ends).2]

omit sound covered lone still in
/-- **The method approaches the states `outcome`** at the time `T` from `start`: for almost all
draws, the state after as many steps of the length `Δt` as it takes to reach `T` does so, as `Δt`
goes to zero. -/
def StepsApproach (model : Model) (start : model.State) (T : ℝ)
    (outcome : Draws model.names.Chance → model.State) : Prop :=
  ∀ᵐ draws ∂Draws.law,
    Tendsto (fun Δt => run draws Δt ⌈(T - start.t) / Δt⌉₊ start) (𝓝[>] 0) (𝓝 (outcome draws))

/-- **The method converges to the model.** For almost all draws, the state in which steps of the
length `Δt` end at the time `T` approaches the one that the model reaches, as the steps become
short. Almost all histories have to be clean. Nothing is asked of the method. -/
theorem stepsApproach {T : ℝ} (inRange : ∃ reach, InRange limits reach start)
    {outcome : Draws model.names.Chance → model.State}
    (clean : ∀ᵐ draws ∂Draws.law, ∃ n, Path draws T True start n (outcome draws)) :
    model.StepsApproach start T outcome := by
  have none := isEmpty_of_isLone lone
  filter_upwards [clean] with draws ⟨n, path⟩
  intro U U_mem
  obtain ⟨_, near⟩ := Runs.eventually_near sound covered (H := 1) (α := 1) one_pos one_pos
    (lag := 1) (D₁ := 0) inRange path 0
  obtain ⟨R, near⟩ := near.exists
  have inside : {now : Moment model | now.state ∈ U} ∈ Moment.near limits (outcome draws) := by
    have states : Tendsto (fun now : Moment model => { now.state with c := (outcome draws).c })
        (Moment.near limits (outcome draws)) (𝓝[statesInRange limits] (outcome draws)) :=
      tendsto_comap.mono_left (inf_le_right.trans inf_le_left)
    filter_upwards [states (mem_nhdsWithin_of_mem_nhds U_mem)] with now into
    have same : { now.state with c := (outcome draws).c } = now.state :=
      congrArg (fun c => (⟨now.state.t, now.state.alive, now.state.cell, c⟩ : model.State))
        (funext fun k => none.elim k)
    rwa [mem_preimage, same] at into
  obtain ⟨δ, δ_pos, holds⟩ := Moment.exists_of_near inRange
    ((near _ inside).and (path.eventually_runs sound covered lone still inRange))
  refine mem_map.mpr ?_
  filter_upwards [Ioo_mem_nhdsGT δ_pos] with Δt ⟨Δt_pos, Δt_lt⟩
  -- a grid without sites, since nothing is solved on it
  let g : FluidGrid ℝ := ⟨⟨0, 0, 0⟩, 0, fun _ => false, fun _ => false⟩
  let now : Moment model := ⟨g, 0, fun _ _ => .wall, Δt, Δt, start, 0, 0⟩
  obtain ⟨ends, runs⟩ := holds (now := now) rfl Δt_pos Δt_lt.le (by
    simpa [Moment.off] using δ_pos.le)
  have rest_nonneg : 0 ≤ (T - start.t) / Δt := div_nonneg (sub_nonneg.mpr path.le) Δt_pos.le
  have least := mul_le_mul_of_nonneg_right (Nat.le_ceil ((T - start.t) / Δt)) Δt_pos.le
  have most := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one rest_nonneg).le Δt_pos.le
  rw [add_mul, one_mul] at most
  rw [div_mul_cancel₀ _ Δt_pos.ne'] at least most
  obtain ⟨legs, runs⟩ := runs Δt_pos le_rfl ⌈(T - start.t) / Δt⌉₊ start.alive.sort
    (abs_le.mpr ⟨by change -Δt ≤ start.t + _ * Δt - T; linarith,
      by change start.t + _ * Δt - T ≤ Δt; linarith⟩)
  have into := (ends legs _ (runs 1 1 0 R 1 0)).2.1
  rw [mem_preimage, run_eq_runFrom]
  exact into

end Runs

/-- The method approaches the histories of a sound document. -/
theorem stepsApproach_of_isSound (sound : model.isSound) (covered : model.isCovered)
    (lone : model.isLone) (still : model.mechanics.enabled = false)
    (allowed : start ∈ model.starts) {T : ℝ} {outcome : Draws model.names.Chance → model.State}
    (clean : model.IsCleanTo start T outcome) : model.StepsApproach start T outcome := by
  obtain ⟨limits, inRange⟩ := IsStart.exists_inRange sound allowed
  refine stepsApproach sound covered lone still inRange ?_
  filter_upwards [clean] with draws ⟨N, stretch, history, crosses, ends⟩
  exact ⟨N, ends ▸ Path.of_isHistory sound covered inRange history fun _ => crosses⟩

end Model

/-- **The method computes every valid model of growing cells** that states no signals and no ports
and whose cells nothing pushes, wherever almost all histories are clean. -/
theorem everyGrowingModelIsComputed (model : Model) (valid : model.validates)
    (lone : model.resolved.isLone) (still : model.resolved.mechanics.enabled = false) :
    ∀ start ∈ model.resolved.starts, ∀ T outcome, model.resolved.IsCleanTo start T outcome →
      ∃ cap₀, ∀ cap ≥ cap₀, (model.resolved.within cap).StepsApproach start T outcome := by
  intro start allowed T outcome clean
  obtain ⟨cap₀, approach⟩ := Model.exists_cap_of_validates
    (Approach := fun model start T outcome =>
      model.isLone → model.mechanics.enabled = false → model.StepsApproach start T outcome)
    (fun _ sound covered _ allowed _ _ clean lone still =>
      Model.stepsApproach_of_isSound sound covered lone still allowed clean) valid allowed clean
  exact ⟨cap₀, fun cap cap_ge => approach cap cap_ge lone still⟩

end MicroSimulator
