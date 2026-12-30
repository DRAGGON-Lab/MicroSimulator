module

public import MicroSimulator.Convergence.Moves /- IsStep, exists_isAdvanced -/
public import MicroSimulator.Convergence.Theorem /- IsCleanTo, exists_cap_of_validates -/

/-!
# A method for cells

The theorems on runs say what follows if there is a run. Here is a method, and it makes them. It is
for the cells of a document without signals and ports. They grow, push on each other and on walls,
hold on by links and joints, make species, divide, die, change strain, react, and shed.

The method goes from event to event, `Model.Computes`. Between two events it takes steps of the
length `Δt`, `Model.IsStep`. In a step cells that push move in substeps, each with a contact solve
that stops by a test of the length `δ`. Where a step begins every cell is looked at. If an event is
due to one, a cell to which one is due takes it, and the method goes on from what the event leaves.
So the cells of a step take their events in any order, and one may also wait for the next step. Only
a joint that is past its strength lets go before the cells move.

Much is left open in this. A solve may end with any answer that passes the test, a step may have any
substeps, and events may come in any order. What is proved holds for every such choice, so also for
the one that a solver makes as it starts from its last answer, or a program as it shortens a
substep. There is always some choice, by `Colony.exists_isStopped`.

**The method makes a run**, `Path.eventually_computes`. The steps between two events are a stretch
of one, `isSound_legOf`, if each is as exact as a run asks. This takes bounds on what the solves
find, which hold near the history, `exists_isAdvanced`. So the proof goes step by step. As long as
the steps are those of a run they stay near the history, and as long as they are near it the next
one is a step of a run, `eventually_isSound`. At an event a run asks that a cell go into it for the
one cause that the history has, and that no event was missed. The first holds because near the
history only this cause is within reach, and the second because all cells are looked at.

**The method converges**, `everyLoneModelIsComputed`. For every valid document of this kind and
almost all draws, every state in which the method can end at the time `T` approaches that of the
model as `Δt` and `δ` go to zero, however the one goes beside the other. That almost all histories
are clean is the one thing asked for. The numbers are real numbers, so nothing is said of rounding.
As for all runs, a document whose cells all divide in time is taken with a cap on the length to
which growth takes a cell, `Model.within`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator

namespace Model

open Document

variable {model : Model} {limits : model.Limits} {start : model.State}

/-! ### The method -/

/-- **The cell with the numbers `z`**, whose amounts are the numbers themselves, whatever sign they
have. -/
noncomputable def cellWith (z : Number start → ℝ) (i : start.alive) : model.names.Cell :=
  { cellOf z i with q := fun s => z (i, .species s) / (rodOf z i).B }

/-- **The state a time `t` later**, in which the cells have the numbers `z`. -/
noncomputable def after (start : model.State) (t : ℝ) (z : Number start → ℝ) : model.State where
  t := start.t + t
  alive := start.alive
  cell := cellWith z
  c := start.c

/-- **The numbers `Z` are those of `n` steps** from a state in which no event is taken: none was due
where one of the steps began, but for the first, and there no joint was past its strength. -/
structure IsStretch (draws : Draws model.names.Chance) (δ Δt : ℝ) (start : model.State) (n : ℕ)
    (Z : ℕ → Number start → ℝ) : Prop where
  /-- they begin with those of the state -/
  begins : Z 0 = numbersOf start.cell
  /-- each step gives the next -/
  steps : ∀ k < n, IsStep δ ((0, Z k) : Sensed start) 0 Δt (Z (k + 1))
  /-- joints that are past their strength let go before a step -/
  holds : 0 < n → ∀ i : start.alive, marginOf start i .joint < 0
  /-- no event is passed by -/
  quiet : ∀ k > 0, k < n → ∀ name, ¬ IsDueTo draws (after start (k * Δt) (Z k)) name

/-- **The method may end in the state `stop`** after `K` steps of the length `Δt` from the state
`start`, with solves that stop by a test of the length `δ`. -/
inductive Computes (draws : Draws model.names.Chance) (δ Δt : ℝ) :
    ℕ → model.State → model.State → Prop
  /-- no more event is taken -/
  | rest {K : ℕ} {start : model.State} {Z : ℕ → Number start → ℝ}
    (stretch : IsStretch draws δ Δt start K Z) :
    Computes draws δ Δt K start (after start (K * Δt) (Z K))
  /-- a cell takes the event that is due to it -/
  | event {K m : ℕ} {start stop : model.State} {Z : ℕ → Number start → ℝ}
    (stretch : IsStretch draws δ Δt start m Z) (m_lt : m < K) {name : Name}
    (due : IsDueTo draws (after start (m * Δt) (Z m)) name)
    (others : Computes draws δ Δt (K - m) (leave draws (after start (m * Δt) (Z m)) name) stop) :
    Computes draws δ Δt K start stop

/-- The first steps of a stretch are one. -/
theorem IsStretch.take {draws : Draws model.names.Chance} {δ Δt : ℝ} {n m : ℕ}
    {Z : ℕ → Number start → ℝ} (stretch : IsStretch draws δ Δt start n Z) (le : m ≤ n) :
    IsStretch draws δ Δt start m Z where
  begins := stretch.begins
  steps k k_lt := stretch.steps k (k_lt.trans_le le)
  holds pos := stretch.holds (pos.trans_le le)
  quiet k k_pos k_lt := stretch.quiet k k_pos (k_lt.trans_le le)

/-- **The method goes on until an event is due**, or until its steps are done. -/
theorem exists_isStretch (draws : Draws model.names.Chance) {δ Δt : ℝ} (δ_nonneg : 0 ≤ δ)
    (Δt_pos : 0 < Δt) (start : model.State) (same : after start 0 (numbersOf start.cell) = start)
    (K : ℕ) : ∃ m ≤ K, ∃ Z, IsStretch draws δ Δt start m Z ∧
      (m = K ∨ (m < K ∧ ∃ name, IsDueTo draws (after start (m * Δt) (Z m)) name)) := by
  classical
  choose next step using fun z : Number start → ℝ =>
    exists_isStep δ_nonneg ((0, z) : Sensed start) 0 Δt_pos
  let Z (n : ℕ) : Number start → ℝ := next^[n] (numbersOf start.cell)
  have steps (k : ℕ) : IsStep δ ((0, Z k) : Sensed start) 0 Δt (Z (k + 1)) := by
    have : Z (k + 1) = next (Z k) := Function.iterate_succ_apply' next k _
    rw [this]
    exact step (Z k)
  by_cases holds : ∀ i : start.alive, marginOf start i .joint < 0
  · let ends (m : ℕ) : Prop := m = K ∨
      (0 < m ∧ m < K ∧ ∃ name, IsDueTo draws (after start (m * Δt) (Z m)) name)
    have some : ∃ m, ends m := ⟨K, .inl rfl⟩
    refine ⟨Nat.find some, Nat.find_min' some (.inl rfl), Z, ⟨rfl, fun k _ => steps k,
      fun _ => holds, fun k k_pos k_lt name due => Nat.find_min some k_lt (.inr ⟨k_pos,
        k_lt.trans_le (Nat.find_min' some (.inl rfl)), name, due⟩)⟩, ?_⟩
    exact (Nat.find_spec some).imp_right fun found => found.2
  · rcases K.eq_zero_or_pos with rfl | K_pos
    · exact ⟨0, le_rfl, Z, ⟨rfl, by omega, by omega, by omega⟩, .inl rfl⟩
    push Not at holds
    obtain ⟨i, past⟩ := holds
    refine ⟨0, K_pos.le, Z, ⟨rfl, by omega, by omega, by omega⟩, .inr ⟨K_pos, i, .inl .joint, ?_⟩⟩
    have here : after start ((0 : ℕ) * Δt) (Z 0) = start := by
      rw [Nat.cast_zero, zero_mul]
      exact same
    rw [here]
    exact past

/-! ### The stretches of the method -/

/-- **The cells with numbers in order have them.** -/
theorem numbersOf_cellWith {z : Number start → ℝ} (order : IsInOrder z) :
    numbersOf (cellWith z) = z := by
  funext ⟨i, number⟩
  cases number with
  | place | waited => rfl
  | axis j => exact congrFun (congrArg WithLp.ofLp (ite_eq_left (order.unit i))) j
  | length => exact (pressed_cellOf_l _ i).trans (max_eq_left (order.length_nonneg i))
  | compression =>
    change compressionOf z i = _
    unfold compressionOf
    split_ifs with pushes
    · exact max_eq_left (order.compression_nonneg i)
    · exact (order.unpressed (by simpa using pushes) i).symm
  | species q => exact div_mul_cancel₀ _ (rodOf _ i).B_pos.ne'

/-- After no time a state in range is as it was. -/
theorem after_zero {reach : ℝ} (inRange : InRange limits reach start) :
    after start 0 (numbersOf start.cell) = start := by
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
  exact congrArg₂ (fun t cell => (⟨t, start.alive, cell, start.c⟩ : model.State)) (add_zero _) cells

/-- **What `n` steps are as a stretch of a run.** On the grid of the moment there is nothing. -/
noncomputable def legOf (lone : model.isLone) (now : Moment model)
    (Z : ℕ → Number now.state → ℝ) (n : ℕ) : Leg model where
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
      Z := Z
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
  cell := cellWith (Z n)

/-- It ends in the state after the steps. -/
theorem last_legOf (lone : model.isLone) (now : Moment model) (Z : ℕ → Number now.state → ℝ)
    (n : ℕ) : (legOf lone now Z n).last =
      { now with state := after now.state (n * now.Δt) (Z n) } :=
  rfl

/-- What loses at most half of itself is not negative. -/
private theorem add_nonneg_of_half {z e : ℝ} (some : 0 ≤ z) (half : -e ≤ z / 2) : 0 ≤ z + e := by
  linarith

/-- **Steps of a run that keep the numbers in order are a stretch of one**, of any size and for any
bounds on what they do not use, if there is no less than nothing of a species where one begins. -/
theorem isSound_legOf (lone : model.isLone) {now : Moment model}
    (within : now.state ∈ statesInRange limits) (Δt_pos : 0 < now.Δt) (Δt_le : now.Δt ≤ now.d)
    {Z : ℕ → Number now.state → ℝ} {n : ℕ} (begins : Z 0 = numbersOf now.state.cell)
    (moves : ∀ k < n, IsAdvanced ((0, Z k) : Sensed now.state) 0 now.d now.Δt (Z (k + 1)))
    (order : IsInOrder (Z n)) (species : ∀ k < n, ∀ i q, Z (k + 1) (i, .species q) =
      Z k (i, .species q) + now.Δt * rateBy ((0, Z k) : Sensed now.state) 0 (i, .species q))
    (some : ∀ k < n, ∀ i q, 0 ≤ Z k (i, .species q)) (lag : ℕ) (H G R α D₁ : ℝ) :
    (legOf lone now Z n).IsSound limits lag H G R α D₁ := by
  obtain ⟨reach, inRange⟩ := within
  have none := isEmpty_of_isLone lone
  have d_nonneg : 0 ≤ now.d := Δt_pos.le.trans Δt_le
  have still_there {E : Type} [SeminormedAddCommGroup E] (x : E) : ‖x - x‖ ≤ now.d := by
    rwa [sub_self, norm_zero]
  have same : ‖Z 0 - (numbersOf now.state.cell : Number now.state → ℝ)‖ ≤ now.d := by
    rw [begins]
    exact still_there _
  exact {
    run := {
      alone := fun _ => {
        Δt_pos := Δt_pos
        Δt_le := Δt_le
        begins := same
        moves := moves }
      among := fun crowd => absurd lone crowd }
    begins := fun k => none.elim k
    ends := (congrArg (fun z => ‖z - Z n‖) (numbersOf_cellWith order)).trans_le (still_there _)
    r_eq := fun _ => rfl
    mark_eq := fun _ => rfl
    chances_eq := fun _ => rfl
    pressed := fun i => isPressed_cellOf _ i
    unpressed := fun still i => by
      change compressionOf (Z n) i = 0
      simp [compressionOf, still]
    waited_nonneg := fun i => order.waited_nonneg i
    stock := {
      begins := fun i q => by
        change 0 ≤ Z 0 (i, .species q)
        rw [begins]
        exact mul_nonneg (inRange.species_nonneg i q) (Rod.B_pos _).le
      leaves := fun m m_lt i q => ⟨(0, Z m), still_there ((0, Z m) : Sensed now.state), rfl,
        fun half => (add_nonneg_of_half (some m m_lt i q) half).trans_eq
          (species m m_lt i q).symm⟩ }
    stocked := fun i s some => div_nonneg some (Rod.B_pos _).le }

/-- **A cell with the numbers `z` is as far past a cause as a run has it**, where no amount is
negative. -/
theorem excessOf_after {t : ℝ} {z : Number start → ℝ} (unit : ∀ i, ‖axisOf z i‖ = 1)
    (some : ∀ i q, 0 ≤ z (i, .species q))
    (lone : model.isLone) (draws : Draws model.names.Chance) (i : start.alive)
    (cause : model.Condition ⊕ model.names.Chance) :
    excessOf draws (after start t z) i cause =
      excessAt draws ((0, z) : Sensed start) i cause := by
  have none := isEmpty_of_isLone lone
  have cell (j : start.alive) :
      (after start t z).cell j = cellOf z j := by
    have amounts : (fun q => z (j, .species q) /
        (rodOf z j).B) = (cellOf z j).q :=
      funext fun q => congrArg (· / _) (max_eq_left (some j q)).symm
    change cellWith z j = _
    unfold cellWith
    rw [amounts]
  cases cause with
  | inr sort => exact dite_eq_left i.2
  | inl kind =>
    refine (marginOf_eq (state := after start t z) i kind).trans ?_
    have rod (j : start.alive) : ((settled (after start t z)).rod j).place =
        placeOf z j :=
      (congrArg (fun cell : model.names.Cell => cell.pressed.place) (cell j)).trans
        (place_cellOf _ j (unit j))
    have reading : model.reading (settled (after start t z)) i =
        { readingOf (start := start) (0, z) i with
          t := start.t + t } := by
      unfold reading readingOf
      congr 1
      · exact funext fun k => none.elim k
      · exact cell i
    have condition_eq (condition : Option (Rule model.names)) :
        (strainAt i).marginOf (model.reading (settled (after start t z)) i) condition =
          conditionOf ((0, z) : Sensed start) i condition := by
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

section Runs

variable (sound : model.isSound) (covered : model.isCovered) (lone : model.isLone)
include sound covered lone

/-- **The stretches of the method are those of a run** from every near moment, for as long as is
asked, if the steps are short beside the errors. Their numbers are in order, and no species is used
up. -/
theorem eventually_isSound (inRange : ∃ reach, InRange limits reach start)
    (draws : Draws model.names.Chance) {T : ℝ} (T_pos : 0 < T) :
    ∀ᶠ now in Moment.near limits start, 0 < now.Δt → now.Δt ≤ now.d ^ 2 → ∀ δ ≥ 0, δ ≤ now.d →
      ∀ (n : ℕ) (Z : ℕ → Number now.state → ℝ), IsStretch draws δ now.Δt now.state n Z →
        n * now.Δt ≤ T → (∀ k ≤ n, IsInOrder (Z k) ∧ ∀ i q, 0 ≤ Z k (i, .species q)) ∧
          ∀ (lag : ℕ) (H G R α D₁ : ℝ), (legOf lone now Z n).IsSound limits lag H G R α D₁ := by
  obtain ⟨reach, inRange⟩ := inRange
  have wider := inRange.mono (by linarith : reach ≤ reach + 1)
  obtain ⟨R₀, B, keeps⟩ := exists_keeps_stock sound covered inRange T_pos
    (isSolution_solutionOf sound covered inRange T_pos.le) (lag := 1) (H := 1) (G := 0) (α := 1)
      (D₁ := 0) one_pos one_pos wider
  obtain ⟨e, e_pos, advances⟩ := exists_isAdvanced sound wider B
  filter_upwards [keeps advances 1 one_pos, Moment.eventually_inRange,
    Moment.eventually_d_lt (lt_min e_pos one_pos)] with now near within ⟨d_pos, d_lt⟩
  obtain ⟨alike, same, advances, -, -, near⟩ := near
  rcases now with ⟨g, o, behind, d, Δt, state, c, b⟩
  dsimp only at same within d_pos d_lt advances near ⊢
  subst same
  intro Δt_pos Δt_le δ δ_nonneg δ_le n Z stretch lasts
  let now : Moment model := ⟨g, o, behind, d, Δt, alike.state, c, b⟩
  have d_lt_e := d_lt.trans_le (min_le_left _ _)
  have d_lt_one := d_lt.trans_le (min_le_right _ _)
  have Δt_le_d : Δt ≤ d := Δt_le.trans (by nlinarith)
  have own := alike.inRange
  -- step by step
  have all (m : ℕ) (m_le : m ≤ n) :
      (∀ k ≤ m, IsInOrder (start := alike.state) (Z k) ∧ ∀ i q, 0 ≤ Z k (i, .species q)) ∧
        (∀ k < m, IsAdvanced ((0, Z k) : Sensed alike.state) 0 d Δt (Z (k + 1))) ∧
          ∀ k < m, ∀ i q, Z (k + 1) (i, .species q) = Z k (i, .species q) +
            Δt * rateBy ((0, Z k) : Sensed alike.state) 0 (i, .species q) := by
    induction m with
    | zero =>
      refine ⟨fun k k_le => ?_, by omega, by omega⟩
      obtain rfl : k = 0 := by omega
      rw [stretch.begins]
      exact ⟨own.isInOrder, fun i q => mul_nonneg (own.species_nonneg i q) (Rod.B_pos _).le⟩
    | succ m before =>
      obtain ⟨order, moves, species⟩ := before (by omega)
      have shorter {k : ℕ} (k_le : k ≤ m + 1) : k * Δt ≤ T :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (k_le.trans m_le)) Δt_pos.le).trans lasts
      have sounds := isSound_legOf lone (now := now) within Δt_pos Δt_le_d stretch.begins moves
        (order m le_rfl).1 species (fun k k_lt => (order k k_lt.le).2) 1 1 0 R₀ 1 0
      have size := ((near R₀ le_rfl _ sounds.run sounds.begins (shorter (Nat.le_succ m))).2.1.1 m
        le_rfl).1.1
      have B_nonneg : 0 ≤ B := (norm_nonneg _).trans size
      -- no joint is past its strength where the step begins
      have held (i : alike.state.alive) :
          model.contacts.past (fun j => (alike.state.cell j).mark.who)
            (placeOf (start := alike.state) (Z m)) i ≤ d := by
        have less : marginOf (after alike.state (m * Δt) (Z m)) i .joint < 0 := by
          rcases m.eq_zero_or_pos with rfl | m_pos
          · have here : after alike.state ((0 : ℕ) * Δt) (Z 0) = alike.state := by
              rw [Nat.cast_zero, zero_mul, stretch.begins]
              exact after_zero own
            rw [here]
            exact stretch.holds (by omega) i
          · exact not_le.mp fun past => stretch.quiet m m_pos (by omega) i ⟨.inl .joint, past⟩
        have same := excessOf_after (t := m * Δt) (order m le_rfl).1.unit (order m le_rfl).2 lone
          draws i (.inl .joint)
        exact ((same.symm.trans_lt less).trans d_pos).le
      obtain ⟨moved, order', amounts⟩ := advances (0, Z m) 0 (Z (m + 1)) δ d Δt
        (max_le (by simpa) size) (by simpa) Δt_pos (Δt_le.trans (by nlinarith)) d_lt_e.le
          δ_nonneg δ_le (order m le_rfl).1 (fun _ => held) (stretch.steps m (by omega))
      have moves' : ∀ k < m + 1,
          IsAdvanced ((0, Z k) : Sensed alike.state) 0 d Δt (Z (k + 1)) := fun k k_lt => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp k_lt with earlier | rfl
        exacts [moves k earlier, moved]
      have species' : ∀ k < m + 1, ∀ i q, Z (k + 1) (i, .species q) = Z k (i, .species q) +
          Δt * rateBy ((0, Z k) : Sensed alike.state) 0 (i, .species q) := fun k k_lt => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp k_lt with earlier | rfl
        exacts [species k earlier, amounts]
      have sounds := isSound_legOf lone (now := now) within Δt_pos Δt_le_d stretch.begins moves'
        order' species' (fun k k_lt => (order k (by omega)).2) 1 1 0 R₀ 1 0
      have some := (near R₀ le_rfl _ sounds.run sounds.begins (shorter le_rfl)).2.2 sounds.stock
      refine ⟨fun k k_le => ?_, moves', species'⟩
      rcases k_le.eq_or_lt with rfl | earlier
      exacts [⟨order', some⟩, order k (by omega)]
  obtain ⟨order, moves, species⟩ := all n le_rfl
  exact ⟨order, fun lag H G R α D₁ => isSound_legOf lone (now := now) within Δt_pos Δt_le_d
    stretch.begins moves (order n le_rfl).1 species (fun k k_lt => (order k k_lt.le).2) ..⟩

/-- **What a stretch is to a run**, from a near moment and up to the time `T`: it is sound and
quiet, and in its last state the cells are as far past the causes as the run has it. -/
private theorem eventually_opens (inRange : ∃ reach, InRange limits reach start)
    (draws : Draws model.names.Chance) {T : ℝ} (later : start.t ≤ T) :
    ∀ᶠ now in Moment.near limits start, 0 < now.Δt → now.Δt ≤ now.d ^ 2 → ∀ δ ≥ 0, δ ≤ now.d →
      ∀ (K m : ℕ) (Z : ℕ → Number now.state → ℝ), |now.state.t + K * now.Δt - T| ≤ now.d →
        m ≤ K → IsStretch draws δ now.Δt now.state m Z →
          (∀ (lag : ℕ) (H G R α D₁ : ℝ), (legOf lone now Z m).IsSound limits lag H G R α D₁) ∧
            (legOf lone now Z m).IsQuiet draws ∧ ∀ (i : now.state.alive) cause,
              excessOf draws (after now.state (m * now.Δt) (Z m)) i cause =
                (legOf lone now Z m).excess draws m i cause := by
  have close := inRange
  obtain ⟨_, close⟩ := close
  filter_upwards [eventually_isSound sound covered lone inRange draws (T := T - start.t + 2)
    (by linarith), Moment.eventually_d_lt one_pos, Moment.eventually_clock close one_pos]
    with now sounds ⟨d_pos, d_lt⟩ clock Δt_pos Δt_le δ δ_nonneg δ_le K m Z ends m_le stretch
  have lasts : m * now.Δt ≤ T - start.t + 2 := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr m_le) Δt_pos.le
    linarith [(abs_le.mp ends).2, (abs_lt.mp clock).1]
  obtain ⟨order, sounds⟩ := sounds Δt_pos Δt_le δ δ_nonneg δ_le m Z stretch lasts
  have same {k : ℕ} (k_le : k ≤ m) (i : now.state.alive)
      (cause : model.Condition ⊕ model.names.Chance) :=
    excessOf_after (t := k * now.Δt) (order k k_le).1.unit (order k k_le).2 lone draws i cause
  refine ⟨sounds, ?_, same le_rfl⟩
  intro k k_pos k_le before i cause
  have k_lt : k < m := by
    by_contra! more
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr more) Δt_pos.le
    change k * now.Δt + now.d < m * now.Δt at before
    linarith
  have none := not_le.mp fun past => stretch.quiet k k_pos k_lt i ⟨cause, past⟩
  rw [same k_le i cause] at none
  exact none.trans d_pos

/-- **The method makes runs** from every near moment, if the history is clean: it ends somewhere,
and wherever it can end, a run does. -/
theorem Path.eventually_computes {draws : Draws model.names.Chance} {T : ℝ} {n : ℕ}
    {stop : model.State} (inRange : ∃ reach, InRange limits reach start)
    (path : Path draws T True start n stop) :
    ∀ᶠ now in Moment.near limits start, 0 < now.Δt → now.Δt ≤ now.d ^ 2 → ∀ δ ≥ 0, δ ≤ now.d →
      ∀ K : ℕ, |now.state.t + K * now.Δt - T| ≤ now.d →
        (∃ stop', Computes draws δ now.Δt K now.state stop') ∧
          ∀ stop', Computes draws δ now.Δt K now.state stop' →
            ∃ legs, ∀ (lag : ℕ) (H G R α D₁ : ℝ), Runs limits draws lag H R α D₁ T G now legs
              { now with state := stop' } := by
  induction n generalizing start with
  | zero =>
    cases path with
    | rest later quiet =>
    obtain ⟨R₀, _, near⟩ := Leg.exists_rest_near sound covered (H := 1) (α := 1) one_pos one_pos
      inRange later quiet (lag := 1) (G := 0) (D₁ := 0)
    filter_upwards [near R₀ le_rfl univ univ_mem, eventually_opens sound covered lone inRange draws
      later, Moment.eventually_inRange]
      with now near opens within Δt_pos Δt_le δ δ_nonneg δ_le K ends
    have d_nonneg : 0 ≤ now.d := δ_nonneg.trans δ_le
    -- no event is found
    have none {m : ℕ} {Z : ℕ → Number now.state → ℝ} (m_le : m ≤ K)
        (stretch : IsStretch draws δ now.Δt now.state m Z) {name : Name} :
        ¬ IsDueTo draws (after now.state (m * now.Δt) (Z m)) name := by
      intro due
      obtain ⟨sounds, -, same⟩ := opens Δt_pos Δt_le δ δ_nonneg δ_le K m Z ends m_le stretch
      have early : (legOf lone now Z m).last.state.t ≤ T + now.d := by
        have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr m_le) Δt_pos.le
        change now.state.t + m * now.Δt ≤ _
        linarith [(abs_le.mp ends).2]
      have none := (near (legOf lone now Z m) rfl (sounds ..) early).1
      obtain ⟨cause, past⟩ := id due
      have := none ⟨name, due.mem⟩ cause
      rw [same ⟨name, due.mem⟩ cause] at past
      exact absurd (past.trans_lt this) (not_lt.mpr (neg_nonpos.mpr d_nonneg))
    constructor
    · obtain ⟨_, within⟩ := within
      obtain ⟨m, m_le, Z, stretch, rfl | ⟨-, name, due⟩⟩ :=
        exists_isStretch draws δ_nonneg Δt_pos now.state (after_zero within) K
      exacts [⟨_, .rest stretch⟩, absurd due (none m_le stretch)]
    · intro stop' computes
      cases computes with
      | @rest _ _ Z stretch =>
        obtain ⟨sounds, quiet, -⟩ := opens Δt_pos Δt_le δ δ_nonneg δ_le K K Z ends le_rfl stretch
        exact ⟨[legOf lone now Z K], fun lag H G R α D₁ =>
          .rest (leg := legOf lone now Z K) (sounds ..) quiet ends⟩
      | event stretch m_lt due => exact absurd due (none m_lt.le stretch)
  | succ n step =>
    cases path with
    | @event _ _ t name _ t_nonneg quiet due _ passes after' =>
    obtain ⟨passes, before⟩ := passes trivial
    have here : Passes draws (advance start t) := (passes _ .none).1
    have within : ∃ reach, InRange limits reach (advance start t) := by
      obtain ⟨_, inRange⟩ := inRange
      exact inRange.advance sound covered t_nonneg
    have whole := Path.now sound covered within due ⟨passes, before⟩ after'
    obtain ⟨R₀, _, first⟩ := Leg.exists_first_near sound covered (H := 1) (α := 1) one_pos one_pos
      inRange t_nonneg quiet due here before (lag := 1) (G := 0) (D₁ := 0)
    -- the method goes on from near what the event leaves, whichever cell comes first
    have good : ∀ᶠ now in Moment.near limits (advance start t),
        ∀ (i : (advance start t).alive) (cause : model.Condition ⊕ model.names.Chance),
          0 ≤ excessOf draws (advance start t) i cause → ∀ here : ↑i ∈ now.state.alive,
            (∀ kind : model.Condition, cause = .inl kind → kind.Divides →
              2 * (now.state.cell ⟨i, here⟩).rest.r ≤ (now.state.cell ⟨i, here⟩).pressed.l) →
              0 < now.Δt → now.Δt ≤ now.d ^ 2 → ∀ δ ≥ 0, δ ≤ now.d → ∀ K : ℕ,
                |(now.leaving draws ⟨i, here⟩ cause).state.t + K * now.Δt - T| ≤ now.d →
                  (∃ stop', Computes draws δ now.Δt K
                    (now.leaving draws ⟨i, here⟩ cause).state stop') ∧
                  ∀ stop', Computes draws δ now.Δt K
                    (now.leaving draws ⟨i, here⟩ cause).state stop' →
                    ∃ legs, ∀ (lag : ℕ) (H G R α D₁ : ℝ), Runs limits draws lag H R α D₁ T G
                      (now.leaving draws ⟨i, here⟩ cause) legs { now with state := stop' } := by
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
    filter_upwards [first R₀ le_rfl _ good, eventually_opens sound covered lone inRange draws
      (T := T) (by linarith), Moment.eventually_inRange]
      with now first opens within Δt_pos Δt_le δ δ_nonneg δ_le K ends
    obtain ⟨alive, first⟩ := first
    have d_nonneg : 0 ≤ now.d := δ_nonneg.trans δ_le
    -- the steps do not get by the event
    have stops {Z : ℕ → Number now.state → ℝ}
        (stretch : IsStretch draws δ now.Δt now.state K Z) : False := by
      obtain ⟨sounds, quiet, -⟩ := opens Δt_pos Δt_le δ δ_nonneg δ_le K K Z ends le_rfl stretch
      exact (first (legOf lone now Z K) rfl (sounds ..) quiet).1 ends
    -- and go on after it
    have goes {m : ℕ} {Z : ℕ → Number now.state → ℝ} (m_lt : m < K)
        (stretch : IsStretch draws δ now.Δt now.state m Z) {name : Name}
        (due : IsDueTo draws (after now.state (m * now.Δt) (Z m)) name) :
        (∃ stop', Computes draws δ now.Δt (K - m)
          (leave draws (after now.state (m * now.Δt) (Z m)) name) stop') ∧
        ∀ stop', Computes draws δ now.Δt (K - m)
          (leave draws (after now.state (m * now.Δt) (Z m)) name) stop' →
            ∃ legs, ∀ (lag : ℕ) (H G R α D₁ : ℝ), Runs limits draws lag H R α D₁ T G now legs
              { now with state := stop' } := by
      obtain ⟨sounds, quiet, same⟩ := opens Δt_pos Δt_le δ δ_nonneg δ_le K m Z ends m_lt.le stretch
      obtain ⟨-, first⟩ := first (legOf lone now Z m) rfl (sounds ..) quiet
      let last := after now.state (m * now.Δt) (Z m)
      let i : now.state.alive := ⟨name, due.mem⟩
      obtain ⟨cause, past⟩ := id due
      have reached (cause : model.Condition ⊕ model.names.Chance)
          (past : 0 ≤ excessOf draws last name cause) :
          -now.d ≤ (legOf lone now Z m).excess draws m i cause := by
        rw [← same i cause]
        exact (neg_nonpos.mpr d_nonneg).trans past
      obtain ⟨near, there, -⟩ := first i cause (reached cause past)
      -- the cell is due for one cause alone, as it is in the history
      have only (other) (different : other ≠ cause) : excessOf draws last name other < 0 := by
        by_contra! past'
        obtain ⟨cause', one, -⟩ := here name ⟨cause, there⟩
        exact different ((one other (first i other (reached other past')).2.1).trans
          (one cause there).symm)
      have room (kind : model.Condition) (same : cause = .inl kind) (divides : kind.Divides) :
          2 * (last.cell i).rest.r ≤ (last.cell i).pressed.l :=
        room_of_margin (state := last) (i := i) divides (by subst same; exact past)
      have left : leave draws last name = leaveFor draws last i cause :=
        leave_eq_leaveFor (state := last) (i := i) draws past only
      have clock : (leaveFor draws last i cause).t = now.state.t + m * now.Δt :=
        t_leaveFor draws last i cause
      have remains : now.state.t + m * now.Δt + (K - m : ℕ) * now.Δt =
          now.state.t + K * now.Δt := by
        rw [Nat.cast_sub m_lt.le]
        ring
      obtain ⟨some, runs⟩ := near ⟨i, alive ▸ i.2⟩ cause there i.2 room Δt_pos Δt_le δ δ_nonneg δ_le
        (K - m) (by
          change |(leaveFor draws last i cause).t + (K - m : ℕ) * now.Δt - T| ≤ now.d
          rwa [clock, remains])
      change (∃ stop', Computes draws δ now.Δt (K - m) (leave draws last name) stop') ∧
        ∀ stop', Computes draws δ now.Δt (K - m) (leave draws last name) stop' → _
      rw [left]
      refine ⟨some, fun stop' computes => ?_⟩
      obtain ⟨legs, runs⟩ := runs stop' computes
      refine ⟨legOf lone now Z m :: legs, fun lag H G R α D₁ => ?_⟩
      refine .event (leg := legOf lone now Z m) (sounds ..) quiet i cause (reached cause past) room
        ?_ fun G' _ _ => runs lag H G' R α D₁
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr m_lt.le) Δt_pos.le
      change now.state.t + m * now.Δt ≤ T + now.d
      linarith [(abs_le.mp ends).2]
    constructor
    · obtain ⟨_, within⟩ := within
      obtain ⟨m, m_le, Z, stretch, rfl | ⟨m_lt, name, due⟩⟩ :=
        exists_isStretch draws δ_nonneg Δt_pos now.state (after_zero within) K
      · exact (stops stretch).elim
      · obtain ⟨stop', computes⟩ := (goes m_lt stretch due).1
        exact ⟨stop', .event stretch m_lt due computes⟩
    · intro stop' computes
      cases computes with
      | rest stretch => exact (stops stretch).elim
      | event stretch m_lt due others => exact (goes m_lt stretch due).2 stop' others

omit sound covered lone in
/-- **The method approaches the states `outcome`** at the time `T` from `start`. For almost all
draws, as the length `Δt` of the steps and that of the test of the solves, `δ`, go to zero, the
method ends somewhere after as many steps as it takes to reach `T`, and wherever it can end is near
the outcome. -/
def StepsApproach (model : Model) (start : model.State) (T : ℝ)
    (outcome : Draws model.names.Chance → model.State) : Prop :=
  ∀ᵐ draws ∂Draws.law, ∀ U ∈ 𝓝 (outcome draws), ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[≥] 0,
    (∃ stop, Computes draws p.2 p.1 ⌈(T - start.t) / p.1⌉₊ start stop) ∧
      ∀ stop, Computes draws p.2 p.1 ⌈(T - start.t) / p.1⌉₊ start stop → stop ∈ U

/-- **The method converges to the model.** For almost all draws, the states in which it can end at
the time `T` approach the one that the model reaches, as the steps become short and the solves
exact. Almost all histories have to be clean. Nothing is asked of the method. -/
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
  obtain ⟨ε, ε_pos, holds⟩ := Moment.exists_of_near inRange
    ((near _ inside).and (path.eventually_computes sound covered lone inRange))
  have small : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[≥] 0,
      p.1 ∈ Ioo 0 (min 1 (ε ^ 2)) ∧ p.2 ∈ Ico 0 ε :=
    prod_mem_prod (Ioo_mem_nhdsGT (by positivity)) (Ico_mem_nhdsGE ε_pos)
  filter_upwards [small] with ⟨Δt, δ⟩ ⟨⟨Δt_pos, Δt_lt⟩, δ_nonneg, δ_lt⟩
  dsimp only at Δt_pos Δt_lt δ_nonneg δ_lt ⊢
  -- errors beside which the steps are short
  let d : ℝ := max (√Δt) δ
  have root_pos : 0 < √Δt := Real.sqrt_pos.mpr Δt_pos
  have d_pos : 0 < d := lt_max_of_lt_left root_pos
  have root_le : √Δt ≤ ε := Real.sqrt_le_iff.mpr ⟨ε_pos.le, (Δt_lt.trans_le (min_le_right _ _)).le⟩
  have Δt_le : Δt ≤ d ^ 2 := (Real.sq_sqrt Δt_pos.le).symm.trans_le
    (pow_le_pow_left₀ root_pos.le (le_max_left _ _) 2)
  have Δt_le_d : Δt ≤ d := by
    refine le_trans ?_ (le_max_left _ _)
    have one : √Δt ≤ 1 := Real.sqrt_le_one.mpr (Δt_lt.trans_le (min_le_left _ _)).le
    have := Real.mul_self_sqrt Δt_pos.le
    nlinarith
  -- a grid without sites, since nothing is solved on it
  let g : FluidGrid ℝ := ⟨⟨0, 0, 0⟩, 0, fun _ => false, fun _ => false⟩
  let now : Moment model := ⟨g, 0, fun _ _ => .wall, d, Δt, start, 0, 0⟩
  obtain ⟨ends, computes⟩ := holds (now := now) rfl d_pos (max_le root_le δ_lt.le) (by
    simpa [Moment.off] using ε_pos.le)
  have rest_nonneg : 0 ≤ (T - start.t) / Δt := div_nonneg (sub_nonneg.mpr path.le) Δt_pos.le
  have least := mul_le_mul_of_nonneg_right (Nat.le_ceil ((T - start.t) / Δt)) Δt_pos.le
  have most := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one rest_nonneg).le Δt_pos.le
  rw [add_mul, one_mul] at most
  rw [div_mul_cancel₀ _ Δt_pos.ne'] at least most
  obtain ⟨some, runs⟩ := computes Δt_pos Δt_le δ δ_nonneg (le_max_right _ _)
    ⌈(T - start.t) / Δt⌉₊ (abs_le.mpr ⟨by change -d ≤ start.t + _ * Δt - T; linarith,
      by change start.t + _ * Δt - T ≤ d; linarith⟩)
  refine ⟨some, fun stop computes => ?_⟩
  obtain ⟨legs, runs⟩ := runs stop computes
  exact (ends legs _ (runs 1 1 0 R 1 0)).2.1

end Runs

/-- The method approaches the histories of a sound document. -/
theorem stepsApproach_of_isSound (sound : model.isSound) (covered : model.isCovered)
    (lone : model.isLone) (allowed : start ∈ model.starts) {T : ℝ}
    {outcome : Draws model.names.Chance → model.State}
    (clean : model.IsCleanTo start T outcome) : model.StepsApproach start T outcome := by
  obtain ⟨limits, inRange⟩ := IsStart.exists_inRange sound allowed
  refine stepsApproach sound covered lone inRange ?_
  filter_upwards [clean] with draws ⟨N, stretch, history, crosses, ends⟩
  exact ⟨N, ends ▸ Path.of_isHistory sound covered inRange history fun _ => crosses⟩

end Model

/-- **The method computes every valid model** that states no signals and no ports, wherever almost
all histories are clean. -/
theorem everyLoneModelIsComputed (model : Model) (valid : model.validates)
    (lone : model.resolved.isLone) :
    ∀ start ∈ model.resolved.starts, ∀ T outcome, model.resolved.IsCleanTo start T outcome →
      ∃ cap₀, ∀ cap ≥ cap₀, (model.resolved.within cap).StepsApproach start T outcome := by
  intro start allowed T outcome clean
  obtain ⟨cap₀, approach⟩ := Model.exists_cap_of_validates
    (Approach := fun model start T outcome => model.isLone → model.StepsApproach start T outcome)
    (fun _ sound covered _ allowed _ _ clean lone =>
      Model.stepsApproach_of_isSound sound covered lone allowed clean) valid allowed clean
  exact ⟨cap₀, fun cap cap_ge => approach cap cap_ge lone⟩

end MicroSimulator
