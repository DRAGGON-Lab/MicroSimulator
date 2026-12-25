module

public import MicroSimulator.Document.Meaning.Counts /- exists_switch, levelsOf -/

/-!
# How often a cell changes its strain on conditions

Conditions may lead a cell from one strain to another and back, but two that lie on such a loop have
opposed claims, as `Document.Check.Loops` says. One puts a level above a number and the other puts
it below a lesser one, and over all conditions the two numbers are apart by at least some `δ`,
`Model.gap`. So a cell whose levels change at speeds of at most `V` needs at least the time `δ / V`
for as many changes as there are strains.

`Model.HasSwitched` says that a cell has gone through `n` changes on conditions since the time `t₀`,
one after the other. It holds for no changes at all, it is kept while time passes, and one more
change adds one. `Model.HasSwitched.lt_mostSwitches` bounds their number.

`Model.HasLeft` turns this around, and counts how many events on conditions are left to a cell that
stays whole: the changes of strain that it has not gone through, and what can still let go of it,
`Model.loosenings`. Each such event leaves it fewer, `Model.HasLeft.exists_lt`.
-/

@[expose] public section

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-- **How far opposed claims are apart**, at the least. -/
noncomputable def gap (model : Model) : ℝ := (exists_gap model).choose

/-- They are apart. -/
theorem gap_pos : 0 < model.gap := (exists_gap model).choose_spec.1

/-- **Changes on conditions since the time `t₀`**: their times, the strains before and after them,
and the levels at which they happened, of a cell whose levels change at speeds of at most `V`. The
time is `t`, and the cell is now `cell`. -/
structure IsTrace (V t₀ t : ℝ) (cell : model.names.Cell) (n : ℕ) (time : ℕ → ℝ)
    (strain : ℕ → Fin model.names.strains)
    (level : ℕ → Fin model.names.species ⊕ Fin model.names.properties → ℝ) : Prop where
  /-- no change is before `t₀` -/
  le_time : ∀ j < n, t₀ ≤ time j
  /-- each comes after the one before, or at the same instant -/
  time_mono : ∀ i j, i ≤ j → j < n → time i ≤ time j
  /-- none is still to come -/
  time_le : ∀ j < n, time j ≤ t
  /-- the last leads to the strain of the cell -/
  strain_eq : strain n = cell.mark.strain
  /-- each is one that the document lists, and its condition holds -/
  steps : ∀ j < n, ∃ claims, (strain (j + 1), claims) ∈ model.switchesOf (strain j) ∧
    ∀ claim ∈ claims, claim.Holds (level j)
  /-- the levels change slowly from one to another -/
  near : ∀ i j, i ≤ j → j < n → ∀ v, |level j v - level i v| ≤ V * (time j - time i)
  /-- and from each to now -/
  near_now : ∀ j < n, ∀ v, |levelsOf cell v - level j v| ≤ V * (t - time j)

/-- **A cell has gone through `n` changes on conditions** since the time `t₀`. -/
def HasSwitched (V t₀ t : ℝ) (cell : model.names.Cell) (n : ℕ) : Prop :=
  ∃ time strain level, IsTrace V t₀ t cell n time strain level

variable {V t₀ t t' T : ℝ} {cell cell' : model.names.Cell} {n : ℕ}

/-- Any cell has gone through none. -/
theorem HasSwitched.zero : HasSwitched V t₀ t cell 0 :=
  ⟨fun _ => t₀, fun _ => cell.mark.strain, fun _ => levelsOf cell, by simp, by simp, by simp, rfl,
    by simp, by simp, by simp⟩

/-- **While time passes** a cell goes through no more. -/
theorem HasSwitched.wait (switched : HasSwitched V t₀ t cell n) (le : t ≤ t')
    (strain_eq : cell'.mark.strain = cell.mark.strain)
    (slow : ∀ v, |levelsOf cell' v - levelsOf cell v| ≤ V * (t' - t)) :
    HasSwitched V t₀ t' cell' n := by
  obtain ⟨time, strain, level, trace⟩ := switched
  refine ⟨time, strain, level, trace.le_time, trace.time_mono,
    fun j j_lt => (trace.time_le j j_lt).trans le, trace.strain_eq.trans strain_eq.symm,
    trace.steps, trace.near, fun j j_lt v => ?_⟩
  refine (abs_sub_le _ (levelsOf cell v) _).trans ((add_le_add (slow v)
    (trace.near_now j j_lt v)).trans_eq ?_)
  ring

/-- **A change on a condition** is one more. -/
theorem HasSwitched.succ (switched : HasSwitched V t₀ t cell n) (later : t₀ ≤ t)
    {claims : List (Claim (Fin model.names.species ⊕ Fin model.names.properties))}
    (listed : (cell'.mark.strain, claims) ∈ model.switchesOf cell.mark.strain)
    (holds : ∀ claim ∈ claims, claim.Holds (levelsOf cell))
    (levels_eq : levelsOf cell' = levelsOf cell) : HasSwitched V t₀ t cell' (n + 1) := by
  obtain ⟨time, strain, level, trace⟩ := switched
  have before {α : Type} (f : ℕ → α) (a : α) {j : ℕ} (j_lt : j < n) :
      Function.update f n a j = f j := Function.update_of_ne j_lt.ne _ _
  have cases {j : ℕ} (j_lt : j < n + 1) : j < n ∨ j = n := Nat.lt_succ_iff_lt_or_eq.mp j_lt
  refine ⟨Function.update time n t, Function.update strain (n + 1) cell'.mark.strain,
    Function.update level n (levelsOf cell), fun j j_lt => ?_, fun i j le j_lt => ?_,
    fun j j_lt => ?_, Function.update_self .., fun j j_lt => ?_, fun i j le j_lt v => ?_,
    fun j j_lt v => ?_⟩
  · rcases cases j_lt with less | rfl
    · rw [before _ _ less]
      exact trace.le_time j less
    · rwa [Function.update_self]
  · rcases cases j_lt with less | rfl
    · rw [before _ _ less, before _ _ (le.trans_lt less)]
      exact trace.time_mono i j le less
    · rw [Function.update_self]
      rcases le.lt_or_eq with less | rfl
      · rw [before _ _ less]
        exact trace.time_le i less
      · rw [Function.update_self]
  · rcases cases j_lt with less | rfl
    · rw [before _ _ less]
      exact trace.time_le j less
    · rw [Function.update_self]
  · rcases cases j_lt with less | rfl
    · rw [before _ _ less, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact trace.steps j less
    · rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega),
        trace.strain_eq]
      exact ⟨claims, listed, holds⟩
  · rcases cases j_lt with less | rfl
    · simp only [before _ _ less, before _ _ (le.trans_lt less)]
      exact trace.near i j le less v
    · simp only [Function.update_self]
      rcases le.lt_or_eq with less | rfl
      · simp only [before _ _ less]
        exact trace.near_now i less v
      · simp
  · rw [levels_eq]
    rcases cases j_lt with less | rfl
    · simp only [before _ _ less]
      exact trace.near_now j less v
    · simp

/-- **More changes than a cell can go through** in the time `T`, if its levels change at speeds of
at most `V`. -/
noncomputable def mostSwitches (model : Model) (V T : ℝ) : ℕ :=
  model.names.strains * (⌊V * T / model.gap⌋₊ + 1)

/-- **Changes on conditions take time.** -/
theorem HasSwitched.lt_mostSwitches (switched : HasSwitched V t₀ t cell n)
    (unwinds : model.unwinds) (V_nonneg : 0 ≤ V) (later : t₀ ≤ t) (short : t ≤ t₀ + T) :
    n < model.mostSwitches V T := by
  obtain ⟨time, strain, level, trace⟩ := switched
  obtain ⟨S, S_eq⟩ : ∃ S, S = model.names.strains := ⟨_, rfl⟩
  have S_pos : 0 < S := S_eq ▸ cell.mark.strain.pos
  -- the time at which the changes before the one of number `j` are over
  let over (j : ℕ) : ℝ := if j = 0 then t₀ else time (j - 1)
  have over_le {j : ℕ} (j_lt : j < n) : over j ≤ time j := by
    unfold over
    split_ifs with first
    · exact trace.le_time j j_lt
    · exact trace.time_mono _ _ (Nat.sub_le _ _) j_lt
  have each (b : ℕ) (b_le : b * S ≤ n) : b * model.gap ≤ V * (over (b * S) - t₀) := by
    induction b with
    | zero => simp [over]
    | succ b step =>
      have size : (b + 1) * S = b * S + S := by ring
      rw [size] at b_le ⊢
      have within {j : ℕ} (j_lt : j < S) : b * S + j < n := by omega
      choose! claims listed holds using trace.steps
      obtain ⟨i, i_lt, j, j_lt, high, high_mem, low, low_mem, opposed⟩ :=
        exists_opposed unwinds (s := fun j => strain (b * S + j))
          (claims := fun j => claims (b * S + j)) fun j j_lt => listed _ (within (S_eq ▸ j_lt))
      rw [← S_eq] at i_lt j_lt
      have apart := (exists_gap model).choose_spec.2 _ _ _ (listed _ (within i_lt)) _
        (listed _ (within j_lt)) high high_mem low low_mem opposed
      have above := holds _ (within i_lt) high high_mem
      have below := holds _ (within j_lt) low low_mem
      simp only [Claim.isOpposed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at opposed
      obtain ⟨⟨⟨same, is_above⟩, is_below⟩, _⟩ := opposed
      simp only [Claim.Holds, is_above, is_below, ite_true, Bool.false_eq_true, ite_false]
        at above below
      rw [← same] at below
      -- the level has gone from one claim to the other
      have moved : |level (b * S + i) high.of - level (b * S + j) high.of| ≤
          V * (time (b * S + S - 1) - time (b * S)) := by
        have last {j : ℕ} (j_lt : j < S) : time (b * S + j) ≤ time (b * S + S - 1) :=
          trace.time_mono _ _ (by omega) (by omega)
        have first {j : ℕ} (j_lt : j < S) : time (b * S) ≤ time (b * S + j) :=
          trace.time_mono _ _ (by omega) (within j_lt)
        rcases le_total i j with le | le
        · rw [abs_sub_comm]
          exact (trace.near _ _ (by omega) (within j_lt) _).trans
            (mul_le_mul_of_nonneg_left (sub_le_sub (last j_lt) (first i_lt)) V_nonneg)
        · exact (trace.near _ _ (by omega) (within i_lt) _).trans
            (mul_le_mul_of_nonneg_left (sub_le_sub (last i_lt) (first j_lt)) V_nonneg)
      have before := step (by omega)
      have start := mul_le_mul_of_nonneg_left (over_le (within S_pos)) V_nonneg
      have over_eq : over (b * S + S) = time (b * S + S - 1) := ite_eq_right (by omega)
      have gap_le : model.gap ≤ V * (time (b * S + S - 1) - time (b * S)) := by
        refine le_trans ?_ ((le_abs_self _).trans moved)
        change (low.value : ℝ) + model.gap ≤ high.value at apart
        linarith
      rw [over_eq]
      push_cast
      simp only [add_zero] at start
      linarith
  by_contra many
  have le : (⌊V * T / model.gap⌋₊ + 1) * S ≤ n := by
    rw [mul_comm, S_eq]
    exact not_lt.mp many
  have long := each _ le
  have over_le_now : over ((⌊V * T / model.gap⌋₊ + 1) * S) ≤ t := by
    unfold over
    split_ifs
    · exact later
    · have := Nat.mul_pos (Nat.succ_pos ⌊V * T / model.gap⌋₊) S_pos
      exact trace.time_le _ (by omega)
  have whole := mul_le_mul_of_nonneg_left (show over _ - t₀ ≤ T by linarith) V_nonneg
  have less := (div_lt_iff₀ gap_pos).mp (Nat.lt_floor_add_one (V * T / model.gap))
  push_cast at long
  linarith

/-! ### How many events are left to a cell -/

/-- **A cell has `c` events on conditions left** until the time `t₀ + T`, before it divides, dies,
or goes through a random event: changes of its strain, and joints and links that let go. -/
def HasLeft (V t₀ T t : ℝ) (cell : model.names.Cell) (c : ℕ) : Prop :=
  ∃ n, HasSwitched V t₀ t cell n ∧ c + n = model.mostSwitches V T + loosenings cell.mark

/-- **The most that any cell has left.** -/
noncomputable def mostLeft (model : Model) (V T : ℝ) : ℕ := model.mostSwitches V T + 3

/-- No cell has more left. -/
theorem HasLeft.le_mostLeft {c : ℕ} (left : HasLeft V t₀ T t cell c) :
    c ≤ model.mostLeft V T := by
  obtain ⟨n, _, sum⟩ := left
  have := loosenings_le cell.mark
  unfold mostLeft
  omega

/-- A cell of which nothing is known has as many left as any. -/
theorem hasLeft_most (V t₀ T t : ℝ) (cell : model.names.Cell) :
    HasLeft V t₀ T t cell (model.mostSwitches V T + loosenings cell.mark) :=
  ⟨0, .zero, rfl⟩

/-- **While time passes** a cell keeps what it has left. -/
theorem HasLeft.wait {c : ℕ} (left : HasLeft V t₀ T t cell c) (le : t ≤ t')
    (mark_eq : cell'.mark = cell.mark)
    (slow : ∀ v, |levelsOf cell' v - levelsOf cell v| ≤ V * (t' - t)) :
    HasLeft V t₀ T t' cell' c := by
  obtain ⟨n, switched, sum⟩ := left
  exact ⟨n, switched.wait le (congrArg _ mark_eq) slow, by rw [mark_eq, sum]⟩

/-- **An event on a condition that leaves the cell whole** leaves it fewer to come. -/
theorem HasLeft.exists_lt (unwinds : model.unwinds) (V_nonneg : 0 ≤ V) {now : model.Posture}
    {i : now.alive} (later : t₀ ≤ now.t) (short : now.t ≤ t₀ + T)
    (due : (∃ k, 0 ≤ model.margin now i (.change k)) ∨ 0 ≤ model.margin now i .joint ∨
      ∃ up, 0 ≤ model.margin now i (.detach up))
    {c : ℕ} (left : HasLeft V t₀ T now.t (now.cell i) c) :
    ∃ c' < c, HasLeft V t₀ T now.t (model.changed now i) c' := by
  obtain ⟨n, switched, sum⟩ := left
  rcases switches_or_loosens due with ⟨some, le⟩ | ⟨same, less⟩
  · obtain ⟨claims, listed, holds⟩ := exists_switch some
    have next := switched.succ later listed holds rfl
    have := next.lt_mostSwitches unwinds V_nonneg later short
    exact ⟨model.mostSwitches V T + loosenings (model.changed now i).mark - (n + 1), by omega,
      n + 1, next, by omega⟩
  · have next : HasSwitched V t₀ now.t (model.changed now i) n :=
      switched.wait le_rfl same fun v => by
        rw [show levelsOf (model.changed now i) = levelsOf (now.cell i) from rfl]
        simp
    have := next.lt_mostSwitches unwinds V_nonneg later short
    exact ⟨model.mostSwitches V T + loosenings (model.changed now i).mark - n, by omega,
      n, next, by omega⟩

end MicroSimulator.Model
