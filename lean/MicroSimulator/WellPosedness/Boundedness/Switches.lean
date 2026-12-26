module

public import MicroSimulator.Document.Meaning.Counts /- exists_switch, levelsOf -/

/-!
# How often a cell changes its strain on conditions

Conditions may lead a cell from one strain to another and back, but two that lie on such a loop have
opposed claims, as `Document.Check.Loops` says. One puts a weighted sum above a number and the other
puts it below a lesser one. What is summed follows the levels of the cell without a jump. These are
its species and properties, its place, biomass, length, and radius, and the signals that it reads.
What it reads may change at any speed, so the argument goes by *traits* of the cell that change at
speeds of at most `V`. A `Model.Watch` is a choice of traits which tell opposed claims apart: one of
them differs by at least some `δ` between two cells of which opposed claims hold. So a cell needs at
least the time `δ / V` for as many changes as there are strains. `Watched` finds such traits.

`Model.HasSwitched` says that a cell has gone through `n` changes on conditions since the time `t₀`,
one after the other. It holds for no changes at all, it is kept while time passes, and one more
change adds one. `Model.HasSwitched.lt_mostSwitches` bounds their number.

`Model.HasLeft` turns this around, and counts how many events on conditions are left to a cell that
stays whole: the changes of strain that it has not gone through, and what can still let go of it,
`Model.loosenings`. Each such event leaves it fewer, `Model.HasLeft.exists_lt`.
-/

@[expose] public section

namespace MicroSimulator.Model

open Document MeasureTheory

variable {model : Model}

/-- **Traits by which a cell is watched**, which tell opposed claims apart. -/
structure Watch (model : Model) where
  /-- the names of the traits -/
  Trait : Type
  /-- the traits of a cell in the signals around it -/
  trait : (Fin model.names.signals → Lp ℝ 2 model.device.volume) → model.names.Cell → Trait → ℝ
  /-- levels that a cell with some traits may have -/
  Shows : (model.names.Level → ℝ) → (Trait → ℝ) → Prop
  /-- by how much the traits differ where opposed claims hold -/
  gap : ℝ
  /-- they do differ -/
  gap_pos : 0 < gap
  /-- one of them does by so much -/
  apart : ∀ {level level' τ τ'}, Shows level τ → Shows level' τ' →
    ∀ s s', ∀ change ∈ model.switchesOf s, ∀ change' ∈ model.switchesOf s',
      ∀ high ∈ change.2, ∀ low ∈ change'.2, high.isOpposed low →
        high.Holds level → low.Holds level' → ∃ v, gap ≤ |τ v - τ' v|
  /-- a change of strain, and joints and links that let go, leave the traits as they are -/
  keeps : ∀ (now : model.Posture) (i : now.alive) c, trait c (model.changed now i) =
    trait c (now.cell i)

/-- **Changes on conditions since the time `t₀`**: their times, the strains before and after them,
and the traits with which they happened, of a cell whose traits change at speeds of at most `V`. The
time is `t`, and the cell is now of the strain `s` and has the traits `now`. -/
structure IsTrace (watch : model.Watch) (V t₀ t : ℝ) (s : Fin model.names.strains)
    (now : watch.Trait → ℝ) (n : ℕ) (time : ℕ → ℝ) (strain : ℕ → Fin model.names.strains)
    (trait : ℕ → watch.Trait → ℝ) : Prop where
  /-- no change is before `t₀` -/
  le_time : ∀ j < n, t₀ ≤ time j
  /-- each comes after the one before, or at the same instant -/
  time_mono : ∀ i j, i ≤ j → j < n → time i ≤ time j
  /-- none is still to come -/
  time_le : ∀ j < n, time j ≤ t
  /-- the last leads to the strain of the cell -/
  strain_eq : strain n = s
  /-- each is one that the document lists, and its condition holds -/
  steps : ∀ j < n, ∃ claims, (strain (j + 1), claims) ∈ model.switchesOf (strain j) ∧
    ∃ level, watch.Shows level (trait j) ∧ ∀ claim ∈ claims, claim.Holds level
  /-- the traits change slowly from one to another -/
  near : ∀ i j, i ≤ j → j < n → ∀ v, |trait j v - trait i v| ≤ V * (time j - time i)
  /-- and from each to now -/
  near_now : ∀ j < n, ∀ v, |now v - trait j v| ≤ V * (t - time j)

/-- **A cell has gone through `n` changes on conditions** since the time `t₀`. -/
def HasSwitched (watch : model.Watch) (V t₀ t : ℝ) (s : Fin model.names.strains)
    (now : watch.Trait → ℝ) (n : ℕ) : Prop :=
  ∃ time strain trait, IsTrace watch V t₀ t s now n time strain trait

variable {watch : model.Watch} {V t₀ t t' T : ℝ} {s s' : Fin model.names.strains}
  {now now' : watch.Trait → ℝ} {n : ℕ}

/-- Any cell has gone through none. -/
theorem HasSwitched.zero : HasSwitched watch V t₀ t s now 0 :=
  ⟨fun _ => t₀, fun _ => s, fun _ => now, by simp, by simp, by simp, rfl,
    by simp, by simp, by simp⟩

/-- **While time passes** a cell goes through no more. -/
theorem HasSwitched.wait (switched : HasSwitched watch V t₀ t s now n) (le : t ≤ t')
    (slow : ∀ v, |now' v - now v| ≤ V * (t' - t)) : HasSwitched watch V t₀ t' s now' n := by
  obtain ⟨time, strain, trait, trace⟩ := switched
  refine ⟨time, strain, trait, trace.le_time, trace.time_mono,
    fun j j_lt => (trace.time_le j j_lt).trans le, trace.strain_eq,
    trace.steps, trace.near, fun j j_lt v => ?_⟩
  refine (abs_sub_le _ (now v) _).trans ((add_le_add (slow v)
    (trace.near_now j j_lt v)).trans_eq ?_)
  ring

/-- **A change on a condition** is one more. -/
theorem HasSwitched.succ (switched : HasSwitched watch V t₀ t s now n) (later : t₀ ≤ t)
    {claims : List model.names.Claim} (listed : (s', claims) ∈ model.switchesOf s)
    {level : model.names.Level → ℝ} (shows : watch.Shows level now)
    (holds : ∀ claim ∈ claims, claim.Holds level) : HasSwitched watch V t₀ t s' now (n + 1) := by
  obtain ⟨time, strain, trait, trace⟩ := switched
  have before {α : Type} (f : ℕ → α) (a : α) {j : ℕ} (j_lt : j < n) :
      Function.update f n a j = f j := Function.update_of_ne j_lt.ne _ _
  have cases {j : ℕ} (j_lt : j < n + 1) : j < n ∨ j = n := Nat.lt_succ_iff_lt_or_eq.mp j_lt
  refine ⟨Function.update time n t, Function.update strain (n + 1) s',
    Function.update trait n now, fun j j_lt => ?_, fun i j le j_lt => ?_,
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
      exact ⟨claims, listed, level, shows, holds⟩
  · rcases cases j_lt with less | rfl
    · simp only [before _ _ less, before _ _ (le.trans_lt less)]
      exact trace.near i j le less v
    · simp only [Function.update_self]
      rcases le.lt_or_eq with less | rfl
      · simp only [before _ _ less]
        exact trace.near_now i less v
      · simp
  · rcases cases j_lt with less | rfl
    · simp only [before _ _ less]
      exact trace.near_now j less v
    · simp

/-- **More changes than a cell can go through** in the time `T`, if its traits change at speeds of
at most `V`. -/
noncomputable def mostSwitches (watch : model.Watch) (V T : ℝ) : ℕ :=
  model.names.strains * (⌊V * T / watch.gap⌋₊ + 1)

/-- **Changes on conditions take time.** -/
theorem HasSwitched.lt_mostSwitches (switched : HasSwitched watch V t₀ t s now n)
    (unwinds : model.unwinds) (V_nonneg : 0 ≤ V) (later : t₀ ≤ t) (short : t ≤ t₀ + T) :
    n < mostSwitches watch V T := by
  obtain ⟨time, strain, trait, trace⟩ := switched
  obtain ⟨S, S_eq⟩ : ∃ S, S = model.names.strains := ⟨_, rfl⟩
  have S_pos : 0 < S := S_eq ▸ s.pos
  -- the time at which the changes before the one of number `j` are over
  let over (j : ℕ) : ℝ := if j = 0 then t₀ else time (j - 1)
  have over_le {j : ℕ} (j_lt : j < n) : over j ≤ time j := by
    unfold over
    split_ifs with first
    · exact trace.le_time j j_lt
    · exact trace.time_mono _ _ (Nat.sub_le _ _) j_lt
  have each (b : ℕ) (b_le : b * S ≤ n) : b * watch.gap ≤ V * (over (b * S) - t₀) := by
    induction b with
    | zero => simp [over]
    | succ b step =>
      have size : (b + 1) * S = b * S + S := by ring
      rw [size] at b_le ⊢
      have within {j : ℕ} (j_lt : j < S) : b * S + j < n := by omega
      choose! claims listed level shows holds using trace.steps
      obtain ⟨i, i_lt, j, j_lt, high, high_mem, low, low_mem, opposed⟩ :=
        exists_opposed unwinds (s := fun j => strain (b * S + j))
          (claims := fun j => claims (b * S + j)) fun j j_lt => listed _ (within (S_eq ▸ j_lt))
      rw [← S_eq] at i_lt j_lt
      -- a trait has changed by the gap
      obtain ⟨v, moved⟩ : ∃ v, watch.gap ≤ |trait (b * S + i) v - trait (b * S + j) v| :=
        watch.apart (shows _ (within i_lt)) (shows _ (within j_lt)) _ _ _ (listed _ (within i_lt))
          _ (listed _ (within j_lt)) high high_mem low low_mem opposed
            (holds _ (within i_lt) high high_mem) (holds _ (within j_lt) low low_mem)
      have slow : |trait (b * S + i) v - trait (b * S + j) v| ≤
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
      have gap_le := moved.trans slow
      rw [over_eq]
      push_cast
      simp only [add_zero] at start
      linarith
  by_contra many
  have le : (⌊V * T / watch.gap⌋₊ + 1) * S ≤ n := by
    rw [mul_comm, S_eq]
    exact not_lt.mp many
  have long := each _ le
  have over_le_now : over ((⌊V * T / watch.gap⌋₊ + 1) * S) ≤ t := by
    unfold over
    split_ifs
    · exact later
    · have := Nat.mul_pos (Nat.succ_pos ⌊V * T / watch.gap⌋₊) S_pos
      exact trace.time_le _ (by omega)
  have whole := mul_le_mul_of_nonneg_left (show over _ - t₀ ≤ T by linarith) V_nonneg
  have less := (div_lt_iff₀ watch.gap_pos).mp (Nat.lt_floor_add_one (V * T / watch.gap))
  push_cast at long
  linarith

/-! ### How many events are left to a cell -/

/-- **A cell has `c` events on conditions left** until the time `t₀ + T`, before it divides, dies,
or goes through a random event: changes of its strain, and joints and links that let go. -/
def HasLeft (watch : model.Watch) (V t₀ T t : ℝ) (mark : Mark model.names)
    (now : watch.Trait → ℝ) (c : ℕ) : Prop :=
  ∃ n, HasSwitched watch V t₀ t mark.strain now n ∧
    c + n = mostSwitches watch V T + loosenings mark

/-- **The most that any cell has left.** -/
noncomputable def mostLeft (watch : model.Watch) (V T : ℝ) : ℕ := mostSwitches watch V T + 3

/-- No cell has more left. -/
theorem HasLeft.le_mostLeft {mark : Mark model.names} {c : ℕ}
    (left : HasLeft watch V t₀ T t mark now c) : c ≤ mostLeft watch V T := by
  obtain ⟨n, _, sum⟩ := left
  have := loosenings_le mark
  unfold mostLeft
  omega

/-- A cell of which nothing is known has as many left as any. -/
theorem hasLeft_most (watch : model.Watch) (V t₀ T t : ℝ) (mark : Mark model.names)
    (now : watch.Trait → ℝ) :
    HasLeft watch V t₀ T t mark now (mostSwitches watch V T + loosenings mark) :=
  ⟨0, .zero, rfl⟩

/-- **While time passes** a cell keeps what it has left. -/
theorem HasLeft.wait {mark : Mark model.names} {c : ℕ}
    (left : HasLeft watch V t₀ T t mark now c) (le : t ≤ t')
    (slow : ∀ v, |now' v - now v| ≤ V * (t' - t)) : HasLeft watch V t₀ T t' mark now' c := by
  obtain ⟨n, switched, sum⟩ := left
  exact ⟨n, switched.wait le slow, sum⟩

/-- **An event on a condition that leaves the cell whole** leaves it fewer to come. -/
theorem HasLeft.exists_lt (unwinds : model.unwinds) (V_nonneg : 0 ≤ V) {now : model.Posture}
    {i : now.alive} (later : t₀ ≤ now.t) (short : now.t ≤ t₀ + T)
    (shows : watch.Shows (levelsOf (model.reading now i)) (watch.trait now.c (now.cell i)))
    (due : (∃ k, 0 ≤ model.margin now i (.change k)) ∨ 0 ≤ model.margin now i .joint ∨
      ∃ up, 0 ≤ model.margin now i (.detach up)) {c : ℕ}
    (left : HasLeft watch V t₀ T now.t (now.cell i).mark (watch.trait now.c (now.cell i)) c) :
    ∃ c' < c, HasLeft watch V t₀ T now.t (model.changed now i).mark
      (watch.trait now.c (model.changed now i)) c' := by
  obtain ⟨n, switched, sum⟩ := left
  rw [watch.keeps now i]
  rcases switches_or_loosens due with ⟨some, le⟩ | ⟨same, less⟩
  · obtain ⟨claims, listed, holds⟩ := exists_switch some
    have next := switched.succ later listed shows holds
    have := next.lt_mostSwitches unwinds V_nonneg later short
    exact ⟨mostSwitches watch V T + loosenings (model.changed now i).mark - (n + 1), by omega,
      n + 1, next, by omega⟩
  · have := switched.lt_mostSwitches unwinds V_nonneg later short
    exact ⟨mostSwitches watch V T + loosenings (model.changed now i).mark - n, by omega,
      n, by rwa [same], by omega⟩

end MicroSimulator.Model
