module

public import MicroSimulator.Coupling.History.History /- IsHistory, Reaches -/
public import Mathlib.Order.WellFounded /- WellFounded.has_min -/

/-!
# One history

From a state that is given, and for given draws, a model does one thing: it moves until an event is
due, the event happens, and it moves on from what the event leaves. `CoupledModel.existsUnique_stop`
concludes that a model reaches exactly one state at each time. What it needs of the model is
`CoupledModel.Proceeds`, five facts about a class of *good* states:

* from a good state there is one solution, for as long as is asked;
* if an event is due at some time, there is a first such time;
* an event leaves a good state;
* and only so many events can follow each other within a given time.

The first two make the next event unique, and the third lets the argument start again from what it
leaves. The last ends it. Without it a model could have infinitely many events in a finite time, and
would reach no state after them.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- A law of change holds for shorter times. -/
theorem Integrates.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T t : ℝ}
    {f rate : ℝ → E} (integrates : Integrates T f rate) (t_mem : t ∈ Icc 0 T) :
    Integrates t f rate :=
  ⟨integrates.integrable_of_mem t_mem,
    fun s s_mem => integrates.eq s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩⟩

namespace CoupledModel

variable {σ κ ξ η M : Type*} [DecidableEq η] {device : Device σ}
  {model : CoupledModel device κ ξ η M}

/-- **A solution is one for shorter times.** -/
theorem IsSolution.mono {T t : ℝ} {start : State device κ ξ η M}
    {motion : Motion device κ ξ η M start.alive} (solves : model.IsSolution T start motion)
    (t_mem : t ∈ Icc 0 T) : model.IsSolution t start motion := by
  have part : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right t_mem.2
  exact
    { cell_start := solves.cell_start
      c_start := solves.c_start
      mark := fun s s_mem => solves.mark s (part s_mem)
      chances := fun s s_mem => solves.chances s (part s_mem)
      radius := fun s s_mem => solves.radius s (part s_mem)
      rod_x := fun s s_mem => solves.rod_x s (part s_mem)
      rod_p := fun s s_mem => solves.rod_p s (part s_mem)
      rod_r := fun s s_mem => solves.rod_r s (part s_mem)
      rod_l := fun s s_mem => solves.rod_l s (part s_mem)
      C_nonneg := fun s s_mem => solves.C_nonneg s (part s_mem)
      contact := fun s s_mem => solves.contact s (part s_mem)
      flow := solves.flow.mono fun _ law s_mem => law (part s_mem)
      moves := fun i => (solves.moves i).mono t_mem
      turns := fun i => (solves.turns i).mono t_mem
      elongates := fun i => (solves.elongates i).mono t_mem
      yields := fun i => (solves.yields i).mono t_mem
      expresses := fun i s => (solves.expresses i s).mono t_mem
      species_nonneg := fun s s_mem => solves.species_nonneg s (part s_mem)
      waits := fun i sort => (solves.waits i sort).mono t_mem
      c_continuous := fun k => (solves.c_continuous k).mono part
      square_integrable := fun k => (solves.square_integrable k).mono_measure
        (Measure.restrict_mono part le_rfl)
      c_mem := fun k => (solves.c_mem k).mono fun _ law s_mem => law (part s_mem)
      c_nonneg := fun k s s_mem => solves.c_nonneg k s (part s_mem)
      c_bounded := fun k => (solves.c_bounded k).imp fun _ le s s_mem => le s (part s_mem)
      transports := fun k φ test => (solves.transports k φ test).mono t_mem }

/-- **What makes a model go on** from the states that are *good*, for given draws. -/
structure Proceeds (model : CoupledModel device κ ξ η M) (draws : Draws η)
    (Good : State device κ ξ η M → Prop) : Prop where
  /-- there is a solution for as long as is asked -/
  exists_isSolution : ∀ start, Good start → ∀ T, 0 ≤ T →
    ∃ motion, model.IsSolution T start motion
  /-- there is only one -/
  posture_eq : ∀ start, Good start → ∀ T motion motion', model.IsSolution T start motion →
    model.IsSolution T start motion' →
      ∀ t ∈ Icc 0 T, motion.posture start.t t = motion'.posture start.t t
  /-- the times at which an event is due are closed -/
  isClosed_due : ∀ start, Good start → ∀ T motion, 0 ≤ T → model.IsSolution T start motion →
    IsClosed {t ∈ Icc 0 T | ∃ i, model.events.IsDue draws (motion.posture start.t t) i}
  /-- an event leaves a good state, and takes no time -/
  jump : ∀ start, Good start → ∀ T motion, 0 ≤ T → model.IsSolution T start motion →
    ∀ i, model.events.IsNext draws (motion.posture start.t T) i →
      Good (model.events.after draws (motion.posture start.t T) i) ∧
        (model.events.after draws (motion.posture start.t T) i).t = start.t + T
  /-- only so many events follow each other within a time -/
  exists_card_le : ∀ start, Good start → ∀ T, ∃ most : ℕ, ∀ N stretch,
    model.IsJoined draws start N stretch →
      ∑ j ∈ Finset.range (N + 1), (stretch j).length ≤ T → N ≤ most

namespace Proceeds

variable {draws : Draws η} {Good : State device κ ξ η M → Prop}
  (proceeds : model.Proceeds draws Good)
  {start : State device κ ξ η M} {N : ℕ} {stretch : ℕ → Stretch device κ ξ η M}
include proceeds

/-- The stretches start from good states, each when the ones before it are over. -/
theorem good_start (good : Good start) (joined : model.IsJoined draws start N stretch) :
    ∀ j ≤ N, Good (stretch j).start ∧
      (stretch j).start.t = start.t + ∑ i ∈ Finset.range j, (stretch i).length := by
  intro j
  induction j with
  | zero => exact fun _ => by simpa [joined.starts] using good
  | succ j step =>
    intro j_lt
    obtain ⟨before, time⟩ := step (Nat.le_of_succ_le j_lt)
    obtain ⟨i, next, start_eq⟩ := joined.jumps j j_lt
    obtain ⟨after, jump_time⟩ := proceeds.jump _ before _ _
      (joined.length_nonneg j (Nat.le_of_succ_le j_lt)) (joined.solves j (Nat.le_of_succ_le j_lt))
        i next
    rw [start_eq, Finset.sum_range_succ, ← add_assoc, ← time]
    exact ⟨after, jump_time⟩

/-- **Where an event is due there is a first time** at which one is. -/
theorem exists_first (good : Good start) {T : ℝ} (T_nonneg : 0 ≤ T)
    {motion : Motion device κ ξ η M start.alive} (solves : model.IsSolution T start motion)
    (some : ∃ t ∈ Icc 0 T, ∃ i, model.events.IsDue draws (motion.posture start.t t) i) :
    ∃ t ∈ Icc 0 T, (∃ i, model.events.IsNext draws (motion.posture start.t t) i) ∧
      ∀ s ∈ Ico 0 t, ∀ i, ¬ model.events.IsDue draws (motion.posture start.t s) i := by
  have compact := isCompact_Icc.of_isClosed_subset
    (proceeds.isClosed_due start good T motion T_nonneg solves) (sep_subset _ _)
  obtain ⟨t, ⟨t_mem, due⟩, first⟩ := compact.exists_isLeast some
  refine ⟨t, t_mem, ?_, fun s s_mem i due => ?_⟩
  · have order : WellFounded ((· < ·) : start.alive → start.alive → Prop) := wellFounded_lt
    obtain ⟨i, i_due, least⟩ := order.has_min
      {i : start.alive | model.events.IsDue draws (motion.posture start.t t) i} due
    exact ⟨i, i_due, fun j before j_due => least j j_due before⟩
  · exact not_lt.mpr (first ⟨⟨s_mem.1, s_mem.2.le.trans t_mem.2⟩, i, due⟩) s_mem.2

omit proceeds in
/-- A run whose last stretch is replaced. -/
private theorem isRun_replace (run : model.IsRun draws start N stretch)
    {motion : Motion device κ ξ η M (stretch N).start.alive} {T : ℝ} (T_nonneg : 0 ≤ T)
    (solves : model.IsSolution T (stretch N).start motion)
    (quiet : ∀ s ∈ Ico 0 T, ∀ i,
      ¬ model.events.IsDue draws (motion.posture (stretch N).start.t s) i) :
    model.IsRun draws start N (Function.update stretch N ⟨(stretch N).start, T, motion⟩) := by
  have start_eq (j : ℕ) : (Function.update stretch N ⟨(stretch N).start, T, motion⟩ j).start =
      (stretch j).start := by
    rcases eq_or_ne j N with rfl | other
    · rw [Function.update_self]
    · rw [Function.update_of_ne other]
  refine ⟨⟨(start_eq 0).trans run.starts, fun j j_le => ?_, fun j j_le => ?_, fun j j_lt => ?_⟩,
    fun j j_le => ?_⟩
  · rcases eq_or_ne j N with rfl | other
    · rw [Function.update_self]
      exact T_nonneg
    · rw [Function.update_of_ne other]
      exact run.length_nonneg j j_le
  · rcases eq_or_ne j N with rfl | other
    · rw [Function.update_self]
      exact solves
    · rw [Function.update_of_ne other]
      exact run.solves j j_le
  · rw [Function.update_of_ne j_lt.ne, start_eq]
    exact run.jumps j j_lt
  · rcases eq_or_ne j N with rfl | other
    · rw [Function.update_self]
      exact quiet
    · rw [Function.update_of_ne other]
      exact run.quiet j j_le

omit proceeds [DecidableEq η] in
/-- A sum over stretches does not see a stretch that is replaced later. -/
private theorem sum_replace (new : Stretch device κ ξ η M) :
    ∑ j ∈ Finset.range N, (Function.update stretch N new j).length =
      ∑ j ∈ Finset.range N, (stretch j).length :=
  Finset.sum_congr rfl fun j j_mem => by
    rw [Function.update_of_ne (Finset.mem_range.mp j_mem).ne]

/-- **A model that goes on has a history** up to every later time. -/
theorem exists_isHistory (good : Good start) {T : ℝ} (later : start.t ≤ T) :
    ∃ N stretch, model.IsHistory draws start T N stretch := by
  by_contra none
  push Not at none
  -- without one, there are runs of any number of events that have just ended
  have endless : ∀ N, ∃ stretch, model.IsRun draws start N stretch ∧ (stretch N).length = 0 ∧
      start.t + ∑ j ∈ Finset.range N, (stretch j).length ≤ T := by
    intro N
    induction N with
    | zero =>
      obtain ⟨motion, solves⟩ := proceeds.exists_isSolution start good 0 le_rfl
      exact ⟨fun _ => ⟨start, 0, motion⟩, ⟨⟨rfl, fun _ _ => le_rfl, fun _ _ => solves,
        fun _ j_lt => absurd j_lt (Nat.not_lt_zero _)⟩, by simp⟩, rfl, by simpa using later⟩
    | succ N step =>
      obtain ⟨stretch, run, _, short⟩ := step
      obtain ⟨here, time⟩ := proceeds.good_start good run.toIsJoined N le_rfl
      have rest_nonneg : 0 ≤ T - (stretch N).start.t := by rw [time]; linarith
      obtain ⟨motion, solves⟩ := proceeds.exists_isSolution _ here _ rest_nonneg
      by_cases some : ∃ t ∈ Icc 0 (T - (stretch N).start.t), ∃ i,
          model.events.IsDue draws (motion.posture (stretch N).start.t t) i
      · obtain ⟨t, t_mem, ⟨i, next⟩, quiet⟩ := proceeds.exists_first here rest_nonneg solves some
        have solves := solves.mono t_mem
        set before := Function.update stretch N ⟨(stretch N).start, t, motion⟩ with before_eq
        have run := isRun_replace run t_mem.1 solves quiet
        have last : before N = ⟨(stretch N).start, t, motion⟩ := Function.update_self ..
        obtain ⟨after, _⟩ := proceeds.jump _ here t motion t_mem.1 solves i next
        obtain ⟨motion', solves'⟩ := proceeds.exists_isSolution _ after 0 le_rfl
        have keep {j : ℕ} (j_le : j ≤ N) :
            Function.update before (N + 1) ⟨_, 0, motion'⟩ j = before j :=
          Function.update_of_ne (Nat.lt_succ_of_le j_le).ne _ _
        refine ⟨Function.update before (N + 1) ⟨_, 0, motion'⟩, ⟨⟨?_, fun j j_le => ?_,
          fun j j_le => ?_, fun j j_lt => ?_⟩, fun j j_le => ?_⟩, ?_, ?_⟩
        · rw [keep (Nat.zero_le N)]
          exact run.starts
        · rcases Nat.le_succ_iff.mp j_le with j_le | rfl
          · rw [keep j_le]
            exact run.length_nonneg j j_le
          · rw [Function.update_self]
        · rcases Nat.le_succ_iff.mp j_le with j_le | rfl
          · rw [keep j_le]
            exact run.solves j j_le
          · rw [Function.update_self]
            exact solves'
        · rcases Nat.lt_succ_iff_lt_or_eq.mp j_lt with j_lt | rfl
          · rw [keep j_lt.le, keep j_lt]
            exact run.jumps j j_lt
          · rw [keep le_rfl, Function.update_self, last]
            exact ⟨i, next, rfl⟩
        · rcases Nat.le_succ_iff.mp j_le with j_le | rfl
          · rw [keep j_le]
            exact run.quiet j j_le
          · rw [Function.update_self]
            simp
        · rw [Function.update_self]
        · rw [sum_replace, Finset.sum_range_succ, before_eq, sum_replace, Function.update_self]
          have := t_mem.2
          rw [time] at this
          change start.t + (_ + t) ≤ T
          linarith
      · push Not at some
        refine absurd ?_ (none N (Function.update stretch N
          ⟨(stretch N).start, T - (stretch N).start.t, motion⟩))
        refine ⟨isRun_replace run rest_nonneg solves fun s s_mem => some s ⟨s_mem.1, s_mem.2.le⟩,
          ?_, ?_⟩
        · rw [Function.update_self]
          change (stretch N).start.t + (T - (stretch N).start.t) = T
          ring
        · rw [Function.update_self]
          exact some _ ⟨rest_nonneg, le_rfl⟩
  obtain ⟨most, le⟩ := proceeds.exists_card_le start good (T - start.t)
  obtain ⟨stretch, run, zero, short⟩ := endless (most + 1)
  have := le (most + 1) stretch run.toIsJoined (by
    rw [Finset.sum_range_succ, zero, add_zero]
    linarith)
  omega

/-! ### There is only one -/

/-- Two runs that start a stretch from the same state are in the same posture for as long as both
last. -/
private theorem posture_eq_of_start {stretch stretch' : Stretch device κ ξ η M}
    (good : Good stretch.start) (same : stretch.start = stretch'.start)
    (solves : model.IsSolution stretch.length stretch.start stretch.motion)
    (solves' : model.IsSolution stretch'.length stretch'.start stretch'.motion) {t : ℝ}
    (t_mem : t ∈ Icc 0 stretch.length) (t_mem' : t ∈ Icc 0 stretch'.length) :
    stretch.posture t = stretch'.posture t := by
  obtain ⟨start, length, motion⟩ := stretch
  obtain ⟨start', length', motion'⟩ := stretch'
  obtain rfl : start = start' := same
  exact proceeds.posture_eq _ good t motion motion' (solves.mono t_mem) (solves'.mono t_mem') t
    ⟨t_mem.1, le_rfl⟩

omit proceeds in
/-- At most one event is next. -/
theorem _root_.MicroSimulator.Events.IsNext.unique {now : Posture device κ ξ η M} {i j : now.alive}
    (hi : model.events.IsNext draws now i) (hj : model.events.IsNext draws now j) : i = j := by
  rcases lt_trichotomy i j with before | same | after
  · exact absurd hi.1 (hj.2 i before)
  · exact same
  · exact absurd hj.1 (hi.2 j after)

variable {N' : ℕ} {stretch' : ℕ → Stretch device κ ξ η M} {T : ℝ}

/-- When a stretch of a history ends, an event is due or the time is over. -/
private theorem not_lt_length (good : Good start)
    (history : model.IsHistory draws start T N stretch)
    (history' : model.IsHistory draws start T N' stretch') {j : ℕ} (j_le : j ≤ N) (j_le' : j ≤ N')
    (same : (stretch j).start = (stretch' j).start) :
    ¬ (stretch j).length < (stretch' j).length := by
  intro shorter
  have here := (proceeds.good_start good history.toIsJoined j j_le).1
  have length_nonneg := history.length_nonneg j j_le
  have posture := proceeds.posture_eq_of_start here same (history.solves j j_le)
    (history'.solves j j_le') ⟨length_nonneg, le_rfl⟩ ⟨length_nonneg, shorter.le⟩
  have quiet := history'.quiet j j_le' (stretch j).length ⟨length_nonneg, shorter⟩
  rcases j_le.lt_or_eq with j_lt | rfl
  · obtain ⟨i, next, _⟩ := history.jumps j j_lt
    generalize (stretch j).posture (stretch j).length = now at *
    subst posture
    exact quiet i next.1
  · -- the first history is over, and the second goes on
    have ends := history.ends
    have time' := (proceeds.good_start good history'.toIsJoined N' le_rfl).2
    have time := (proceeds.good_start good history'.toIsJoined j j_le').2
    have whole : ∑ i ∈ Finset.range (j + 1), (stretch' i).length ≤
        ∑ i ∈ Finset.range (N' + 1), (stretch' i).length :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ j_le'))
        fun i i_mem _ => history'.length_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp i_mem))
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at whole
    have ends' := history'.ends
    change (stretch j).start.t + (stretch j).length = T at ends
    change (stretch' N').start.t + (stretch' N').length = T at ends'
    rw [same] at ends
    linarith

/-- **Two histories up to a time have the same stretches.** -/
private theorem start_eq (good : Good start) (history : model.IsHistory draws start T N stretch)
    (history' : model.IsHistory draws start T N' stretch') :
    ∀ j ≤ N, j ≤ N' → (stretch j).start = (stretch' j).start ∧
      (stretch j).length = (stretch' j).length := by
  intro j
  have lengths {j : ℕ} (j_le : j ≤ N) (j_le' : j ≤ N')
      (same : (stretch j).start = (stretch' j).start) : (stretch j).length = (stretch' j).length :=
    le_antisymm (not_lt.mp (proceeds.not_lt_length good history' history j_le' j_le same.symm))
      (not_lt.mp (proceeds.not_lt_length good history history' j_le j_le' same))
  induction j with
  | zero => exact fun j_le j_le' =>
      have same := history.starts.trans history'.starts.symm
      ⟨same, lengths j_le j_le' same⟩
  | succ j step =>
    intro j_lt j_lt'
    have j_le := Nat.le_of_succ_le j_lt
    have j_le' := Nat.le_of_succ_le j_lt'
    obtain ⟨same, length_eq⟩ := step j_le j_le'
    have length_nonneg := history.length_nonneg j j_le
    have posture := proceeds.posture_eq_of_start
      (proceeds.good_start good history.toIsJoined j j_le).1 same (history.solves j j_le)
        (history'.solves j j_le') ⟨length_nonneg, le_rfl⟩ ⟨length_nonneg, length_eq.le⟩
    obtain ⟨i, next, start_eq⟩ := history.jumps j j_lt
    obtain ⟨i', next', start_eq'⟩ := history'.jumps j j_lt'
    rw [← length_eq] at next' start_eq'
    generalize (stretch j).posture (stretch j).length = now at *
    subst posture
    obtain rfl := next.unique next'
    have same := start_eq.trans start_eq'.symm
    exact ⟨same, lengths j_lt j_lt' same⟩

/-- **Two histories up to a time have as many events.** -/
private theorem not_lt_card (good : Good start) (history : model.IsHistory draws start T N stretch)
    (history' : model.IsHistory draws start T N' stretch') : ¬ N < N' := by
  intro fewer
  obtain ⟨same, length_eq⟩ := proceeds.start_eq good history history' N le_rfl fewer.le
  have length_nonneg := history.length_nonneg N le_rfl
  have posture := proceeds.posture_eq_of_start
    (proceeds.good_start good history.toIsJoined N le_rfl).1 same (history.solves N le_rfl)
      (history'.solves N fewer.le) ⟨length_nonneg, le_rfl⟩ ⟨length_nonneg, length_eq.le⟩
  obtain ⟨i, next, _⟩ := history'.jumps N fewer
  have settled := history.settled
  rw [← length_eq] at next
  rw [posture] at settled
  exact settled i next.1

/-- **A model that goes on reaches one state** at every later time. -/
theorem existsUnique_stop (good : Good start) (later : start.t ≤ T) :
    ∃! stop, model.Reaches draws start T stop := by
  obtain ⟨N, stretch, history⟩ := proceeds.exists_isHistory good later
  refine ⟨_, ⟨N, stretch, history, rfl⟩, ?_⟩
  rintro _ ⟨N', stretch', history', rfl⟩
  obtain rfl : N' = N := le_antisymm
    (not_lt.mp (proceeds.not_lt_card good history history'))
    (not_lt.mp (proceeds.not_lt_card good history' history))
  obtain ⟨same, length_eq⟩ := proceeds.start_eq good history history' N' le_rfl le_rfl
  have length_nonneg := history.length_nonneg N' le_rfl
  have posture := proceeds.posture_eq_of_start
    (proceeds.good_start good history.toIsJoined N' le_rfl).1 same (history.solves N' le_rfl)
      (history'.solves N' le_rfl) ⟨length_nonneg, le_rfl⟩ ⟨length_nonneg, length_eq.le⟩
  unfold Stretch.stop
  rw [posture, length_eq]

end Proceeds

end CoupledModel

end MicroSimulator
