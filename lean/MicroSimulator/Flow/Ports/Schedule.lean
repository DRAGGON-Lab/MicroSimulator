module

public import Mathlib.Basic.Real.Basic /- ℝ -/
public import Mathlib.Topology.Algebra.Order.Field /- continuity of a line -/
public import Mathlib.Topology.Instances.Real.Lemmas /- the topology of ℝ -/
public import Mathlib.Topology.Order.OrderClosed /- closed intervals are closed -/
public import Mathlib.Tactic.FunProp /- fun_prop -/
public import Mathlib.Tactic.Linarith /- linarith -/
public import Mathlib.Tactic.Ring /- ring -/

/-!
# Ports that change over time

What a port holds, a speed or a pressure, can follow a *schedule*: a list of increasing times with
one value for each. Until the first listed time the port holds what it states. From then on a held
schedule keeps each value until the next time, and a ramped one goes from value to value along
straight lines. Both keep the last value for ever.

So a schedule takes each listed value at its listed time, and a ramp never leaves the range of the
two values it runs between and has no jump once it has begun.

The flow at any time is a combination of flows solved once, by `Superposition`, with what the ports
hold then as the weights.
-/

@[expose] public section

namespace MicroSimulator

/-- **The listed times a time has reached**, `#{i < n | times i ≤ time}`. -/
noncomputable def schedulePassed (n : ℕ) (times : ℕ → ℝ) (time : ℝ) : ℕ :=
  ((Finset.range n).filter fun i => times i ≤ time).card

/-- **The value of a schedule at a time**, from the value it starts with, the `n` listed times and
values, and whether it ramps. -/
noncomputable def scheduled (initial : ℝ) (n : ℕ) (times values : ℕ → ℝ) (ramp : Bool)
    (time : ℝ) : ℝ :=
  let passed := schedulePassed n times time
  if passed = 0 then initial
  else if ramp = false ∨ passed = n then values (passed - 1)
  else values (passed - 1) + (values passed - values (passed - 1)) *
    ((time - times (passed - 1)) / (times passed - times (passed - 1)))

variable {initial time : ℝ} {n i : ℕ} {times values : ℕ → ℝ} {ramp : Bool}

/-- The count of the times reached is `k` where exactly the first `k` listed times are reached. -/
theorem schedulePassed_eq {k : ℕ} (k_le : k ≤ n) (reached : ∀ j, j < k → times j ≤ time)
    (ahead : ∀ j, k ≤ j → j < n → time < times j) : schedulePassed n times time = k := by
  have same : ((Finset.range n).filter fun j => times j ≤ time) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j_lt, j_reached⟩
      by_contra not_lt
      exact absurd j_reached (not_le.mpr (ahead j (Nat.le_of_not_lt not_lt) j_lt))
    · intro j_lt
      exact ⟨j_lt.trans_le k_le, reached j j_lt⟩
  rw [schedulePassed, same, Finset.card_range]

/-- From `times i` until the next listed time, an increasing schedule has reached `i + 1` times. -/
theorem schedulePassed_of_mem (increasing : StrictMonoOn times (Set.Iio n)) (i_lt : i < n)
    (reached : times i ≤ time) (ahead : i + 1 < n → time < times (i + 1)) :
    schedulePassed n times time = i + 1 := by
  refine schedulePassed_eq i_lt (fun j j_lt => ?_) (fun j le_j j_lt => ?_)
  · have ordered := increasing.monotoneOn (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr i_lt)
      (Nat.lt_succ_iff.mp j_lt)
    exact ordered.trans reached
  · have next_lt : i + 1 < n := by omega
    have ordered := increasing.monotoneOn (Set.mem_Iio.mpr next_lt) (Set.mem_Iio.mpr j_lt) le_j
    exact (ahead next_lt).trans_le ordered

/-- **A schedule that lists nothing is the stated value.** A port without a schedule holds what
it states at every time. -/
theorem scheduled_zero : scheduled initial 0 times values ramp time = initial := by
  simp [scheduled, schedulePassed]

/-- **Before the first listed time a schedule is the stated value.** It says what a port holds
until its schedule begins. -/
theorem scheduled_before (increasing : StrictMonoOn times (Set.Iio n))
    (before : time < times 0) : scheduled initial n times values ramp time = initial := by
  have none_passed : schedulePassed n times time = 0 := by
    refine schedulePassed_eq (Nat.zero_le n) (fun j j_lt => absurd j_lt (Nat.not_lt_zero j))
      (fun j _ j_lt => ?_)
    have ordered := increasing.monotoneOn (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr j_lt)
      (Nat.zero_le j)
    exact before.trans_le ordered
  simp [scheduled, none_passed]

/-- **A held schedule is constant between listed times.** From `times i` until the next listed
time, and for ever after the last, it is `values i`. -/
theorem scheduled_held (increasing : StrictMonoOn times (Set.Iio n)) (i_lt : i < n)
    (reached : times i ≤ time) (ahead : i + 1 < n → time < times (i + 1)) :
    scheduled initial n times values false time = values i := by
  have passed := schedulePassed_of_mem increasing i_lt reached ahead
  simp [scheduled, passed]

/-- **From the last listed time on, a schedule is its last value**, ramped or not. It says what a
port holds once its schedule has run out. -/
theorem scheduled_last (increasing : StrictMonoOn times (Set.Iio n)) (n_pos : 0 < n)
    (reached : times (n - 1) ≤ time) :
    scheduled initial n times values ramp time = values (n - 1) := by
  have passed : schedulePassed n times time = n - 1 + 1 :=
    schedulePassed_of_mem increasing (by omega) reached fun impossible => by omega
  have all_passed : schedulePassed n times time = n := by omega
  have some_passed : n ≠ 0 := by omega
  simp [scheduled, all_passed, some_passed]

/-- The ramp's formula until the next listed time. -/
private theorem scheduled_ramp_of_lt (increasing : StrictMonoOn times (Set.Iio n))
    (next_lt : i + 1 < n) (reached : times i ≤ time) (ahead : time < times (i + 1)) :
    scheduled initial n times values true time =
      values i + (values (i + 1) - values i) * ((time - times i) / (times (i + 1) - times i)) := by
  have passed := schedulePassed_of_mem increasing (by omega) reached fun _ => ahead
  have not_last : i + 1 ≠ n := by omega
  simp [scheduled, passed, not_last]

/-- **A schedule takes each listed value at its listed time.** It is what makes a schedule say
what its lists say. -/
theorem scheduled_at (increasing : StrictMonoOn times (Set.Iio n)) (i_lt : i < n) :
    scheduled initial n times values ramp (times i) = values i := by
  have ahead : i + 1 < n → times i < times (i + 1) := fun next_lt =>
    increasing (Set.mem_Iio.mpr i_lt) (Set.mem_Iio.mpr next_lt) (Nat.lt_succ_self i)
  cases ramp with
  | false => exact scheduled_held increasing i_lt le_rfl ahead
  | true =>
    by_cases next_lt : i + 1 < n
    · rw [scheduled_ramp_of_lt increasing next_lt le_rfl (ahead next_lt), sub_self, zero_div,
        mul_zero, add_zero]
    · have last : i = n - 1 := by omega
      rw [last]
      exact scheduled_last increasing (by omega) le_rfl

/-- **A ramped schedule is the linear interpolant** of its two neighboring values, on the whole
closed interval between two consecutive listed times. -/
theorem scheduled_ramp (increasing : StrictMonoOn times (Set.Iio n)) (next_lt : i + 1 < n)
    (within : time ∈ Set.Icc (times i) (times (i + 1))) :
    scheduled initial n times values true time =
      values i + (values (i + 1) - values i) * ((time - times i) / (times (i + 1) - times i)) := by
  rcases within.2.lt_or_eq with ahead | at_end
  · exact scheduled_ramp_of_lt increasing next_lt within.1 ahead
  · have longer : times i < times (i + 1) :=
      increasing (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr next_lt) (Nat.lt_succ_self i)
    have length_ne_zero : times (i + 1) - times i ≠ 0 := (sub_pos.mpr longer).ne'
    rw [at_end, scheduled_at increasing next_lt, div_self length_ne_zero]
    ring

/-- **A ramped schedule lies between its two neighboring values.** A ramp never overshoots what
it lists, so a bound on the listed values bounds the port. -/
theorem scheduled_ramp_mem_uIcc (increasing : StrictMonoOn times (Set.Iio n))
    (next_lt : i + 1 < n) (within : time ∈ Set.Icc (times i) (times (i + 1))) :
    scheduled initial n times values true time ∈ Set.uIcc (values i) (values (i + 1)) := by
  have longer : times i < times (i + 1) :=
    increasing (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr next_lt) (Nat.lt_succ_self i)
  have fraction_nonneg : 0 ≤ (time - times i) / (times (i + 1) - times i) :=
    div_nonneg (sub_nonneg.mpr within.1) (sub_pos.mpr longer).le
  have fraction_le_one : (time - times i) / (times (i + 1) - times i) ≤ 1 :=
    (div_le_one (sub_pos.mpr longer)).mpr (by linarith [within.2])
  rw [scheduled_ramp increasing next_lt within, Set.mem_uIcc]
  rcases le_total (values i) (values (i + 1)) with rising | falling
  · have rise := sub_nonneg.mpr rising
    exact Or.inl ⟨by nlinarith [mul_nonneg rise fraction_nonneg],
      by nlinarith [mul_nonneg rise (sub_nonneg.mpr fraction_le_one)]⟩
  · have fall := sub_nonneg.mpr falling
    exact Or.inr ⟨by nlinarith [mul_nonneg fall (sub_nonneg.mpr fraction_le_one)],
      by nlinarith [mul_nonneg fall fraction_nonneg]⟩

/-- **A ramped schedule is continuous between consecutive listed times**, ends included. -/
theorem continuousOn_scheduled_ramp_Icc (increasing : StrictMonoOn times (Set.Iio n))
    (next_lt : i + 1 < n) :
    ContinuousOn (scheduled initial n times values true) (Set.Icc (times i) (times (i + 1))) := by
  have line : Continuous fun time : ℝ =>
      values i + (values (i + 1) - values i) * ((time - times i) / (times (i + 1) - times i)) := by
    fun_prop
  exact line.continuousOn.congr fun time within => scheduled_ramp increasing next_lt within

/-- **A ramped schedule is continuous from its first listed time onward.** The port it drives
changes with no jump once the schedule has begun. -/
theorem continuousOn_scheduled_ramp_Ici (increasing : StrictMonoOn times (Set.Iio n))
    (n_pos : 0 < n) :
    ContinuousOn (scheduled initial n times values true) (Set.Ici (times 0)) := by
  have ordered : ∀ j k, j ≤ k → k < n → times j ≤ times k := fun j k j_le k_lt =>
    increasing.monotoneOn (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr k_lt) j_le
  have up_to : ∀ k, k < n →
      ContinuousOn (scheduled initial n times values true) (Set.Icc (times 0) (times k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ k so_far =>
      intro next_lt
      have joined := (so_far (by omega)).union_of_isClosed
        (continuousOn_scheduled_ramp_Icc (initial := initial) (values := values) increasing
          next_lt) isClosed_Icc isClosed_Icc
      rwa [Set.Icc_union_Icc_eq_Icc (ordered 0 k (Nat.zero_le k) (by omega))
        (ordered k (k + 1) (Nat.le_succ k) next_lt)] at joined
  have after : ContinuousOn (scheduled initial n times values true) (Set.Ici (times (n - 1))) :=
    (continuousOn_const (c := values (n - 1))).congr fun time reached =>
      scheduled_last increasing n_pos reached
  have joined := (up_to (n - 1) (by omega)).union_of_isClosed after isClosed_Icc isClosed_Ici
  rwa [Set.Icc_union_Ici_eq_Ici (ordered 0 (n - 1) (Nat.zero_le _) (by omega))] at joined

end MicroSimulator
