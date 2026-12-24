module

public import MicroSimulator.Document.Check.Valid /- Schedule, isNonneg -/
public import MicroSimulator.Transport.Signals.Lines /- IsPiecewiseLine -/

/-!
# What a schedule states at each time

A schedule has a value before its first time and one from each time on. `Schedule.value` is what it
states at each time: the value of the last time that has come or, for a ramp, a point on the
straight line to the next.

It is bounded by the values listed, `Schedule.value_mem`, and moves along lines but at finitely
many times, `Schedule.isPiecewiseLine_value`.
-/

@[expose] public section

open Set

namespace MicroSimulator.Document.Schedule

/-- The value from the time and value `now` on, before the changes that are still to come. -/
noncomputable def after (ramp : Bool) (now : ℚ × ℚ) : List (ℚ × ℚ) → ℝ → ℝ
  | [], _ => now.2
  | next :: rest, t =>
    if t < next.1 then
      if ramp then now.2 + (t - now.1) * ((next.2 - now.2) / (next.1 - now.1)) else now.2
    else after ramp next rest t

/-- **The value of a schedule** at the time `t`. -/
noncomputable def value (schedule : Schedule) (t : ℝ) : ℝ :=
  match schedule.changes with
  | [] => schedule.initial
  | first :: rest => if t < first.1 then schedule.initial else after schedule.ramp first rest t

variable {a b : ℝ}

/-- What comes after a time lies between the values. -/
private theorem after_mem {ramp : Bool} {now : ℚ × ℚ} {rest : List (ℚ × ℚ)}
    (now_mem : (now.2 : ℝ) ∈ Icc a b) (rest_mem : ∀ change ∈ rest, (change.2 : ℝ) ∈ Icc a b)
    {t : ℝ} (le : now.1 ≤ t) : after ramp now rest t ∈ Icc a b := by
  induction rest generalizing now with
  | nil => exact now_mem
  | cons next rest known =>
    have next_mem := rest_mem next List.mem_cons_self
    unfold after
    split_ifs with before ramps
    · have wide : (0 : ℝ) < next.1 - now.1 := by linarith
      have share : (t - now.1) / (next.1 - now.1) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) wide.le, (div_le_one wide).mpr (by linarith)⟩
      have between := (convex_Icc a b).add_smul_sub_mem now_mem next_mem share
      rw [smul_eq_mul] at between
      convert between using 1
      ring
    · exact now_mem
    · exact known next_mem (fun change change_mem => rest_mem change (.tail _ change_mem))
        (not_lt.mp before)

/-- **A schedule stays between the values it lists.** -/
theorem value_mem {schedule : Schedule} (initial_mem : (schedule.initial : ℝ) ∈ Icc a b)
    (changes_mem : ∀ change ∈ schedule.changes, (change.2 : ℝ) ∈ Icc a b) (t : ℝ) :
    schedule.value t ∈ Icc a b := by
  unfold value
  split
  · exact initial_mem
  · rename_i first rest changes
    rw [changes] at changes_mem
    split_ifs with before
    · exact initial_mem
    · exact after_mem (changes_mem first List.mem_cons_self)
        (fun change change_mem => changes_mem change (.tail _ change_mem)) (not_lt.mp before)

/-- One number is above the size of every value listed. -/
private theorem exists_most (schedule : Schedule) : ∃ B : ℝ, |(schedule.initial : ℝ)| ≤ B ∧
    ∀ change ∈ schedule.changes, |(change.2 : ℝ)| ≤ B := by
  have parts : ∀ a ∈ schedule.changes.map fun change => |(change.2 : ℝ)|, 0 ≤ a := by
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ change - rfl
    exact abs_nonneg _
  exact ⟨|(schedule.initial : ℝ)| + (schedule.changes.map fun change => |(change.2 : ℝ)|).sum,
    le_add_of_nonneg_right (List.sum_nonneg parts), fun change change_mem =>
      (List.single_le_sum parts _ (List.mem_map_of_mem change_mem)).trans
        (le_add_of_nonneg_left (abs_nonneg _))⟩

/-- **A schedule is bounded.** -/
theorem exists_abs_value_le (schedule : Schedule) : ∃ B : ℝ, ∀ t, |schedule.value t| ≤ B := by
  obtain ⟨B, initial_le, changes_le⟩ := schedule.exists_most
  exact ⟨B, fun t => abs_le.mpr (value_mem (abs_le.mp initial_le)
    (fun change change_mem => abs_le.mp (changes_le change change_mem)) t)⟩

/-- A schedule whose values are not negative is never negative. -/
theorem value_nonneg {schedule : Schedule} (nonneg : schedule.isNonneg) (t : ℝ) :
    0 ≤ schedule.value t := by
  simp only [isNonneg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at nonneg
  obtain ⟨B, initial_le, changes_le⟩ := schedule.exists_most
  exact (value_mem (b := B) ⟨by exact_mod_cast nonneg.1, (le_abs_self _).trans initial_le⟩
    (fun change change_mem => ⟨by exact_mod_cast nonneg.2 change change_mem,
      (le_abs_self _).trans (changes_le change change_mem)⟩) t).1

/-- **A schedule moves along lines** but at the times it lists. -/
theorem isPiecewiseLine_value (schedule : Schedule) :
    IsPiecewiseLine fun t => schedule.value t := by
  have later (ramp : Bool) (now : ℚ × ℚ) (rest : List (ℚ × ℚ)) :
      IsPiecewiseLine fun t => after ramp now rest t := by
    induction rest generalizing now with
    | nil => exact .const _
    | cons next rest known =>
      unfold after
      refine .ite_lt _ ?_ (known next)
      split_ifs
      · convert IsPiecewiseLine.line
          (now.2 - now.1 * ((next.2 - now.2) / (next.1 - now.1)) : ℝ)
          ((next.2 - now.2) / (next.1 - now.1)) using 2
        ring
      · exact .const _
  unfold value
  split
  · exact .const _
  · exact .ite_lt _ (.const _) (later _ _ _)

/-- It can be measured in time. -/
theorem measurable_value (schedule : Schedule) : Measurable fun t => schedule.value t := by
  have later (ramp : Bool) (now : ℚ × ℚ) (rest : List (ℚ × ℚ)) :
      Measurable fun t => after ramp now rest t := by
    induction rest generalizing now with
    | nil => exact measurable_const
    | cons next rest known =>
      unfold after
      refine .ite measurableSet_Iio ?_ (known next)
      split_ifs
      · fun_prop
      · exact measurable_const
  unfold value
  split
  · exact measurable_const
  · exact .ite measurableSet_Iio measurable_const (later _ _ _)

end MicroSimulator.Document.Schedule
