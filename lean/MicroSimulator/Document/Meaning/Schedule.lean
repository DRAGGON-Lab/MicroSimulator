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

/-- A schedule that stands at one value has it. -/
theorem value_eq_of_standsAt {schedule : Schedule} {v : ℚ} (stands : schedule.standsAt v) (t : ℝ) :
    schedule.value t = v := by
  simp only [standsAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at stands
  have between := value_mem (a := v) (b := v) (by rw [stands.1]; exact ⟨le_rfl, le_rfl⟩)
    (fun change listed => by rw [stands.2 change listed]; exact ⟨le_rfl, le_rfl⟩) t
  exact le_antisymm between.2 between.1

/-- A schedule whose values are not negative is never negative. -/
theorem value_nonneg {schedule : Schedule} (nonneg : schedule.isNonneg) (t : ℝ) :
    0 ≤ schedule.value t := by
  simp only [isNonneg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at nonneg
  obtain ⟨B, initial_le, changes_le⟩ := schedule.exists_most
  exact (value_mem (b := B) ⟨by exact_mod_cast nonneg.1, (le_abs_self _).trans initial_le⟩
    (fun change change_mem => ⟨by exact_mod_cast nonneg.2 change change_mem,
      (le_abs_self _).trans (changes_le change change_mem)⟩) t).1

/-- **A schedule stays between the values it lists**, taken as one list. -/
theorem mem_of_listed {schedule : Schedule}
    (each : ∀ value ∈ schedule.listed, (value : ℝ) ∈ Icc a b) (t : ℝ) :
    schedule.value t ∈ Icc a b :=
  value_mem (each _ List.mem_cons_self) (fun _ change_mem =>
    each _ (.tail _ (List.mem_map_of_mem change_mem))) t

/-- One number is above the size of every value listed. -/
theorem exists_abs_listed_le (schedule : Schedule) :
    ∃ B : ℝ, ∀ value ∈ schedule.listed, |(value : ℝ)| ≤ B := by
  obtain ⟨B, initial_le, changes_le⟩ := schedule.exists_most
  refine ⟨B, fun value mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact initial_le
  · obtain ⟨change, change_mem, rfl⟩ := List.mem_map.mp mem
    exact changes_le change change_mem

/-- The greatest value listed is not negative. -/
theorem most_nonneg (schedule : Schedule) (sign : ℚ) : 0 ≤ schedule.most sign := by
  unfold most
  induction schedule.listed with
  | nil => exact le_rfl
  | cons value values nonneg => exact nonneg.trans (le_max_right _ _)

/-- **A schedule is never above the greatest value that it lists**, nor is it with a sign. -/
theorem sign_mul_value_le (schedule : Schedule) (sign : ℚ) (t : ℝ) :
    sign * schedule.value t ≤ (schedule.most sign : ℚ) := by
  have listed : ∀ value ∈ schedule.listed,
      sign * value ≤ schedule.most sign := by
    unfold most
    generalize schedule.listed = values
    induction values with
    | nil => simp
    | cons first values each =>
      rw [List.forall_mem_cons]
      exact ⟨le_max_left _ _, fun value mem => (each value mem).trans (le_max_right _ _)⟩
  have scaled (value : ℚ) (mem : value ∈ schedule.listed) :
      (sign * value : ℝ) ≤ (schedule.most sign : ℚ) := by exact_mod_cast listed value mem
  obtain ⟨B, B_ge⟩ := schedule.exists_abs_listed_le
  rcases lt_trichotomy sign 0 with neg | rfl | pos
  · have neg : (sign : ℝ) < 0 := Rat.cast_lt_zero.mpr neg
    have least := (mem_of_listed (a := (schedule.most sign : ℚ) / sign) (b := B) (fun value mem =>
      ⟨(div_le_iff_of_neg neg).mpr ((mul_comm _ _).trans_le (scaled value mem)),
        (le_abs_self _).trans (B_ge value mem)⟩) t).1
    exact (mul_comm _ _).trans_le ((div_le_iff_of_neg neg).mp least)
  · simpa using schedule.most_nonneg 0
  · have pos : (0 : ℝ) < sign := Rat.cast_pos.mpr pos
    have most := (mem_of_listed (a := -B) (b := (schedule.most sign : ℚ) / sign) (fun value mem =>
      ⟨(abs_le.mp (B_ge value mem)).1, (le_div_iff₀' pos).mpr (scaled value mem)⟩) t).2
    exact (le_div_iff₀' pos).mp most

/-- The most by which it lists a value above another is not negative. -/
theorem mostAbove_nonneg (schedule other : Schedule) : 0 ≤ schedule.mostAbove other := by
  unfold mostAbove
  induction schedule.listed.flatMap _ with
  | nil => exact le_rfl
  | cons value values nonneg => exact nonneg.trans (le_max_right _ _)

/-- **At no time is one schedule farther above another** than the values that they list. -/
theorem value_sub_value_le (schedule other : Schedule) (t : ℝ) :
    schedule.value t - other.value t ≤ (schedule.mostAbove other : ℚ) := by
  have listed {v w : ℚ} (v_mem : v ∈ schedule.listed) (w_mem : w ∈ other.listed) :
      (v - w : ℝ) ≤ (schedule.mostAbove other : ℚ) := by
    have mem : v - w ∈ schedule.listed.flatMap fun value => other.listed.map (value - ·) :=
      List.mem_flatMap.mpr ⟨v, v_mem, List.mem_map_of_mem w_mem⟩
    have le : v - w ≤ schedule.mostAbove other := by
      unfold mostAbove
      generalize schedule.listed.flatMap _ = values at mem
      induction values with
      | nil => simp at mem
      | cons first values each =>
        rcases List.mem_cons.mp mem with rfl | mem
        · exact le_max_left _ _
        · exact (each mem).trans (le_max_right _ _)
    exact_mod_cast le
  obtain ⟨B, B_ge⟩ := schedule.exists_abs_listed_le
  obtain ⟨B', B'_ge⟩ := other.exists_abs_listed_le
  have above (w : ℚ) (w_mem : w ∈ other.listed) :
      schedule.value t - (schedule.mostAbove other : ℚ) ≤ w := by
    have most := (mem_of_listed (a := -B) (b := (schedule.mostAbove other : ℚ) + w)
      (fun v v_mem => ⟨(abs_le.mp (B_ge v v_mem)).1, by linarith [listed v_mem w_mem]⟩) t).2
    linarith
  have least := (mem_of_listed (b := B')
    (fun w w_mem => ⟨above w w_mem, (le_abs_self _).trans (B'_ge w w_mem)⟩) t).1
  linarith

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

/-- **What it states at a time it still states just after.** -/
theorem continuousWithinAt_value (schedule : Schedule) (t : ℝ) :
    ContinuousWithinAt (fun t => schedule.value t) (Ici t) t := by
  have one {c : ℝ} {f g : ℝ → ℝ} (before : ContinuousWithinAt f (Ici t) t)
      (from_then : ContinuousWithinAt g (Ici t) t) :
      ContinuousWithinAt (fun s => if s < c then f s else g s) (Ici t) t := by
    rcases lt_or_ge t c with early | late
    · refine before.congr_of_eventuallyEq ?_ (ite_eq_left early)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds early)] with s s_lt
      exact ite_eq_left s_lt
    · exact from_then.congr (fun s s_ge => ite_eq_right (late.trans s_ge).not_gt)
        (ite_eq_right late.not_gt)
  have later (ramp : Bool) (now : ℚ × ℚ) (rest : List (ℚ × ℚ)) :
      ContinuousWithinAt (fun t => after ramp now rest t) (Ici t) t := by
    induction rest generalizing now with
    | nil => exact continuousWithinAt_const
    | cons next rest known =>
      unfold after
      refine one ?_ (known next)
      split_ifs
      · exact Continuous.continuousWithinAt (by fun_prop)
      · exact continuousWithinAt_const
  unfold value
  split
  · exact continuousWithinAt_const
  · exact one continuousWithinAt_const (later _ _ _)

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
