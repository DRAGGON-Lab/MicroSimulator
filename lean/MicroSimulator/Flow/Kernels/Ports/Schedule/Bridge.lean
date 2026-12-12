module

public import MicroSimulator.Flow.Kernels.Ports.Schedule.Spec /- Flow.Kernels.scheduled -/
public import MicroSimulator.Flow.Scheme.Ports.PortSchedule /- scheduled, schedulePassed_eq -/

/-!
# The schedule of the specification is the schedule of `PortSchedule`

`Flow.Kernels.scheduled` evaluates a schedule as the engine does: a binary search for the first
listed time beyond the time, then the stated value, a listed value, or a point of a line.
`MicroSimulator.scheduled` of `PortSchedule` states it over `ℝ` with the count of the listed times
reached in place of the search, and proves what a port is relied on for.

On a list whose first `n` times are strictly increasing, which is every list the engine accepts,
the first listed time beyond `time` is the count of those reached, `schedulePassed_eq` here, and
so over `ℝ` the specification is the `Scheme` definition, `scheduled_eq` and `portValue_eq`. The
theorems of `PortSchedule` therefore hold of the specification the engine is tested against:

* before its first listed time a port holds the value it states;
* it takes each listed value at its listed time;
* a held schedule is constant between listed times, and a ramped one is the line between them,
  never beyond its two values, and continuous from its first listed time;
* from its last listed time on it holds its last value.

The last three are restated here of the specification, as `scheduled_at`,
`scheduled_ramp_mem_uIcc`, and `scheduled_last`.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

variable {n i : ℕ} {times values : ℕ → ℝ} {initial time : ℝ} {ramp : Bool}

/-- **The search finds the count.** On a strictly increasing list, the first listed time beyond
`time` is at the index that counts the listed times `time` has reached. -/
theorem schedulePassed_eq (increasing : StrictMonoOn times (Set.Iio n)) :
    Flow.Kernels.schedulePassed n times time = MicroSimulator.schedulePassed n times time := by
  have k_def : Flow.Kernels.schedulePassed n times time =
      (List.range n).findIdx fun j => decide (time < times j) := rfl
  have k_le : Flow.Kernels.schedulePassed n times time ≤ n := by
    rw [k_def]
    simpa using List.findIdx_le_length (xs := List.range n)
      (p := fun j => decide (time < times j))
  refine (MicroSimulator.schedulePassed_eq k_le (fun j j_lt => ?_) (fun j le_j j_lt => ?_)).symm
  · rw [k_def] at j_lt
    have before := List.not_of_lt_findIdx j_lt
    simp only [List.getElem_range, decide_eq_false_iff_not] at before
    exact not_lt.mp before
  · have k_lt : Flow.Kernels.schedulePassed n times time < n := lt_of_le_of_lt le_j j_lt
    rw [k_def] at k_lt le_j
    have found := List.findIdx_getElem (xs := List.range n)
      (p := fun j => decide (time < times j)) (w := by rw [List.length_range]; exact k_lt)
    simp only [List.getElem_range, decide_eq_true_eq] at found
    exact found.trans_le
      (increasing.monotoneOn (Set.mem_Iio.mpr k_lt) (Set.mem_Iio.mpr j_lt) le_j)

/-- **The specification is the schedule of `PortSchedule`.** Over `ℝ`, on a strictly increasing
list, `Flow.Kernels.scheduled` is `MicroSimulator.scheduled` at every time. -/
theorem scheduled_eq (increasing : StrictMonoOn times (Set.Iio n)) :
    Flow.Kernels.scheduled initial n times values ramp time =
      MicroSimulator.scheduled initial n times values ramp time := by
  unfold Flow.Kernels.scheduled MicroSimulator.scheduled
  rw [schedulePassed_eq increasing]

/-- **A port's value of the specification is that of `PortSchedule`.** -/
theorem portValue_eq (increasing : StrictMonoOn times (Set.Iio n)) (speed : Option ℝ)
    (pressure : ℝ) :
    Flow.Kernels.portValue speed pressure n times values ramp time =
      MicroSimulator.portValue speed pressure n times values ramp time :=
  scheduled_eq increasing

/-- **The specification takes each listed value at its listed time.** -/
theorem scheduled_at (increasing : StrictMonoOn times (Set.Iio n)) (i_lt : i < n) :
    Flow.Kernels.scheduled initial n times values ramp (times i) = values i := by
  rw [scheduled_eq increasing]
  exact MicroSimulator.scheduled_at increasing i_lt

/-- **A ramp of the specification lies between its two neighboring values.** -/
theorem scheduled_ramp_mem_uIcc (increasing : StrictMonoOn times (Set.Iio n))
    (next_lt : i + 1 < n) (within : time ∈ Set.Icc (times i) (times (i + 1))) :
    Flow.Kernels.scheduled initial n times values true time ∈
      Set.uIcc (values i) (values (i + 1)) := by
  rw [scheduled_eq increasing]
  exact MicroSimulator.scheduled_ramp_mem_uIcc increasing next_lt within

/-- **From its last listed time on, the specification holds the last value.** -/
theorem scheduled_last (increasing : StrictMonoOn times (Set.Iio n)) (n_pos : 0 < n)
    (reached : times (n - 1) ≤ time) :
    Flow.Kernels.scheduled initial n times values ramp time = values (n - 1) := by
  rw [scheduled_eq increasing]
  exact MicroSimulator.scheduled_last increasing n_pos reached

end Flow.Kernels

end MicroSimulator
