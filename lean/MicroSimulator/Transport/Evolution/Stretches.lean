module

public import MicroSimulator.Foundations.Integrates /- Integrates -/
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic /- MemLp -/

/-!
# Two stretches of time

What changes over the time `T` and goes on for the time `S` has changed over `T + S`. A law of
change, a continuous function, a property of almost every time, and a square-integrable function
over both stretches are each one over the whole, and what is square-integrable over the whole is so
over the later stretch.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- Two stretches of time that are joined. -/
theorem mem_Icc_add {T S t : ℝ} (t_mem : t ∈ Icc 0 (T + S)) (after : T ≤ t) : t - T ∈ Icc 0 S :=
  ⟨sub_nonneg.mpr after, by linarith [t_mem.2]⟩

/-- **A law of change over two stretches of time** is one over both. -/
theorem Integrates.append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T S : ℝ}
    {f rate : ℝ → E} (T_nonneg : 0 ≤ T) (S_nonneg : 0 ≤ S) (first : Integrates T f rate)
    (second : Integrates S (fun t => f (t + T)) fun t => rate (t + T)) :
    Integrates (T + S) f rate := by
  have later : IntervalIntegrable rate volume T (T + S) := by
    have := second.integrable.comp_sub_right T
    simp only [sub_add_cancel, zero_add] at this
    rwa [add_comm S T] at this
  refine ⟨first.integrable.trans later, fun t t_mem => ?_⟩
  rcases le_total t T with before | after
  · exact first.eq t ⟨t_mem.1, before⟩
  · have now := second.eq (t - T) (mem_Icc_add t_mem after)
    have shifted : ∫ s in 0..(t - T), rate (s + T) = ∫ s in T..t, rate s := by
      rw [intervalIntegral.integral_comp_add_right (fun s => rate s), zero_add, sub_add_cancel]
    simp only [sub_add_cancel, zero_add] at now
    rw [now, shifted, first.eq T ⟨T_nonneg, le_rfl⟩, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals first.integrable
        (later.mono_set (uIcc_subset_uIcc_left ?_))]
    rw [uIcc_of_le (by linarith)]
    exact ⟨after, t_mem.2⟩

/-- What is continuous over two stretches of time is continuous over both. -/
theorem continuousOn_append {E : Type*} [TopologicalSpace E] {T S : ℝ} {f : ℝ → E}
    (first : ContinuousOn f (Icc 0 T)) (second : ContinuousOn (fun t => f (t + T)) (Icc 0 S)) :
    ContinuousOn f (Icc 0 (T + S)) := by
  have later : ContinuousOn f (Icc T (T + S)) := by
    have := second.comp (continuous_id.sub continuous_const).continuousOn
      (s := Icc T (T + S)) (t := Icc 0 S) (f := fun t => t - T) fun t t_mem =>
        ⟨sub_nonneg.mpr t_mem.1, by simpa [add_comm] using t_mem.2⟩
    exact this.congr fun t _ => by simp
  refine (first.union_of_isClosed later isClosed_Icc isClosed_Icc).mono fun t t_mem => ?_
  rcases le_total t T with before | after
  · exact .inl ⟨t_mem.1, before⟩
  · exact .inr ⟨after, t_mem.2⟩

/-- What holds at almost every time of two stretches does so over both. -/
theorem ae_append {P : ℝ → Prop} {T S : ℝ} (first : ∀ᵐ t, t ∈ Icc 0 T → P t)
    (second : ∀ᵐ t, t ∈ Icc 0 S → P (t + T)) : ∀ᵐ t, t ∈ Icc 0 (T + S) → P t := by
  have later := (measurePreserving_sub_right volume T).quasiMeasurePreserving.ae second
  filter_upwards [first, later] with t t_first t_later t_mem
  rcases le_total t T with before | after
  · exact t_first ⟨t_mem.1, before⟩
  · simpa using t_later (mem_Icc_add t_mem after)

/-- What is square-integrable over two stretches of time is so over both. -/
theorem memLp_append {E : Type*} [NormedAddCommGroup E] {T S : ℝ} {f : ℝ → E}
    (first : MemLp f 2 (volume.restrict (Icc 0 T)))
    (second : MemLp (fun t => f (t + T)) 2 (volume.restrict (Icc 0 S))) :
    MemLp f 2 (volume.restrict (Icc 0 (T + S))) := by
  have shift := (measurePreserving_sub_right volume T).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := S))
  have later : MemLp f 2 (volume.restrict (Icc T (T + S))) := by
    have := second.comp_measurePreserving shift
    have same : (fun t => t - T) ⁻¹' Icc 0 S = Icc T (T + S) := by
      ext t
      simp only [mem_preimage, mem_Icc, sub_nonneg, tsub_le_iff_left]
    rw [same] at this
    refine this.ae_eq (.of_forall fun t => ?_)
    simp
  have both := (first.add_measure later).mono_measure (Measure.restrict_union_le _ _)
  refine both.mono_measure (Measure.restrict_mono (fun t t_mem => ?_) le_rfl)
  rcases le_total t T with before | after
  · exact .inl ⟨t_mem.1, before⟩
  · exact .inr ⟨after, t_mem.2⟩

/-- What is square-integrable is so over a later stretch of time. -/
theorem memLp_later {E : Type*} [NormedAddCommGroup E] {T S : ℝ} {f : ℝ → E} (T_nonneg : 0 ≤ T)
    (square : MemLp f 2 (volume.restrict (Icc 0 (T + S)))) :
    MemLp (fun t => f (t + T)) 2 (volume.restrict (Icc 0 S)) := by
  have shift := (measurePreserving_add_right volume T).restrict_preimage
    (measurableSet_Icc (a := T) (b := T + S))
  have same : (fun t => t + T) ⁻¹' Icc T (T + S) = Icc 0 S := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [same] at shift
  exact (square.mono_measure (Measure.restrict_mono (Icc_subset_Icc_left T_nonneg)
    le_rfl)).comp_measurePreserving shift

end MicroSimulator
