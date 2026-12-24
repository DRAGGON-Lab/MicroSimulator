module

public import MicroSimulator.Transport.Compared /- IsCarried -/

/-!
# Levels that change in steps

A document sets the concentration in a port for some time, and then sets another. Between two such
times the levels are constant, and `Device.exists_isCarried_const` gives the signal. At the time of
a step the signal itself does not jump, only what it is held at does. So the signal of the next
stretch starts from where the last one ended, and `IsCarried.append` joins the two.

`Device.IsStepped` says that the levels of the ports are constant but at finitely many times, and
that there is a concentration that stands at them. For such levels there is a signal from every
start and in every bounded flow, `Device.exists_isCarried`. The flow may jump at any time, because
its weak equation asks only that it can be measured.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator

/-! ### Joining two stretches of time -/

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

variable {σ : Type*} {device : Device σ} {level level' : ℝ → σ → ℝ} {D v T S U : ℝ}
  {u : ℝ → device.Flow} {p p' : ℝ → device.SoluteField} {g g' : ℝ → Lp ℝ 2 device.volume}

namespace Device

/-- **What counts of a signal** is its value at each time, and its gradient, its levels, and what is
made of it at almost every one. -/
theorem IsCarried.congr (signal : device.IsCarried level D v u T p g) (T_nonneg : 0 ≤ T)
    (same : ∀ t ∈ Icc 0 T, (p t).fst = (p' t).fst) (same_p : ∀ᵐ t, t ∈ Icc 0 T → p t = p' t)
    (same_level : ∀ᵐ t, t ∈ Icc 0 T → level t = level' t)
    (same_g : ∀ᵐ t, t ∈ Icc 0 T → g t = g' t) : device.IsCarried level' D v u T p' g' where
  continuousOn := signal.continuousOn.congr fun t t_mem => (same t t_mem).symm
  square_integrable := signal.square_integrable.ae_eq
    ((ae_restrict_iff' measurableSet_Icc).mpr same_p)
  mem := by
    filter_upwards [signal.mem, same_p, same_level] with t t_mem p_eq level_eq inside
    rw [← p_eq inside, ← level_eq inside]
    exact t_mem inside
  weak φ test := by
    refine (signal.weak φ test).congr_ae T_nonneg (fun t t_mem => by rw [same t t_mem]) ?_
    filter_upwards [same_p, same_g] with t p_eq g_eq inside
    rw [p_eq inside, g_eq inside]

/-- **A signal over two stretches of time** is one over both. -/
theorem IsCarried.append (T_nonneg : 0 ≤ T) (S_nonneg : 0 ≤ S)
    (first : device.IsCarried level D v u T p g)
    (second : device.IsCarried (fun t => level (t + T)) D v (fun t => u (t + T)) S
      (fun t => p (t + T)) fun t => g (t + T)) : device.IsCarried level D v u (T + S) p g where
  continuousOn := continuousOn_append first.continuousOn second.continuousOn
  square_integrable := memLp_append first.square_integrable second.square_integrable
  mem := ae_append first.mem second.mem
  weak φ test := (first.weak φ test).append T_nonneg S_nonneg (second.weak φ test)

/-- A signal is one for a shorter time. -/
theorem IsCarried.mono (signal : device.IsCarried level D v u T p g) {T' : ℝ}
    (T'_mem : T' ∈ Icc 0 T) : device.IsCarried level D v u T' p g where
  continuousOn := signal.continuousOn.mono (Icc_subset_Icc_right T'_mem.2)
  square_integrable := signal.square_integrable.mono_measure
    (Measure.restrict_mono (Icc_subset_Icc_right T'_mem.2) le_rfl)
  mem := by
    filter_upwards [signal.mem] with t t_mem inside
    exact t_mem ⟨inside.1, inside.2.trans T'_mem.2⟩
  weak φ test :=
    ⟨(signal.weak φ test).integrable_of_mem T'_mem,
      fun t t_mem => (signal.weak φ test).eq t ⟨t_mem.1, t_mem.2.trans T'_mem.2⟩⟩

/-- In no time a signal stays where it is. -/
theorem isCarried_zero (p : ℝ → device.SoluteField) : device.IsCarried level D v u 0 p g where
  continuousOn := by
    rw [Icc_self]
    exact continuousOn_singleton _ _
  square_integrable := by simp
  mem := by
    have zero : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [zero] with t nonzero t_mem
    exact absurd (le_antisymm t_mem.2 t_mem.1) nonzero
  weak φ _ := by
    refine ⟨IntervalIntegrable.refl, fun t t_mem => ?_⟩
    rw [le_antisymm t_mem.2 t_mem.1, intervalIntegral.integral_same, add_zero]

/-! ### Existence -/

/-- **Levels that change in steps** over the times from zero to `T`: between two steps the ports are
held at one set of levels, at which some concentration stands. -/
inductive IsStepped (device : Device σ) (level : ℝ → σ → ℝ) : ℝ → Prop
  /-- there is nothing to say about no time -/
  | start : IsStepped device level 0
  /-- after some steps, one more stretch of time -/
  | step {T T' : ℝ} (before : IsStepped device level T) (le : T ≤ T') (now : σ → ℝ)
    (allowed : (device.solutes now).Nonempty) (same : ∀ t ∈ Ioo T T', level t = now) :
    IsStepped device level T'

/-- Time runs forward. -/
theorem IsStepped.nonneg (stepped : device.IsStepped level T) : 0 ≤ T := by
  induction stepped with
  | start => exact le_rfl
  | step _ le _ _ _ known => exact known.trans le

/-- Levels that change in steps do so over a shorter time. -/
theorem IsStepped.mono (stepped : device.IsStepped level T) {T' : ℝ} (T'_mem : T' ∈ Icc 0 T) :
    device.IsStepped level T' := by
  induction stepped with
  | start =>
    rw [le_antisymm T'_mem.2 T'_mem.1]
    exact .start
  | @step T T₁ before le now allowed same known =>
    rcases le_total T' T with earlier | later
    · exact known ⟨T'_mem.1, earlier⟩
    · exact .step before later now allowed fun t t_mem =>
        same t ⟨t_mem.1, t_mem.2.trans_le T'_mem.2⟩

/-- Levels that do not change. -/
theorem isStepped_const {now : σ → ℝ} (allowed : (device.solutes now).Nonempty)
    (T_nonneg : 0 ≤ T) : device.IsStepped (fun _ => now) T :=
  .step .start T_nonneg now allowed fun _ _ => rfl

/-- **There is a signal from every start**, in every bounded flow, for ports whose levels change in
steps. -/
theorem exists_isCarried (stepped : device.IsStepped level T) (D_pos : 0 < D) (v_nonneg : 0 ≤ v)
    (measurable : AEStronglyMeasurable u MeasureTheory.volume) (u_le : ∀ t, ‖u t‖ ≤ U)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) (x : Lp ℝ 2 device.volume) :
    ∃ p, device.IsCarried level D v u T p g ∧ (p 0).fst = x := by
  induction stepped with
  | start => exact ⟨fun _ => WithLp.toLp 2 (x, 0), isCarried_zero _, rfl⟩
  | @step T T' before le now allowed same known =>
    have T_nonneg := before.nonneg
    obtain ⟨first, first_carried, first_start⟩ := known (g_square.mono_measure
      (Measure.restrict_mono (Icc_subset_Icc_right le) le_rfl))
    rcases le.eq_or_lt with rfl | later
    · exact ⟨first, first_carried, first_start⟩
    obtain ⟨S, rfl⟩ : ∃ S, T' = T + S := ⟨T' - T, by ring⟩
    have S_pos : 0 < S := by linarith
    have shifted : AEStronglyMeasurable (fun t => u (t + T)) MeasureTheory.volume :=
      measurable.comp_measurePreserving (measurePreserving_add_right MeasureTheory.volume T)
    obtain ⟨second, second_carried, second_start⟩ := exists_isCarried_const S_pos D_pos v_nonneg
      shifted.restrict (fun t => u_le (t + T)) allowed (memLp_later T_nonneg g_square) (first T).fst
    let joined (t : ℝ) : device.SoluteField := if t ≤ T then first t else second (t - T)
    have joined_first (t : ℝ) (le : t ≤ T) : joined t = first t := ite_eq_left le
    have joined_second (t : ℝ) (pos : 0 < t) : joined (t + T) = second t := by
      have : ¬t + T ≤ T := by linarith
      simp only [joined, ite_eq_right this, add_sub_cancel_right]
    have nonzero : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    have nonlast : ∀ᵐ t : ℝ, t ≠ S := by simp [ae_iff]
    refine ⟨joined, .append T_nonneg S_pos.le (first_carried.congr T_nonneg
      (fun t t_mem => by rw [joined_first t t_mem.2])
      (.of_forall fun t t_mem => (joined_first t t_mem.2).symm) (.of_forall fun _ _ => rfl)
      (.of_forall fun _ _ => rfl)) (second_carried.congr S_pos.le (fun t t_mem => ?_) ?_ ?_
        (.of_forall fun _ _ => rfl)), by rw [joined_first 0 T_nonneg, first_start]⟩
    · rcases t_mem.1.eq_or_lt with rfl | pos
      · rw [zero_add, joined_first T le_rfl, second_start]
      · rw [joined_second t pos]
    · filter_upwards [nonzero] with t t_ne t_mem
      exact (joined_second t (lt_of_le_of_ne t_mem.1 t_ne.symm)).symm
    · filter_upwards [nonzero, nonlast] with t t_ne t_ne' t_mem
      refine (same (t + T) ⟨?_, ?_⟩).symm
      · linarith [lt_of_le_of_ne t_mem.1 t_ne.symm]
      · linarith [lt_of_le_of_ne t_mem.2 t_ne']

end Device

end MicroSimulator
