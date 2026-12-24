module

public import MicroSimulator.Transport.Signals.Compared /- IsCarried -/

/-!
# Levels that change in steps and along lines

A document sets the concentration in a port for some time, and then sets another, or lets it move
to the next in a straight line. Between two such times the levels move along a line, and
`Device.exists_isCarried_line` gives the signal. At the time of a step the signal itself does not
jump, only what it is held at does. So the signal of the next stretch starts from where the last one
ended, and `IsCarried.append` joins the two.

`Device.IsStepped` says that the levels of the ports move along lines but at finitely many times,
and that there is a concentration that stands at them. For such levels there is a signal from every
start and in every bounded flow, `Device.exists_isCarried`. The flow may jump at any time, because
its weak equation asks only that it can be measured.

In a short moment a signal moves as little as is asked, `Device.exists_settled`, also where the
moment ends at a step.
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

/-- **A signal goes on from each of its states**, in the flow and between the levels that come. -/
theorem IsCarried.later (signal : device.IsCarried level D v u T p g) {r : ℝ}
    (r_mem : r ∈ Icc 0 T) : device.IsCarried (fun t => level (t + r)) D v (fun t => u (t + r))
      (T - r) (fun t => p (t + r)) fun t => g (t + r) where
  continuousOn := signal.continuousOn.comp (by fun_prop) fun t t_mem =>
    ⟨by linarith [t_mem.1, r_mem.1], by linarith [t_mem.2]⟩
  square_integrable := memLp_later r_mem.1 (by
    rw [add_sub_cancel]
    exact signal.square_integrable)
  mem := by
    filter_upwards [(measurePreserving_add_right MeasureTheory.volume
      r).quasiMeasurePreserving.ae signal.mem]
      with t inside t_mem
    exact inside ⟨by linarith [t_mem.1, r_mem.1], by linarith [t_mem.2]⟩
  weak φ test := by
    have law := (signal.weak φ test).restart r_mem
    simp only [add_comm r] at law
    exact law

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

/-- **Levels that change in steps** over the times from zero to `T`: between two steps the levels of
the ports move along a line, and some concentration stands at them. -/
inductive IsStepped (device : Device σ) (level : ℝ → σ → ℝ) : ℝ → Prop
  /-- there is nothing to say about no time -/
  | start : IsStepped device level 0
  /-- after some steps, one more stretch of time -/
  | step {T T' : ℝ} (before : IsStepped device level T) (le : T ≤ T')
    (now slope : σ → ℝ) (allowed : (device.solutes now).Nonempty)
    (allowed' : (device.solutes slope).Nonempty)
    (same : ∀ t ∈ Ioo T T', level t = now + (t - T) • slope) :
    IsStepped device level T'

/-- Time runs forward. -/
theorem IsStepped.nonneg (stepped : device.IsStepped level T) : 0 ≤ T := by
  induction stepped with
  | start => exact le_rfl
  | step _ le _ _ _ _ _ known => exact known.trans le

/-- Levels that change in steps do so over a shorter time. -/
theorem IsStepped.mono (stepped : device.IsStepped level T) {T' : ℝ} (T'_mem : T' ∈ Icc 0 T) :
    device.IsStepped level T' := by
  induction stepped with
  | start =>
    rw [le_antisymm T'_mem.2 T'_mem.1]
    exact .start
  | @step T T₁ before le now slope allowed allowed' same known =>
    rcases le_total T' T with earlier | later
    · exact known ⟨T'_mem.1, earlier⟩
    · exact .step before later now slope allowed allowed' fun t t_mem =>
        same t ⟨t_mem.1, t_mem.2.trans_le T'_mem.2⟩

/-- Levels that do not change. -/
theorem isStepped_const {now : σ → ℝ} (allowed : (device.solutes now).Nonempty)
    (T_nonneg : 0 ≤ T) : device.IsStepped (fun _ => now) T :=
  .step .start T_nonneg now 0 allowed ⟨0, device.differences.zero_mem⟩ fun t _ => by
    rw [smul_zero, add_zero]

/-- **There is a signal from every start**, in every bounded flow, for ports whose levels change in
steps. -/
theorem exists_isCarried (stepped : device.IsStepped level T) (D_pos : 0 < D) (v_nonneg : 0 ≤ v)
    (measurable : AEStronglyMeasurable u MeasureTheory.volume) (u_le : ∀ t, ‖u t‖ ≤ U)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) (x : Lp ℝ 2 device.volume) :
    ∃ p, device.IsCarried level D v u T p g ∧ (p 0).fst = x := by
  induction stepped with
  | start => exact ⟨fun _ => WithLp.toLp 2 (x, 0), isCarried_zero _, rfl⟩
  | @step T T' before le now slope allowed allowed' same known =>
    have T_nonneg := before.nonneg
    obtain ⟨first, first_carried, first_start⟩ := known (g_square.mono_measure
      (Measure.restrict_mono (Icc_subset_Icc_right le) le_rfl))
    rcases le.eq_or_lt with rfl | later
    · exact ⟨first, first_carried, first_start⟩
    obtain ⟨S, rfl⟩ : ∃ S, T' = T + S := ⟨T' - T, by ring⟩
    have S_pos : 0 < S := by linarith
    have shifted : AEStronglyMeasurable (fun t => u (t + T)) MeasureTheory.volume :=
      measurable.comp_measurePreserving (measurePreserving_add_right MeasureTheory.volume T)
    obtain ⟨second, second_carried, second_start⟩ := exists_isCarried_line S_pos D_pos v_nonneg
      shifted.restrict (fun t => u_le (t + T)) allowed allowed' (memLp_later T_nonneg g_square)
      (first T).fst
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
      refine Eq.trans ?_ (same (t + T) ⟨?_, ?_⟩).symm
      · rw [add_sub_cancel_right]
      · linarith [lt_of_le_of_ne t_mem.1 t_ne.symm]
      · linarith [lt_of_le_of_ne t_mem.2 t_ne']

/-- Levels that change in steps move along one line in the last moment. -/
theorem IsStepped.exists_last (stepped : device.IsStepped level T) (T_pos : 0 < T) :
    ∃ η > 0, ∃ now slope : σ → ℝ, (device.solutes now).Nonempty ∧ (device.solutes slope).Nonempty ∧
      ∀ t ∈ Ioo (T - η) T, level t = now + (t - T) • slope := by
  induction stepped with
  | start => exact absurd T_pos (lt_irrefl 0)
  | @step T T' before le now slope allowed allowed' same known =>
    rcases le.eq_or_lt with rfl | later
    · exact known T_pos
    refine ⟨T' - T, sub_pos.mpr later, now + (T' - T) • slope, slope, ?_, allowed',
      fun t t_mem => ?_⟩
    · obtain ⟨ψ, ψ_mem⟩ := allowed
      obtain ⟨χ, χ_mem⟩ := allowed'
      exact ⟨_, by simpa using combine_mem ψ_mem χ_mem 1 (T' - T)⟩
    · rw [same t ⟨by linarith [t_mem.1], t_mem.2⟩]
      module

/-- What acts on the difference `w` of a signal `p` and a field `q` that changes at the rate `x`,
where `M` is what a signal loses and `L` what is made of it. -/
private theorem rate_sub_held {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →L[ℝ] Z) (M : Y →L[ℝ] Z) (x : X) {p q w : Y} (same : w = p - q) :
    L 0 - M p + L (-x) = -M q - L x - M w := by
  rw [same, map_zero, map_neg, map_sub]
  abel

/-- **A signal less a field that stands at its levels** obeys a weak law of its own, where the
levels move along a line and nothing is made of the signal. -/
theorem IsCarried.exists_sub_held {now slope : σ → ℝ} {r : ℝ}
    (signal : device.IsCarried (fun t => now + (t - r) • slope) D v u r p fun _ => 0)
    (D_pos : 0 < D) (v_nonneg : 0 ≤ v) (r_nonneg : 0 ≤ r) {ψ χ : device.SoluteField}
    (ψ_mem : ψ ∈ device.solutes now) (χ_mem : χ ∈ device.solutes slope)
    (measurable : AEStronglyMeasurable u MeasureTheory.volume) (u_le : ∀ t, ‖u t‖ ≤ U) :
    ∃ w : ℝ → device.differences, MemLp w 2 (MeasureTheory.volume.restrict (Icc 0 r)) ∧
      (∀ᵐ t, t ∈ Icc 0 r → device.value (w t) = (p t).fst - (ψ.fst + (t - r) • χ.fst)) ∧
      IsWeakLaw device.value r (fun t => (p t).fst - (ψ.fst + (t - r) • χ.fst)) fun t =>
        (-device.fall D v (u t) (ψ + (t - r) • χ) - device.gift χ.fst) -
          ((device.fall D v (u t)).comp device.differences.subtypeL) (w t) := by
  let held (t : ℝ) : device.SoluteField := ψ + (t - r) • χ
  have held_square : MemLp held 2 (MeasureTheory.volume.restrict (Icc 0 r)) :=
    memLp_course_of_continuous (by fun_prop) r
  -- their difference is zero in the ports
  let w (s : ℝ) : device.differences :=
    device.differences.orthogonalProjectionOnto (p s - held s)
  have w_eq : ∀ᵐ s, s ∈ Icc 0 r → (w s).1 = p s - held s := by
    filter_upwards [signal.mem] with s first s_mem
    have inside := sub_mem (first s_mem) (combine_mem ψ_mem χ_mem 1 (s - r))
    rw [one_smul, one_smul, sub_self] at inside
    exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (K := device.differences) ⟨_, inside⟩)
  refine ⟨w, device.differences.orthogonalProjectionOnto.comp_memLp'
    (signal.square_integrable.sub held_square), ?_, ?_⟩
  · filter_upwards [w_eq] with s s_eq s_mem
    exact congrArg WithLp.fst (s_eq s_mem)
  have law := (signal.isWeakLaw r_nonneg D_pos.le v_nonneg measurable.restrict u_le
    (memLp_const 0)).add_line r_nonneg (-(ψ.fst - r • χ.fst)) (-χ.fst)
      (ℓ' := fun s => (-device.fall D v (u s) (held s) - device.gift χ.fst) -
        ((device.fall D v (u s)).comp device.differences.subtypeL) (w s)) (by
        filter_upwards [w_eq] with s s_eq s_mem
        exact rate_sub_held device.gift (device.fall D v (u s)) χ.fst (s_eq s_mem))
  have away (s : ℝ) : (p s).fst + (-(ψ.fst - r • χ.fst) + s • -χ.fst) =
      (p s).fst - (ψ.fst + (s - r) • χ.fst) := by module
  simpa only [away] using law

/-- What acts on that difference is bounded for a short time. -/
theorem norm_held_rate_le (D_nonneg : 0 ≤ D) (v_nonneg : 0 ≤ v) (ψ χ : device.SoluteField)
    {u : device.Flow} (u_le : ‖u‖ ≤ U) {a : ℝ} (a_le : |a| ≤ 1) :
    ‖-device.fall D v u (ψ + a • χ) - device.gift χ.fst‖ ≤
      (D + v + U) * (‖ψ‖ + ‖χ‖) + ‖device.gift χ.fst‖ := by
  have held_le : ‖ψ + a • χ‖ ≤ ‖ψ‖ + ‖χ‖ := by
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) a_le
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_neg]
  refine ((device.fall D v u).le_of_opNorm_le (norm_fall_le D_nonneg v_nonneg _) _).trans ?_
  have := norm_nonneg u
  exact mul_le_mul (by linarith) held_le (norm_nonneg _) (by linarith)

/-- **How far a signal gets from a field that stands at the levels** in a short time `r`, where the
levels move along a line and nothing is made of it. -/
theorem IsCarried.norm_sub_held_sq_le {now slope : σ → ℝ} {r : ℝ}
    (signal : device.IsCarried (fun t => now + (t - r) • slope) D v u r p fun _ => 0)
    (D_pos : 0 < D) (v_nonneg : 0 ≤ v) (r_nonneg : 0 ≤ r) (r_le : r ≤ 1)
    {ψ χ : device.SoluteField} (ψ_mem : ψ ∈ device.solutes now) (χ_mem : χ ∈ device.solutes slope)
    (measurable : AEStronglyMeasurable u MeasureTheory.volume) (u_le : ∀ t, ‖u t‖ ≤ U) {t : ℝ}
    (t_mem : t ∈ Icc 0 r) :
    ‖(p t).fst - (ψ.fst + (t - r) • χ.fst)‖ ^ 2 ≤ (‖(p 0).fst - (ψ.fst + (0 - r) • χ.fst)‖ ^ 2 +
      r * ((D + v + U) * (‖ψ‖ + ‖χ‖) + ‖device.gift χ.fst‖) ^ 2 / (2 * (D / 2))) *
        Real.exp (2 * (U ^ 2 / (2 * D) + D / 2) * t) := by
  obtain ⟨w, w_square, same, law⟩ := signal.exists_sub_held D_pos v_nonneg r_nonneg ψ_mem χ_mem
    measurable u_le
  set M := (D + v + U) * (‖ψ‖ + ‖χ‖) + ‖device.gift χ.fst‖
  let f (s : ℝ) : device.differences →L[ℝ] ℝ :=
    -device.fall D v (u s) (ψ + (s - r) • χ) - device.gift χ.fst
  have form := isWeakForm_fall (T := r) D_pos v_nonneg measurable.restrict u_le
  have f_le : ∀ s ∈ Icc 0 r, ‖f s‖ ≤ M := fun s s_mem => by
    refine norm_held_rate_le D_pos.le v_nonneg ψ χ (u_le s) ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr s_mem.2)]
    linarith [s_mem.1]
  have f_square : MemLp f 2 (MeasureTheory.volume.restrict (Icc 0 r)) := by
    refine .of_bound (((law.rate_square.add (form.memLp_apply w_square)).aestronglyMeasurable).congr
      (.of_forall fun s => sub_add_cancel _ _)) M ?_
    exact (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall f_le)
  have energy := form.norm_sq_le f_square law w_square same t t_mem
  have added : ∫ s in Icc 0 r, ‖f s‖ ^ 2 ≤ r * M ^ 2 := by
    have := setIntegral_mono_on (g := fun _ => M ^ 2) ((memLp_two_iff_integrable_sq_norm
      f_square.aestronglyMeasurable).mp f_square) (integrable_const _) measurableSet_Icc
        fun s s_mem => pow_le_pow_left₀ (norm_nonneg _) (f_le s s_mem) 2
    simpa [r_nonneg] using this
  refine energy.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact add_le_add_right (div_le_div_of_nonneg_right added (by positivity)) _

/-- **A signal hardly moves in a short moment** in which nothing is made of it, whatever the bounded
flow. The levels of the ports move along a line to `now`, and no signal has to stand at them at the
start. -/
theorem exists_settled (D_pos : 0 < D) (v_nonneg : 0 ≤ v) (U : ℝ) {now slope : σ → ℝ}
    (allowed : (device.solutes now).Nonempty) (allowed' : (device.solutes slope).Nonempty)
    (x : Lp ℝ 2 device.volume) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ η > 0, ∀ r ∈ Icc 0 η, ∀ (u : ℝ → device.Flow) (p : ℝ → device.SoluteField),
      AEStronglyMeasurable u MeasureTheory.volume → (∀ t, ‖u t‖ ≤ U) →
      device.IsCarried (fun t => now + (t - r) • slope) D v u r p (fun _ => 0) → (p 0).fst = x →
        ∀ t ∈ Icc 0 r, ‖(p t).fst - x‖ ≤ ε := by
  obtain ⟨χ, χ_mem⟩ := allowed'
  -- a field that stands at the last levels, near the start
  obtain ⟨ψ, ψ_mem, ψ_near⟩ : ∃ ψ ∈ device.solutes now, ‖ψ.fst - x‖ < ε / 8 := by
    obtain ⟨ψ, ψ_mem⟩ := allowed
    obtain ⟨w, near⟩ := device.denseRange_value.exists_dist_lt (x - ψ.fst)
      (by positivity : 0 < ε / 8)
    refine ⟨ψ + w.1, by simpa using combine_mem ψ_mem w.2 1 1, ?_⟩
    rw [dist_comm, dist_eq_norm] at near
    refine lt_of_eq_of_lt (congrArg norm ?_) near
    change ψ.fst + w.1.fst - x = w.1.fst - (x - ψ.fst)
    abel
  set κ := U ^ 2 / (2 * D) + D / 2
  let M := (D + v + U) * (‖ψ‖ + ‖χ‖) + ‖device.gift χ.fst‖
  -- how far it can get
  let far (r : ℝ) : ℝ :=
    ((ε / 8 + r * ‖χ.fst‖) ^ 2 + r * M ^ 2 / (2 * (D / 2))) * Real.exp (2 * κ * r)
  obtain ⟨η, η_pos, small⟩ : ∃ η > 0, ∀ r ∈ Icc 0 η, far r ≤ (ε / 2) ^ 2 ∧
      r * ‖χ.fst‖ ≤ ε / 8 ∧ r ≤ 1 := by
    have far_continuous : Continuous far := by fun_prop
    have line : Continuous fun r : ℝ => r * ‖χ.fst‖ := by fun_prop
    have first : ∀ᶠ r in 𝓝 (0 : ℝ), far r < (ε / 2) ^ 2 := by
      refine far_continuous.continuousAt.eventually_lt continuousAt_const ?_
      simp only [far, zero_mul, zero_div, add_zero, mul_zero, Real.exp_zero, mul_one]
      nlinarith
    have second : ∀ᶠ r in 𝓝 (0 : ℝ), r * ‖χ.fst‖ < ε / 8 :=
      line.continuousAt.eventually_lt continuousAt_const (by simpa using ε_pos)
    obtain ⟨η, η_pos, all⟩ := Metric.eventually_nhds_iff.mp
      (first.and (second.and (gt_mem_nhds one_pos)))
    refine ⟨η / 2, by positivity, fun r r_mem => ?_⟩
    have := all (y := r) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg r_mem.1]; linarith [r_mem.2])
    exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
  refine ⟨η, η_pos, fun r r_mem u p measurable u_le signal start t t_mem => ?_⟩
  obtain ⟨far_le, line_le, r_le⟩ := small r r_mem
  have r_nonneg := r_mem.1
  have energy := signal.norm_sub_held_sq_le D_pos v_nonneg r_nonneg r_le ψ_mem χ_mem measurable
    u_le t_mem
  have start_le : ‖(p 0).fst - (ψ.fst + (0 - r) • χ.fst)‖ ≤ ε / 8 + r * ‖χ.fst‖ := by
    have split : (p 0).fst - (ψ.fst + (0 - r) • χ.fst) = r • χ.fst - (ψ.fst - x) := by
      rw [start]
      module
    rw [split]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg r_nonneg]
    linarith
  have near : ‖(p t).fst - (ψ.fst + (t - r) • χ.fst)‖ ≤ ε / 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (energy.trans (le_trans ?_ far_le))
    have exp_le : Real.exp (2 * κ * t) ≤ Real.exp (2 * κ * r) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left t_mem.2 (by positivity))
    exact mul_le_mul (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) start_le 2) _) exp_le
      (Real.exp_pos _).le (by positivity)
  have rest : ‖(ψ.fst + (t - r) • χ.fst) - x‖ ≤ ε / 8 + r * ‖χ.fst‖ := by
    have split : (ψ.fst + (t - r) • χ.fst) - x = (ψ.fst - x) - (r - t) • χ.fst := by module
    rw [split]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t_mem.2)]
    have := mul_le_mul_of_nonneg_right (by linarith [t_mem.1] : r - t ≤ r) (norm_nonneg χ.fst)
    linarith
  have := norm_sub_le_norm_sub_add_norm_sub (p t).fst (ψ.fst + (t - r) • χ.fst) x
  linarith

end Device

end MicroSimulator
