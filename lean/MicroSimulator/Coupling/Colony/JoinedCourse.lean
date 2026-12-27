module

public import MicroSimulator.Coupling.Colony.NearAnswer /- IsAnsweredFrom -/

/-!
# Courses that go on from each other

A course in a flow that answers it goes on from each of its states, `IsCourse.later_answered`. The
other way round, a course from the last state of another makes a longer one with it,
`IsCourse.append_answered`. So a course may always go on a little beyond its end,
`IsCourse.exists_beyond`, since from each start there is one for a while.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.MovingColony

variable {σ κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J] {device : Device σ}
  [IsFiniteMeasure device.volume] {colony : MovingColony device.volume κ ι J}
  {ports : κ → ℝ → (J → ℝ) → σ → ℝ} {slowed : κ → (J → ℝ) → Lp ℝ ⊤ device.volume}
  {flow : ℝ → Senses κ ι J → device.Flow} {a T S α β : ℝ}
  {c₀ : κ → Lp ℝ 2 device.volume} {z₀ : J → ℝ} {p p' : ℝ → κ → device.SoluteField}
  {z z' : ℝ → J → ℝ}

/-- **What counts of a course** is what the signals and the numbers are at each time, and the
gradients at almost every one. -/
theorem IsCourse.congr_answered (course : colony.IsAnsweredFrom ports slowed flow a T c₀ z₀ p z)
    (T_nonneg : 0 ≤ T) (same : ∀ t ∈ Icc 0 T, (∀ k, (p t k).fst = (p' t k).fst) ∧ z t = z' t)
    (same_p : ∀ᵐ t, t ∈ Icc 0 T → p t = p' t) :
    colony.IsAnsweredFrom ports slowed flow a T c₀ z₀ p' z' := by
  obtain ⟨c_start, z_start, c_nonneg, z_nonneg, numbers, signals⟩ := isCourse_later_iff.mp course
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_nonneg⟩
  have contents_eq (t) (t_mem : t ∈ Icc 0 T) :
      contents (fun k => (p t k).fst) (z t) = contents (fun k => (p' t k).fst) (z' t) := by
    rw [(same t t_mem).2, funext (same t t_mem).1]
  refine isCourse_later_iff.mpr ⟨fun k => ((same 0 zero_mem).1 k).symm.trans (c_start k),
    (same 0 zero_mem).2.symm.trans z_start,
    fun t t_mem k => (same t t_mem).1 k ▸ c_nonneg t t_mem k,
    fun t t_mem j free => (same t t_mem).2 ▸ z_nonneg t t_mem j free, fun j => ?_, fun k => ?_⟩
  · exact (numbers j).congr_ae T_nonneg (fun t t_mem => by rw [(same t t_mem).2])
      (.of_forall fun t t_mem => by rw [contents_eq t t_mem])
  · refine (((signals k).congr T_nonneg (fun t t_mem => (same t t_mem).1 k)
      (same_p.mono fun t eq t_mem => congrFun (eq t_mem) k)
      (.of_forall fun t t_mem => by rw [(same t t_mem).2])
      (.of_forall fun t t_mem => ?_)).congr_flow T_nonneg fun t t_mem => ?_).congr_diffusivity
        T_nonneg fun t t_mem => by rw [(same t t_mem).2]
    · rw [contents_eq t t_mem, (same t t_mem).1 k]
    · exact congrArg (fun y => flow (a + t) (colony.senses y)) (contents_eq t t_mem)

/-- **What counts of the rates, the ports, and the flow** is what they are at almost every time. -/
theorem IsCourse.congr_rates (course : colony.IsAnsweredFrom ports slowed flow a T c₀ z₀ p z)
    (T_nonneg : 0 ≤ T) {colony' : MovingColony device.volume κ ι J}
    (senses_eq : colony'.senses = colony.senses) (signed_eq : colony'.signed = colony.signed)
    (rate_eq : colony'.signalRate 2 = colony.signalRate 2)
    (change_eq : ∀ᵐ t, t ∈ Icc 0 T → colony'.change (a + t) = colony.change (a + t))
    {ports' : κ → ℝ → (J → ℝ) → σ → ℝ}
    (ports_eq : ∀ᵐ t, t ∈ Icc 0 T → ∀ k, ports' k (a + t) = ports k (a + t))
    {flow' : ℝ → Senses κ ι J → device.Flow}
    (flow_eq : ∀ᵐ t, t ∈ Icc 0 T → flow' (a + t) = flow (a + t))
    (supplies : ∀ t s, device.Supplies (flow' t s).1) :
    colony'.IsAnsweredFrom ports' slowed flow' a T c₀ z₀ p z := by
  obtain ⟨c_start, z_start, c_nonneg, z_nonneg, numbers, signals⟩ := isCourse_later_iff.mp course
  refine isCourse_later_iff.mpr ⟨c_start, z_start, c_nonneg, signed_eq ▸ z_nonneg, fun j => ?_,
    fun k => ?_⟩
  · refine (numbers j).congr_ae T_nonneg (fun _ _ => rfl) ?_
    filter_upwards [change_eq] with t same t_mem
    rw [senses_eq, same t_mem]
  · refine ((signals k).congr T_nonneg (fun _ _ => rfl) (.of_forall fun _ _ => rfl) ?_
      (.of_forall fun t _ => by rw [senses_eq, rate_eq])).congr_flow_ae T_nonneg ?_
        fun t _ => supplies _ _
    · filter_upwards [ports_eq] with t same t_mem
      rw [same t_mem]
    · filter_upwards [flow_eq] with t same t_mem
      change flow (a + t) (colony.senses _) = flow' (a + t) (colony'.senses _)
      rw [senses_eq, same t_mem]

/-- **A course goes on from each of its states.** -/
theorem IsCourse.later_answered (course : colony.IsAnsweredFrom ports slowed flow a T c₀ z₀ p z)
    {r : ℝ} (r_mem : r ∈ Icc 0 T) :
    colony.IsAnsweredFrom ports slowed flow (a + r) (T - r) (fun k => (p r k).fst) (z r)
      (fun t => p (t + r)) fun t => z (t + r) := by
  obtain ⟨-, -, c_nonneg, z_nonneg, numbers, signals⟩ := isCourse_later_iff.mp course
  have inside {t : ℝ} (t_mem : t ∈ Icc 0 (T - r)) : t + r ∈ Icc 0 T :=
    ⟨by linarith [t_mem.1, r_mem.1], by linarith [t_mem.2]⟩
  have clock (t : ℝ) : a + (t + r) = a + r + t := by ring
  refine isCourse_later_iff.mpr ⟨fun k => by rw [zero_add], by rw [zero_add],
    fun t t_mem => c_nonneg _ (inside t_mem), fun t t_mem => z_nonneg _ (inside t_mem),
    fun j => ?_, fun k => ?_⟩
  · have law := (numbers j).restart r_mem
    simp only [add_comm r, clock] at law
    exact law
  · have signal := (signals k).later r_mem
    simp only [clock] at signal
    exact signal

/-- **A course from the last state of another makes a longer one with it.** -/
theorem IsCourse.append_answered (T_nonneg : 0 ≤ T) (S_nonneg : 0 ≤ S)
    (first : colony.IsAnsweredFrom ports slowed flow a T c₀ z₀ p z)
    (second : colony.IsAnsweredFrom ports slowed flow (a + T) S (fun k => (p T k).fst) (z T)
      p' z') :
    ∃ q w, colony.IsAnsweredFrom ports slowed flow a (T + S) c₀ z₀ q w ∧
      ∀ t ∈ Icc 0 T, q t = p t ∧ w t = z t := by
  classical
  let q (t : ℝ) := if t ≤ T then p t else p' (t - T)
  let w (t : ℝ) := if t ≤ T then z t else z' (t - T)
  have early {t : ℝ} (t_mem : t ∈ Icc 0 T) : q t = p t ∧ w t = z t :=
    ⟨ite_eq_left t_mem.2, ite_eq_left t_mem.2⟩
  have after {t : ℝ} (t_pos : 0 < t) : q (t + T) = p' t ∧ w (t + T) = z' t := by
    have over : ¬ t + T ≤ T := by linarith
    simp [q, w, over]
  have first' : colony.IsAnsweredFrom ports slowed flow a T c₀ z₀ q w :=
    first.congr_answered T_nonneg (fun t t_mem => by simp [early t_mem])
      (.of_forall fun t t_mem => (early t_mem).1.symm)
  have second' : colony.IsAnsweredFrom ports slowed flow (a + T) S (fun k => (p T k).fst) (z T)
      (fun t => q (t + T)) fun t => w (t + T) := by
    refine second.congr_answered S_nonneg (fun t t_mem => ?_) ?_
    · rcases t_mem.1.eq_or_lt with rfl | t_pos
      · simpa [q, w] using ⟨second.c_start, second.z_start⟩
      · simp [after t_pos]
    · have zero : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
      filter_upwards [zero] with t nonzero t_mem
      exact (after (lt_of_le_of_ne t_mem.1 nonzero.symm)).1.symm
  refine ⟨q, w, ?_, fun t t_mem => early t_mem⟩
  obtain ⟨c_start, z_start, c_nonneg, z_nonneg, numbers, signals⟩ := isCourse_later_iff.mp first'
  obtain ⟨-, -, c_nonneg', z_nonneg', numbers', signals'⟩ := isCourse_later_iff.mp second'
  have clock (t : ℝ) : a + T + t = a + (t + T) := by ring
  simp only [clock] at numbers' signals'
  refine isCourse_later_iff.mpr ⟨c_start, z_start, fun t t_mem => ?_, fun t t_mem => ?_,
    fun j => (numbers j).append T_nonneg S_nonneg (numbers' j),
      fun k => (signals k).append T_nonneg S_nonneg (signals' k)⟩
  · rcases le_total t T with before | later
    · exact c_nonneg t ⟨t_mem.1, before⟩
    · simpa using c_nonneg' (t - T) (mem_Icc_add t_mem later)
  · rcases le_total t T with before | later
    · exact z_nonneg t ⟨t_mem.1, before⟩
    · simpa using z_nonneg' (t - T) (mem_Icc_add t_mem later)

/-- **A course may go on a little beyond its end.** -/
theorem IsCourse.exists_beyond (course : colony.IsAnsweredFrom ports slowed flow a T c₀ z₀ p z)
    (T_nonneg : 0 ≤ T) (carries : ∀ k, device.CarriesAnswering (ports k) (slowed k) α β)
    (answers : IsTimedRate flow) (supplies : ∀ t s, device.Supplies (flow t s).1)
    (whole : ∀ z i, ∫ x, (colony.near z i).w x ∂device.volume ≤ 1) :
    ∃ S > 0, ∃ q w, colony.IsAnsweredFrom ports slowed flow a (T + S) c₀ z₀ q w ∧
      ∀ t ∈ Icc 0 T, q t = p t ∧ w t = z t := by
  have last : T ∈ Icc 0 T := ⟨T_nonneg, le_rfl⟩
  obtain ⟨S, S_pos, p', z', second⟩ := exists_isCourse_briefly (colony := colony.later (a + T))
    (flow := fun t => flow (a + T + t)) (ports := fun k t => ports k (a + T + t)) (slowed := slowed)
    (c₀ := fun k => (p T k).fst) (z₀ := z T) (fun k => (carries k).later (a + T))
    (answers.later (a + T)) (fun t => supplies (a + T + t)) (course.c_nonneg T last)
    (fun k => (course.signals k).bounded.imp fun _ le => le T last) (course.z_nonneg T last) whole
  exact ⟨S, S_pos, course.append_answered T_nonneg S_pos.le second⟩

end MicroSimulator.MovingColony
