module

public import MicroSimulator.Coupling.Colony.JoinedCourse /- IsCourse.exists_beyond -/
public import MicroSimulator.WellPosedness.Equations.Signals /- isCourse_isSolution -/

/-!
# From one jump to the next

What the ports and the media state may jump, but at no time do the jumps pile up: just before each
time and just after it there is a stretch without one. Over such a stretch the document states what
some program states that never jumps, `Model.exists_program_between`. It goes on from the end as if
no jump came there.

So the solution of a document is, over the stretch, a course under this program, and this course
goes on for a while where the document jumps, `Model.exists_course_between`. A run that takes its
last step across the jump can be held against it.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace MicroSimulator.Model

open Document MovingColony

variable {model : Model} {start : model.State} {limits : model.Limits} {reach T : ℝ}

/-- What the ports state at a time they still state just after. -/
theorem continuousWithinAt_settings (t : ℝ) : ContinuousWithinAt model.settings (Ici t) t := by
  refine continuousWithinAt_pi.mpr fun n => ?_
  change ContinuousWithinAt (fun t => (model.portAt n).elim 0 _) _ _
  cases model.portAt n with
  | none => exact continuousWithinAt_const
  | some port => exact port.value.continuousWithinAt_value t

/-- **Over a stretch without a jump the document states what a program does that never jumps.** At
the start of the stretch the ports state the same as well. -/
theorem exists_program_between {b b' : ℝ} (lt : b < b') {C : ℝ≥0}
    (steady : LipschitzOnWith C model.statement (Ioo b b')) :
    ∃ now, IsProgram now ∧ (∃ K, LipschitzWith K now) ∧
      (∀ t ∈ Ioo b b', now t = model.statement t) ∧ (now b).1 = model.settings b := by
  obtain ⟨through, lipschitz, same⟩ := steady.extend_finite_dimension
  let now (t : ℝ) : model.Statement := through (projIcc b b' lt.le t)
  have now_lipschitz := lipschitz.comp
    ((LipschitzWith.subtype_val _).comp (LipschitzWith.projIcc lt.le))
  have now_eq {t : ℝ} (t_mem : t ∈ Ioo b b') : now t = model.statement t := by
    simp only [now, projIcc_of_mem lt.le (Ioo_subset_Icc_self t_mem)]
    exact (same t_mem).symm
  refine ⟨now, ⟨fun t => ?_, fun a => ?_, now_lipschitz.continuous.stronglyMeasurable⟩,
    ⟨_, now_lipschitz⟩, fun t t_mem => now_eq t_mem, ?_⟩
  · have inside : (projIcc b b' lt.le t : ℝ) ∈ closure (Ioo b b') := by
      rw [closure_Ioo lt.ne]
      exact (projIcc b b' lt.le t).2
    exact map_mem_closure (f := through) lipschitz.continuous inside fun s s_mem =>
      ⟨s, same s_mem⟩
  · exact .of_lipschitzWith (fun _ => now_lipschitz.comp ((isometry_add_left a).lipschitzWith))
      fun _ => le_rfl
  · have after : Ioo b b' ∈ 𝓝[>] b := Ioo_mem_nhdsGT lt
    have one : Tendsto (fun t => (now t).1) (𝓝[>] b) (𝓝 (now b).1) :=
      (now_lipschitz.continuous.fst.tendsto b).mono_left nhdsWithin_le_nhds
    have two : Tendsto model.settings (𝓝[>] b) (𝓝 (model.settings b)) :=
      (continuousWithinAt_settings b).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    refine tendsto_nhds_unique one (two.congr' ?_)
    filter_upwards [after] with t t_mem
    rw [now_eq t_mem]
    rfl

variable (sound : model.isSound) (inRange : InRange limits reach start)
  [IsFiniteMeasure model.device.volume] {weights : Weights start model.device.volume}
  {now now' : ℝ → model.Statement} (program : IsProgram now) (program' : IsProgram now')
  {a : ℝ} {c₀ : Fin model.names.signals → Lp ℝ 2 model.device.volume} {z₀ : Number start → ℝ}
  {c : ℝ → Fin model.names.signals → model.device.SoluteField} {z : ℝ → Number start → ℝ}
include sound inRange

seal changeAt in
/-- **What counts of a program is what is stated at almost every time.** -/
theorem IsCourseBy.congr_program (covered : model.isCovered)
    (bounded : Bornology.IsBounded model.device.Ω)
    (course : IsCourseBy sound inRange program weights a T c₀ z₀ c z) (T_nonneg : 0 ≤ T)
    (same : ∀ᵐ t, t ∈ Icc 0 T → now (a + t) = now' (a + t)) :
    IsCourseBy sound inRange program' weights a T c₀ z₀ c z := by
  refine IsCourse.congr_rates (colony := movingBy sound inRange program weights)
    (colony' := movingBy sound inRange program' weights)
    (ports := fun k t => portsOf start k (now t))
    (ports' := fun k t => portsOf start k (now' t)) (slowed := slowedOf start)
    (flow := fun t s => flowOf s (now t).1) (flow' := fun t s => flowOf s (now' t).1)
    course T_nonneg rfl rfl rfl ?_ ?_ ?_ fun t s =>
      supplies_flowOf sound inRange covered bounded (program'.stated t) s
  · filter_upwards [same] with t same t_mem
    exact congrArg (fun now : model.Statement => changeAt now.1) (same t_mem).symm
  · filter_upwards [same] with t same t_mem k
    rw [same t_mem]
  · filter_upwards [same] with t same t_mem
    rw [same t_mem]

/-- **A course under the document goes on over the next jump** as if none came. It is followed from
the time `r` on for the time `L`, in which the document states what the program does, and for a
while longer. -/
theorem exists_course_between (covered : model.isCovered)
    (bounded : Bornology.IsBounded model.device.Ω) (tents : weights.AreTents)
    (course : IsCourseBy sound inRange isProgram_statement weights a T c₀ z₀ c z) {r L : ℝ}
    (r_nonneg : 0 ≤ r) (L_nonneg : 0 ≤ L) (ends : r + L ≤ T)
    (same : ∀ t ∈ Ioo (a + r) (a + r + L), now t = model.statement t) :
    ∃ S > 0, ∃ c' z', IsCourseBy sound inRange program weights (a + r) (L + S)
      (fun k => (c r k).fst) (z r) c' z' ∧ ∀ t ∈ Icc 0 L, c' t = c (t + r) ∧ z' t = z (t + r) := by
  obtain ⟨α, β, diffuses⟩ := model.exists_diffusesAmong bounded
  have later := (course.later_answered ⟨r_nonneg, by linarith⟩).mono (T' := L)
    ⟨L_nonneg, by linarith⟩
  have stretch : IsCourseBy sound inRange program weights (a + r) L (fun k => (c r k).fst) (z r)
      (fun t => c (t + r)) fun t => z (t + r) := by
    refine IsCourseBy.congr_program sound inRange isProgram_statement program covered bounded later
      L_nonneg ?_
    have ends : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ L := by
      refine Filter.Eventually.and ?_ ?_ <;> simp [ae_iff]
    filter_upwards [ends] with t ⟨first, last⟩ t_mem
    have t_pos := lt_of_le_of_ne t_mem.1 first.symm
    have t_lt := lt_of_le_of_ne t_mem.2 last
    exact (same _ ⟨by linarith, by linarith⟩).symm
  exact stretch.exists_beyond L_nonneg
    (fun k => carries_of_isSound sound inRange program bounded (diffuses inRange k))
    (isTimedRate_flowOf sound program inRange)
    (fun t s => supplies_flowOf sound inRange covered bounded (program.stated t) s)
    tents.integral_near_le

end MicroSimulator.Model
