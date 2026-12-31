module

public import MicroSimulator.Coupling.Colony.AnsweringLevels /- CarriesAnswering -/
public import MicroSimulator.Coupling.Colony.NearAnswer /- IsAnsweredFrom -/
public import MicroSimulator.WellPosedness.Equations.Moving /- isTimedRate_flowOf -/
public import MicroSimulator.WellPosedness.Equations.Slowing /- slowedOf -/

/-!
# What stands outside the ports, among the cells

Cells that turn the flow around in a port that holds a pressure change the medium outside it. So the
levels of the signals follow the flow, and the flow follows what the cells sense: their numbers, and
what they read of the signals, since that may tell how fast they swim.

Numbers change at bounded rates, and what a cell reads need not. The theory of transport needs
levels that change at bounded rates, so it needs levels that follow the numbers alone. The check
sees to this in one of two ways. Either the cells cannot change what stands outside the ports, or no
signal tells how fast they swim, and then the flow itself follows the numbers alone. In both cases
the levels are those of the flow among cells that read nothing, `Model.level_flowOf`. These are
`Model.portsOf`, and the device carries the signals between them, `Model.carries_of_isSound`. So the
cells and their signals have one course under each program, `Model.IsCourseBy`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State} {limits : model.Limits} {reach : ℝ}

/-- **The levels of the ports among cells with the numbers `z`**, which are those of cells that read
nothing. -/
noncomputable def portsOf (start : model.State) (k : Fin model.names.signals)
    (now : model.Statement) (z : Number start → ℝ) : ℕ → ℝ :=
  model.level k now (flowOf ((0, z) : Sensed start) now.1).1

/-! ### The levels follow the numbers -/

/-- Cells whose speed follows no signal swim alike, whatever they read. -/
theorem swimOf_eq (alike : model.swimsAlike) (s : Sensed start) (i : start.alive) :
    swimOf s i = swimOf ((0, s.2) : Sensed start) i := by
  have each := of_decide_eq_true alike (start.cell i).mark.strain
  unfold swimOf Strain.valueOf
  cases rule_eq : (strainAt i).swimming with
  | none => rfl
  | some rule =>
    rw [rule_eq] at each
    refine Expression.value_eq_of_followsSignals (by simpa using each) rfl rfl
      fun terminal ne => ?_
    cases terminal <;> first | rfl | exact absurd rfl ne

/-- So the flow among them does not depend on what they read. -/
theorem flowOf_eq (alike : model.swimsAlike) (s : Sensed start) (P : model.Settings) :
    flowOf s P = flowOf ((0, s.2) : Sensed start) P := by
  have returns : returnOf s = returnOf ((0, s.2) : Sensed start) := funext fun i => by
    unfold returnOf
    rw [swimOf_eq alike]
  unfold flowOf fluidMotionOf
  simp only [returns]

/-- Flows among cells that sense different things differ by one that brings in nothing through a
port that states its speed. -/
theorem flowOf_sub_mem (s s' : Sensed start) (P : model.Settings) :
    (flowOf s P).1 - (flowOf s' P).1 ∈ model.device.holding model.stating := by
  by_cases answers : model.answers
  · have := isFiniteMeasure_of_answers answers
    have free (s : Sensed start) := (resisted_fluidMotionOf answers s P).sub_mem
    have both := Submodule.sub_mem _ (free s) (free s')
    rw [sub_sub_sub_cancel_right] at both
    exact both.2
  · have same : flowOf s P = flowOf s' P := by
      unfold flowOf fluidMotionOf
      rw [dite_eq_right answers, dite_eq_right answers]
    rw [same, sub_self]
    exact Submodule.zero_mem _

/-- **The levels follow the numbers alone**, where the check covers the flow. -/
theorem level_flowOf (sound : model.isSound) (covered : model.isCovered)
    (bounded : Bornology.IsBounded model.device.Ω) (k : Fin model.names.signals)
    {now : model.Statement} (stated : IsStated now) (s : Sensed start) :
    model.level k now (flowOf s now.1).1 = portsOf start k now s.2 := by
  by_cases answers : model.answers
  · have enabled : model.flowFeedback.enabled := by
      unfold Model.answers at answers
      split at answers <;> simp_all
    have feedback := (covers_of_isCovered covered).2
    simp only [coversFeedback, enabled, Bool.not_true, Bool.false_or, Bool.or_eq_true] at feedback
    rcases feedback with settles | alike
    · exact level_eq_of_sub_mem (opensApart_of_isSound sound) bounded settles k stated
        (flowOf_sub_mem s _ _)
    · rw [flowOf_eq alike]
      rfl
  · rw [portsOf, flowOf_eq_fluid answers, flowOf_eq_fluid answers]

/-- So a concentration that stands at the levels of the flow stands at those of the numbers. -/
theorem mem_solutes_flowOf (sound : model.isSound) (covered : model.isCovered)
    (bounded : Bornology.IsBounded model.device.Ω) (k : Fin model.names.signals)
    {now : model.Statement} (stated : IsStated now) (s : Sensed start)
    (q : model.device.SoluteField) :
    q ∈ model.device.solutes (model.level k now (flowOf s now.1).1) ↔
      q ∈ model.device.solutes (portsOf start k now s.2) := by
  rw [level_flowOf sound covered bounded k stated]

/-! ### They change gradually -/

variable (sound : model.isSound) (inRange : InRange limits reach start)
  {now : ℝ → model.Statement} (program : IsProgram now)
include sound inRange

omit inRange in
/-- **The levels vary continuously** with the colony, with what is stated, and with the numbers. -/
theorem locallyLipschitz_portsOf (k : Fin model.names.signals) (n : ℕ) : LocallyLipschitz
    fun p : Alike limits reach start × model.Statement × (Number start → ℝ) =>
      portsOf p.1.state k p.2.1 p.2.2 n := by
  have states : LocallyLipschitz
      fun p : Alike limits reach start × model.Statement × (Number start → ℝ) => p.2.1 :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have numbers : LocallyLipschitz
      fun p : Alike limits reach start × model.Statement × (Number start → ℝ) => p.2.2 :=
    (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz
  have along : LocallyLipschitz
      fun p : Alike limits reach start × model.Statement × (Number start → ℝ) =>
        (p.1, p.2.1.1, ((0, p.2.2) : Sensed start)) :=
    LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((LipschitzWith.prod_fst.locallyLipschitz.comp states).prodMk
        ((LocallyLipschitz.const _).prodMk numbers))
  have flows : LocallyLipschitz
      fun p : Alike limits reach start × model.Statement × (Number start → ℝ) =>
        flowOf (start := p.1.state) ((0, p.2.2) : Sensed start) p.2.1.1 :=
    fun p => (locallyLipschitz_flowOf sound).comp along p
  have enters : LocallyLipschitz
      fun p : Alike limits reach start × model.Statement × (Number start → ℝ) =>
        model.device.intake n (flowOf (start := p.1.state) ((0, p.2.2) : Sensed start) p.2.1.1) :=
    fun p => (model.device.intake n).lipschitzWith.locallyLipschitz.comp flows p
  exact locallyLipschitz_level k states enters

omit sound inRange in
/-- **Only a port has a level.** -/
theorem portsOf_eq_zero (k : Fin model.names.signals) {n : ℕ} (n_notMem : n ∉ model.numbers)
    (now : model.Statement) (z : Number start → ℝ) : portsOf start k now z n = 0 :=
  level_eq_zero _ n_notMem _ _

/-- So they do for one colony. -/
theorem locallyLipschitz_portsOf_self (k : Fin model.names.signals) (n : ℕ) :
    LocallyLipschitz fun p : model.Statement × (Number start → ℝ) => portsOf start k p.1 p.2 n :=
  (locallyLipschitz_portsOf (limits := limits) (reach := reach) sound k n).at_self inRange

include program in
/-- **Along gentle courses of the numbers the levels change gradually**, all alike. -/
theorem isGradual_portsOf (k : Fin model.names.signals) (S : ℝ≥0) (a : ℝ) (n : ℕ) :
    IsGradual fun (z : gentle (Number start) S) t => portsOf start k (now (a + t)) (z.1 t) n :=
  (((program.gradual a).reindex fun _ => ()).prodMk
    (.of_lipschitzWith (fun z => z.2.1) fun z => z.2.2)).comp
      (locallyLipschitz_portsOf_self sound inRange k n)

/-- **The levels follow what is stated and the numbers**, at one rate for all of a size of at most
`R`. -/
theorem exists_portsOf_sub_le (R : ℝ) : ∃ K, 0 ≤ K ∧ ∀ (now now' : model.Statement)
    (z z' : Number start → ℝ), ‖now‖ ≤ R → ‖now'‖ ≤ R → ‖z‖ ≤ R → ‖z'‖ ≤ R → ∀ k n,
      |portsOf start k now z n - portsOf start k now' z' n| ≤
        K * (‖now - now'‖ + ‖z - z'‖) := by
  choose K K_nonneg near using fun (k : Fin model.names.signals) (n : ℕ) =>
    IsLipschitzWithin.of_locallyLipschitz (R := R) (locallyLipschitz_portsOf_self sound inRange k n)
  have part_nonneg (k) : 0 ≤ ∑ n ∈ model.numbers, K k n := Finset.sum_nonneg fun n _ => K_nonneg k n
  refine ⟨∑ k, ∑ n ∈ model.numbers, K k n, Finset.sum_nonneg fun k _ => part_nonneg k,
    fun now now' z z' now_le now'_le z_le z'_le k n => ?_⟩
  by_cases n_mem : n ∈ model.numbers
  · refine (near k n (now, z) (now', z') (max_le now_le z_le) (max_le now'_le z'_le)).trans
      (mul_le_mul ((Finset.single_le_sum (fun n _ => K_nonneg k n) n_mem).trans
        (Finset.single_le_sum (fun k _ => part_nonneg k) (Finset.mem_univ k))) ?_ (norm_nonneg _)
          (Finset.sum_nonneg fun k _ => part_nonneg k))
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  · rw [portsOf, portsOf, level_eq_zero k n_mem, level_eq_zero k n_mem, sub_zero, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun k _ => part_nonneg k) (by positivity)

/-- **Whatever the cells sense and whatever is stated, no reservoir runs dry.** -/
theorem supplies_flowOf (covered : model.isCovered) (bounded : Bornology.IsBounded model.device.Ω)
    {now : model.Statement} (stated : IsStated now) (s : Sensed start) :
    model.device.Supplies (flowOf s now.1).1 := by
  have each (t : ℝ) := supplies_flowOf_settings sound covered bounded s t
  have flows : Continuous fun p : model.Settings × Sensed start => flowOf p.2 p.1 :=
    ((locallyLipschitz_flowOf sound).at_self inRange).continuous
  have follows : Continuous fun now : model.Statement => (flowOf s now.1).1 :=
    continuous_subtype_val.comp
      (flows.comp (f := fun now : model.Statement => (now.1, s)) (by fun_prop))
  have drawn : Continuous model.device.overflow :=
    continuous_const.sub model.device.draw.continuous
  exact ⟨(each 0).apart, stated.of_isClosed (p := fun now =>
    0 ≤ model.device.overflow (flowOf s now.1).1) (isClosed_le continuous_const
      (drawn.comp follows)) fun t => (each t).overflow_nonneg⟩

include program in
/-- **The device of a sound model that is covered carries its signals**, between ports whose levels
answer the cells. -/
theorem carries_of_isSound (bounded : Bornology.IsBounded model.device.Ω)
    {k : Fin model.names.signals} {α β : ℝ}
    (diffuses : model.device.DiffusesAmong (slowedOf start k) α β) :
    model.device.CarriesAnswering (fun t => portsOf start k (now t)) (slowedOf start k) α β where
  inside := bounded
  diffuses := diffuses
  stepped S a T T_nonneg := by
    rw [image_eq_range]
    exact Device.isStepped_of_isGradual (nonempty_solutes (opensApart_of_isSound sound))
      model.numbers (fun _ _ n_notMem _ => level_eq_zero k n_notMem _ _)
        (isGradual_portsOf sound inRange program k S a) T_nonneg
  near R := by
    obtain ⟨B, -, stated_le⟩ := model.exists_norm_statement_le
    obtain ⟨K, K_nonneg, near⟩ := exists_portsOf_sub_le sound inRange (max B R)
    refine ⟨K, K_nonneg, fun t z z' z_le z'_le n => ?_⟩
    have now_le := (stated_le _ (program.stated t)).trans (le_max_left B R)
    simpa using near (now t) (now t) z z' now_le now_le (z_le.trans (le_max_right _ _))
      (z'_le.trans (le_max_right _ _)) k n
  level_nonneg _ _ := level_nonneg k _ _
  level_bounded := ⟨model.highest k, fun t _ _ => level_le_highest k (program.stated t) _ _⟩

/-- **Courses of the cells of a document and its signals under a program**, from the time `a`. -/
abbrev IsCourseBy [IsFiniteMeasure model.device.volume]
    (weights : Weights start model.device.volume) (a T : ℝ)
    (c₀ : Fin model.names.signals → Lp ℝ 2 model.device.volume) (z₀ : Number start → ℝ)
    (c : ℝ → Fin model.names.signals → model.device.SoluteField) (z : ℝ → Number start → ℝ) :
    Prop :=
  (movingBy sound inRange program weights).IsAnsweredFrom (fun k t => portsOf start k (now t))
    (slowedOf start) (fun t s => flowOf s (now t).1) a T c₀ z₀ c z

/-- **From each start there is one**, for as long as it lasts. -/
theorem IsCourseBy.unique [IsFiniteMeasure model.device.volume]
    {weights : Weights start model.device.volume} {a T : ℝ}
    {c₀ : Fin model.names.signals → Lp ℝ 2 model.device.volume} {z₀ : Number start → ℝ}
    {c c' : ℝ → Fin model.names.signals → model.device.SoluteField} {z z' : ℝ → Number start → ℝ}
    (bounded : Bornology.IsBounded model.device.Ω)
    (course : IsCourseBy sound inRange program weights a T c₀ z₀ c z)
    (course' : IsCourseBy sound inRange program weights a T c₀ z₀ c' z') (T_nonneg : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, (∀ k, (c t k).fst = (c' t k).fst) ∧ z t = z' t := by
  obtain ⟨α, β, diffuses⟩ := model.exists_diffusesAmong bounded
  exact course.unique_answered course'
    (fun k => carries_of_isSound sound inRange program bounded (diffuses inRange k))
      (isTimedRate_flowOf sound program inRange) T_nonneg

end MicroSimulator.Model
