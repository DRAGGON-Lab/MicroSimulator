module

public import MicroSimulator.Coupling.Colony.AnsweringLevels /- CarriesAnswering -/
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
`Model.portsOf`, and the device carries the signals between them, `Model.carries_of_isSound`.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State} {limits : model.Limits} {reach : ℝ}

/-- **The levels of the ports among cells with the numbers `z`**, which are those of cells that read
nothing. -/
noncomputable def portsOf (start : model.State) (k : Fin model.names.signals) (t : ℝ)
    (z : Number start → ℝ) : ℕ → ℝ :=
  model.level k t (flowOf ((0, z) : Sensed start) (model.settings t)).1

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
    (bounded : Bornology.IsBounded model.device.Ω) (k : Fin model.names.signals) (t : ℝ)
    (s : Sensed start) :
    model.level k t (flowOf s (model.settings t)).1 = portsOf start k t s.2 := by
  by_cases answers : model.answers
  · have enabled : model.flowFeedback.enabled := by
      unfold Model.answers at answers
      split at answers <;> simp_all
    have feedback := (covers_of_isCovered covered).2
    simp only [coversFeedback, enabled, Bool.not_true, Bool.false_or, Bool.or_eq_true] at feedback
    rcases feedback with settles | alike
    · exact level_eq_of_sub_mem (opensApart_of_isSound sound) bounded settles k t
        (flowOf_sub_mem s _ _)
    · rw [flowOf_eq alike]
      rfl
  · rw [portsOf, flowOf_eq_fluid answers, flowOf_eq_fluid answers]

/-- So a concentration that stands at the levels of the flow stands at those of the numbers. -/
theorem mem_solutes_flowOf (sound : model.isSound) (covered : model.isCovered)
    (bounded : Bornology.IsBounded model.device.Ω) (k : Fin model.names.signals) (t : ℝ)
    (s : Sensed start) (q : model.device.SoluteField) :
    q ∈ model.device.solutes (model.level k t (flowOf s (model.settings t)).1) ↔
      q ∈ model.device.solutes (portsOf start k t s.2) := by
  rw [level_flowOf sound covered bounded]

/-! ### They change gradually -/

variable (sound : model.isSound) (inRange : InRange limits reach start)
include sound inRange

/-- The flow follows the numbers and what the ports state. -/
private theorem locallyLipschitz_flow : LocallyLipschitz
    fun p : model.Settings × (Number start → ℝ) => flowOf ((0, p.2) : Sensed start) p.1 := by
  have senses : LocallyLipschitz fun p : model.Settings × (Number start → ℝ) =>
      (p.1, ((0, p.2) : Sensed start)) :=
    LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((LocallyLipschitz.const _).prodMk LipschitzWith.prod_snd.locallyLipschitz)
  have flows : LocallyLipschitz fun p : model.Settings × Sensed start => flowOf p.2 p.1 :=
    (locallyLipschitz_flowOf sound).at_self inRange
  exact fun p => flows.comp senses p

/-- **Along gentle courses of the numbers the levels change gradually**, all alike. -/
theorem isGradual_portsOf (k : Fin model.names.signals) (S : ℝ≥0) (a : ℝ) (n : ℕ) :
    IsGradual fun (z : gentle (Number start) S) t => portsOf start k (a + t) (z.1 t) n := by
  have stated : IsGradual fun (_ : gentle (Number start) S) t => model.settings (a + t) :=
    .pi fun n => ((model.isPiecewiseLine_stated n).later a).isGradual
  have numbers : IsGradual fun (z : gentle (Number start) S) t => z.1 t :=
    .of_lipschitzWith (fun z => z.2.1) fun z => z.2.2
  have follows := (model.device.intake n).lipschitzWith.locallyLipschitz.comp
    (locallyLipschitz_flow sound inRange)
  exact isGradual_level k a ((stated.prodMk numbers).comp follows)

/-- **The levels follow the numbers** at one rate at all times, for numbers of a size of at most
`R`. -/
theorem exists_portsOf_sub_le (k : Fin model.names.signals) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ t z z', ‖z‖ ≤ R → ‖z'‖ ≤ R → ∀ n,
      |portsOf start k t z n - portsOf start k t z' n| ≤ K * ‖z - z'‖ := by
  obtain ⟨N, N_nonneg, levels⟩ := exists_level_sub_le k
  obtain ⟨K, K_nonneg, flows⟩ := (isTimedRate_flowOf sound inRange).near R
  refine ⟨N * K, by positivity, fun t z z' z_le z'_le n => (levels t _ _ n).trans ?_⟩
  have size (z : Number start → ℝ) : ‖((0, z) : Sensed start)‖ = ‖z‖ := by
    simp [Prod.norm_def]
  have moved := flows t (0, z) (0, z') ((size z).trans_le z_le) ((size z').trans_le z'_le)
  rw [Prod.mk_sub_mk, sub_zero, size] at moved
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left moved N_nonneg

/-- **The device of a sound model that is covered carries its signals**, between ports whose levels
answer the cells. -/
theorem carries_of_isSound (bounded : Bornology.IsBounded model.device.Ω)
    {k : Fin model.names.signals} {α β : ℝ}
    (diffuses : model.device.DiffusesAmong (slowedOf start k) α β) :
    model.device.CarriesAnswering (portsOf start k) (slowedOf start k) α β where
  inside := bounded
  diffuses := diffuses
  stepped S a T T_nonneg := by
    rw [image_eq_range]
    exact Device.isStepped_of_isGradual (nonempty_solutes (opensApart_of_isSound sound))
      model.numbers (fun _ _ n_notMem _ => level_eq_zero k n_notMem _ _)
        (isGradual_portsOf sound inRange k S a) T_nonneg
  near := exists_portsOf_sub_le sound inRange k
  level_nonneg _ _ := level_nonneg k _ _
  level_bounded := ⟨model.highest k, fun _ _ => level_le_highest k _ _⟩

end MicroSimulator.Model
