module

public import MicroSimulator.Document.Check.Valid /- opensApart -/
public import MicroSimulator.Document.Meaning.Reservoirs /- Model.device -/
public import MicroSimulator.Document.Meaning.Resistance /- Model.resistance -/
public import MicroSimulator.Document.Meaning.Schedule /- Schedule.value -/
public import MicroSimulator.Flow.Steady.Driven /- driven, Push -/
public import MicroSimulator.Transport.Signals.Gradual /- IsGradual -/

/-!
# The ports of a chamber

A chamber may have any number of ports, each a rectangle in one of its sides from the floor to the
ceiling. Some state the speed of the fluid there and the others a pressure. `Model.push` is what
they do to the fluid, and it is linear in what they state. `Model.fluid` is the flow that they drive
against what resists it, `Model.resistance`: the friction of the floor and the ceiling, or viscosity
where the flow is resolved over the depth. Walls that block signals stand in its way, and it goes
around them.

It is the steady flow between ports of which each that holds a pressure holds the one that
it states, `Model.exists_isSteady_fluid`. A port that states a speed takes the pressure that it
needs for that, and it carries the speed times its open area, whatever stands behind it,
`Model.intake_fluid_of_statesSpeed`. This is possible if fluid gets from it to a port that holds a
pressure, and the check finds a way, `Model.admits_of_hasWays`. Cells that hold the fluid back turn
it aside, and these ports still carry their speeds: the cells add only flows that bring in nothing
there, `Model.freeMotions`. If one port alone holds a pressure, then what it carries is as settled
as the speeds, whatever the cells do, `Model.intake_eq_of_sub_mem`. Between several that do the
cells may turn the flow around.

Outside a port through which fluid enters stands the inlet medium, and outside one through which it
leaves the outlet medium, unless the port states its own. `Model.level` is the concentration of a
signal there. A port that states a speed goes from one medium to the other at once, when its
schedule does. One that holds a pressure does so gradually, as the flow in it turns: what stands
outside is a mixture, `Model.share`, until the fluid enters at 1 µm a minute. So the level varies
continuously with the flow, `Model.locallyLipschitz_level`. All of this depends on the time only
through what the ports and the media state then, a `Model.Statement`. A port onto a reservoir stands
at the concentration of the reservoir, whichever way the fluid goes, and its level says nothing.

Two ports that touch would not do. At different pressures they would drive an infinite flux around
the edge between them, and at different levels no concentration of finite energy would stand at
both.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace MicroSimulator

open Document

namespace Model

variable (model : Model)

/-! ### The flow -/

variable {model} in
/-- What it means to be one that states a speed. -/
theorem mem_stating_iff {n : ℕ} :
    n ∈ model.stating ↔ ∃ port, model.portAt n = some port ∧ port.statesSpeed := by
  have listed (port) (port_eq : model.portAt n = some port) : n ∈ model.numbers := by
    by_contra n_notMem
    simp [portAt_eq_none n_notMem] at port_eq
  simp only [stating, Finset.mem_filter, Option.any_eq_true]
  exact ⟨fun found => found.2, fun ⟨port, port_eq, states⟩ =>
    ⟨listed port port_eq, port, port_eq, states⟩⟩

/-- **What a port states** at the time `t`, a speed or a pressure. -/
noncomputable def stated (n : ℕ) (t : ℝ) : ℝ :=
  (model.portAt n).elim 0 (·.value.value t)

/-- **What a port does to the fluid** for each unit of what it states: it lets in the fluid that
crosses its open area at the speed one, or pushes with the pressure one. -/
noncomputable def pushOne (n : ℕ) : model.resistance.Push :=
  if n ∈ model.stating then
    (model.device.portArea n • model.resistance.carrier model.stating n, 0)
  else (0, -(model.device.mark n).snd)

/-- **What the ports may state**: a number for each. -/
abbrev Settings : Type := model.numbers → ℝ

/-- **What they state** at the time `t`. -/
noncomputable def settings (t : ℝ) : model.Settings := fun n => model.stated n t

/-- **The push of the ports** on the fluid is linear in what they state. -/
noncomputable def pushes : model.Settings →L[ℝ] model.resistance.Push :=
  ∑ n : model.numbers, (ContinuousLinearMap.proj n).smulRight (model.pushOne n)

/-- A number for each port, which is zero for what is none. -/
noncomputable def forPort (P : model.Settings) (n : ℕ) : ℝ :=
  if here : n ∈ model.numbers then P ⟨n, here⟩ else 0

/-- What is stated for a port is what it states. -/
theorem forPort_settings (n : ℕ) (t : ℝ) :
    model.forPort (model.settings t) n = model.stated n t := by
  unfold forPort
  split_ifs with here
  · rfl
  · rw [stated, portAt_eq_none here]
    rfl

/-- **The push of the ports** is the sum of what each does. -/
theorem pushes_eq (P : model.Settings) :
    model.pushes P = ∑ n ∈ model.numbers, model.forPort P n • model.pushOne n := by
  rw [pushes, sum_apply, ← Finset.sum_coe_sort model.numbers fun n =>
    model.forPort P n • model.pushOne n]
  exact Finset.sum_congr rfl fun n _ => by simp [forPort]

/-- **The push of the ports** at the time `t`. -/
noncomputable def push (t : ℝ) : model.resistance.Push := model.pushes (model.settings t)

/-- It is the sum of what each does. -/
theorem push_eq (t : ℝ) :
    model.push t = ∑ n ∈ model.numbers, model.stated n t • model.pushOne n := by
  simp only [push, pushes_eq, forPort_settings]

/-- What a port states moves along lines. -/
theorem isPiecewiseLine_stated (n : ℕ) : IsPiecewiseLine (model.stated n) := by
  unfold stated
  cases model.portAt n with
  | none => exact .const 0
  | some port => exact Schedule.isPiecewiseLine_value _

/-- **What the ports and the media state at one time**: a number for each port, how much of what
stands outside it is the inlet medium if it states its speed, and the concentration of each signal
in the inlet medium. -/
abbrev Statement : Type := model.Settings × model.Settings × (Fin model.names.signals → ℝ)

/-- What the ports state can be measured in time. -/
theorem stronglyMeasurable_settings : StronglyMeasurable model.settings := by
  refine (measurable_pi_iff.mpr fun n => ?_).stronglyMeasurable
  unfold settings stated
  cases model.portAt n with
  | none => exact measurable_const
  | some port => exact Schedule.measurable_value _

/-- **It is never greater than some bound.** -/
theorem exists_norm_settings_le : ∃ U : ℝ, 0 ≤ U ∧ ∀ t, ‖model.settings t‖ ≤ U := by
  have each (n : model.numbers) : ∃ B : ℝ, ∀ t, |model.stated n t| ≤ B := by
    unfold stated
    cases model.portAt n with
    | none => exact ⟨0, fun _ => abs_zero.le⟩
    | some port => exact port.value.exists_abs_value_le
  choose B le using each
  have B_nonneg (n) : 0 ≤ B n := (abs_nonneg _).trans (le n 0)
  exact ⟨∑ n, B n, Finset.sum_nonneg fun n _ => B_nonneg n, fun t =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun n _ => B_nonneg n)).mpr fun n =>
      (le n t).trans (Finset.single_le_sum (fun n _ => B_nonneg n) (Finset.mem_univ n))⟩

/-- Nor is their push. -/
theorem exists_norm_push_le : ∃ U : ℝ, 0 ≤ U ∧ ∀ t, ‖model.push t‖ ≤ U := by
  obtain ⟨U, U_nonneg, le⟩ := model.exists_norm_settings_le
  exact ⟨_, by positivity, fun t => (model.pushes.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (le t) (norm_nonneg _))⟩

/-- **The flow that ports drive** through the device, by what they state. -/
noncomputable def drives : model.Settings →L[ℝ] model.device.Flow :=
  model.resistance.velocity.comp ((model.resistance.driven model.stating).comp model.pushes)

/-- **The flow that a document states**, which its ports drive through the device. -/
noncomputable def fluid (t : ℝ) : model.device.Flow := model.drives (model.settings t)

/-- **The motions that cells may add** to the one that the ports drive: those that bring in nothing
through a port that states a speed. -/
noncomputable abbrev freeMotions : Submodule ℝ model.device.VelocityField :=
  model.resistance.holding model.stating

/-- **The device is bounded, or the fluid in it is still.** In a device without end no port
opens. -/
theorem isBounded_or_still :
    Bornology.IsBounded model.device.Ω ∨ ∀ P, model.drives P = 0 := by
  suffices still : Bornology.IsBounded model.shell.Ω ∨ model.numbers = ∅ from
    still.imp_right fun none P => by
      change model.resistance.velocity (model.resistance.driven _ (model.pushes P)) = 0
      rw [pushes_eq, none, Finset.sum_empty, map_zero, map_zero]
  unfold shell numbers
  match model.environment.device with
  | .chamber walls (some lattice) blocks ports =>
    exact .inl ((isBounded_boxRegion lattice.low lattice.high).subset (Wall.cutAll_subset _))
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. => exact .inr rfl

/-- **The flow can be measured in time.** -/
theorem stronglyMeasurable_fluid : StronglyMeasurable model.fluid :=
  model.drives.continuous.comp_stronglyMeasurable model.stronglyMeasurable_settings

/-- **It never has more than some energy.** -/
theorem exists_norm_fluid_le : ∃ U : ℝ, 0 ≤ U ∧ ∀ t, ‖model.fluid t‖ ≤ U := by
  obtain ⟨U, U_nonneg, le⟩ := model.exists_norm_settings_le
  exact ⟨_, by positivity, fun t => (model.drives.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (le t) (norm_nonneg _))⟩

/-! ### The levels of the ports -/

/-- **Fluid enters through a port that states its speed** at the time `t`. At rest the inlet medium
still stands outside such a port of a chamber. -/
def Enters {names : Vocabulary} (port : Port names) (t : ℝ) : Prop :=
  if port.feedsAtRest then 0 ≤ port.value.value t else 0 < port.value.value t

open Classical in
/-- **What the document states** at the time `t`. -/
noncomputable def statement (t : ℝ) : model.Statement :=
  (model.settings t, fun n => (model.portAt n).elim 0 fun port => if Enters port t then 1 else 0,
    fun k => (model.environment.media k).inlet.value t)

/-- **How much of what stands outside a port is the inlet medium**, where the flow `e` enters: all
or nothing where the port states its speed. Where it holds a pressure the share rises along a line,
from none at rest to all where the fluid enters at the speed `Environment.mediaBlend`. -/
noncomputable def share (n : ℕ) (port : Port model.names) (now : model.Statement) (e : ℝ) : ℝ :=
  max 0 (min 1 (if port.statesSpeed then model.forPort now.2.1 n else
    e / ((model.environment.mediaBlend : ℚ) * model.device.portArea n)))

/-- **The concentration of a signal in the medium that enters**, which is never negative. -/
noncomputable def inletOf (k : Fin model.names.signals) (now : model.Statement) : ℝ :=
  max 0 (now.2.2 k)

/-- **The concentration of a signal outside a port** where the flow `e` enters: what the port states
or, where it states nothing, that of the mixture of what enters and leaves there. -/
noncomputable def outside (k : Fin model.names.signals) (n : ℕ) (port : Port model.names)
    (now : model.Statement) (e : ℝ) : ℝ :=
  (port.media k).elim
    (((model.environment.media k).outlet : ℚ) + model.share n port now e *
      (model.inletOf k now - ((model.environment.media k).outlet : ℚ))) fun stated => (stated : ℚ)

/-- **The level of a signal** at the port of a number, through which the flow `e` enters. It is zero
where there is no port, and where a reservoir stands behind the port. -/
noncomputable def levelBy (k : Fin model.names.signals) (now : model.Statement) (n : ℕ) (e : ℝ) :
    ℝ :=
  (model.portAt n).elim 0 fun port =>
    if port.reservoir.isSome then 0 else model.outside k n port now e

/-- The level where the fluid has the velocities `u`. -/
noncomputable def level (k : Fin model.names.signals) (now : model.Statement)
    (u : Lp ℝ³ 2 model.device.volume) (n : ℕ) : ℝ :=
  model.levelBy k now n (model.device.entering n u)

/-- The medium that enters has no negative concentration. -/
theorem inletOf_nonneg (k : Fin model.names.signals) (now : model.Statement) :
    0 ≤ model.inletOf k now :=
  le_max_left _ _

variable {model}

/-- **What is stated now follows the document**: it is what the document states at some time, or the
limit of this, as it is just before a schedule jumps. -/
def IsStated (now : model.Statement) : Prop := now ∈ closure (range model.statement)

/-- It is what the document states at each time. -/
theorem isStated_statement (t : ℝ) : IsStated (model.statement t) :=
  subset_closure (mem_range_self t)

/-- What holds at all times and is closed holds of what is stated. -/
theorem IsStated.of_isClosed {now : model.Statement} (stated : IsStated now)
    {p : model.Statement → Prop} (closed : IsClosed {now | p now})
    (holds : ∀ t, p (model.statement t)) : p now :=
  closure_minimal (range_subset_iff.mpr holds) closed stated

variable (model) in
/-- **It is never greater than some bound.** -/
theorem exists_norm_statement_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ now : model.Statement, IsStated now →
    ‖now‖ ≤ B := by
  obtain ⟨U, U_nonneg, settings_le⟩ := model.exists_norm_settings_le
  choose C inlet_le using fun k : Fin model.names.signals =>
    (model.environment.media k).inlet.exists_abs_value_le
  let B : ℝ := max U (max 1 (∑ k, |C k|))
  have B_nonneg : 0 ≤ B := U_nonneg.trans (le_max_left _ _)
  refine ⟨B, B_nonneg, fun now stated =>
    stated.of_isClosed (p := fun now => ‖now‖ ≤ B) (isClosed_le continuous_norm continuous_const)
      fun t => ?_⟩
  refine max_le ((settings_le t).trans (le_max_left _ _)) (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg B_nonneg).mpr fun n => ?_
    refine le_trans ?_ ((le_max_left 1 _).trans (le_max_right _ _))
    change ‖(model.portAt n).elim 0 _‖ ≤ 1
    cases model.portAt n with
    | none => simp
    | some port =>
      simp only [Option.elim_some]
      split_ifs <;> simp
  · refine (pi_norm_le_iff_of_nonneg B_nonneg).mpr fun k => ?_
    exact ((inlet_le k t).trans (le_abs_self _)).trans ((Finset.single_le_sum
      (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
        ((le_max_right 1 _).trans (le_max_right _ _)))

/-- What is stated moves along lines, one number at a time. -/
theorem isPiecewiseLine_statement :
    (∀ n, IsPiecewiseLine fun t => (model.statement t).1 n) ∧
      (∀ n, IsPiecewiseLine fun t => (model.statement t).2.1 n) ∧
        ∀ k, IsPiecewiseLine fun t => (model.statement t).2.2 k := by
  refine ⟨fun n => model.isPiecewiseLine_stated n, fun n => ?_, fun k =>
    Schedule.isPiecewiseLine_value _⟩
  change IsPiecewiseLine fun t => (model.portAt n).elim 0 _
  cases model.portAt n with
  | none => exact .const 0
  | some port =>
    have speed := Schedule.isPiecewiseLine_value port.value
    simp only [Option.elim_some]
    unfold Enters
    split_ifs
    · exact speed.ite_nonneg (.const 1) (.const 0)
    · exact speed.ite_pos (.const 1) (.const 0)

/-- **So it changes gradually**, but at the times at which it jumps. -/
theorem isGradual_statement (a : ℝ) : IsGradual fun (_ : Unit) t => model.statement (a + t) :=
  .prodMk (.pi fun n => ((isPiecewiseLine_statement.1 n).later a).isGradual)
    (.prodMk (.pi fun n => ((isPiecewiseLine_statement.2.1 n).later a).isGradual)
      (.pi fun k => ((isPiecewiseLine_statement.2.2 k).later a).isGradual))

/-- It can be measured in time. -/
theorem stronglyMeasurable_statement : StronglyMeasurable model.statement := by
  refine (model.stronglyMeasurable_settings.measurable.prodMk (.prodMk (measurable_pi_iff.mpr
    fun n => ?_) (measurable_pi_iff.mpr fun k => Schedule.measurable_value _))).stronglyMeasurable
  cases model.portAt n with
  | none => exact measurable_const
  | some port =>
    have speed := Schedule.measurable_value port.value
    simp only [Option.elim_some]
    unfold Enters
    split_ifs
    · exact .ite (measurableSet_le measurable_const speed) measurable_const measurable_const
    · exact .ite (measurableSet_lt measurable_const speed) measurable_const measurable_const

/-- **What is stated along a time**: what the document states, by its clock or by another, or what
holds just before or after a jump, for longer than the document has it. It changes gradually but
where it jumps. -/
structure IsProgram (now : ℝ → model.Statement) : Prop where
  /-- it is what the document states at some time, or a limit of this -/
  stated : ∀ t, IsStated (now t)
  /-- it changes gradually -/
  gradual : ∀ a, IsGradual fun (_ : Unit) t => now (a + t)
  /-- it can be measured in time -/
  measurable : StronglyMeasurable now

/-- The document itself is one. -/
theorem isProgram_statement : IsProgram model.statement :=
  ⟨isStated_statement, isGradual_statement, stronglyMeasurable_statement⟩

/-- A share is one. -/
theorem share_mem (n : ℕ) (port : Port model.names) (now : model.Statement) (e : ℝ) :
    model.share n port now e ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

variable (k : Fin model.names.signals)

/-- The outlet medium has no negative concentration. -/
theorem outlet_nonneg : (0 : ℝ) ≤ (((model.environment.media k).outlet : ℚ) : ℝ) :=
  Rat.cast_nonneg.mpr (NNRat.coe_nonneg _)

/-- No level is negative. -/
theorem levelBy_nonneg (now : model.Statement) (n : ℕ) (e : ℝ) :
    0 ≤ model.levelBy k now n e := by
  unfold levelBy outside
  cases model.portAt n with
  | none => exact le_rfl
  | some port =>
    simp only [Option.elim_some]
    split_ifs
    · exact le_rfl
    · cases port.media k with
      | some stated => exact Rat.cast_nonneg.mpr (NNRat.coe_nonneg _)
      | none =>
        obtain ⟨share_nonneg, share_le⟩ := model.share_mem n port now e
        have inlet := model.inletOf_nonneg k now
        simp only [Option.elim_none]
        nlinarith [mul_nonneg share_nonneg inlet,
          mul_nonneg (sub_nonneg.mpr share_le) (outlet_nonneg k)]

@[inherit_doc levelBy_nonneg]
theorem level_nonneg (now : model.Statement) (u : Lp ℝ³ 2 model.device.volume) (n : ℕ) :
    0 ≤ model.level k now u n :=
  levelBy_nonneg k now n _

/-- Where no port is the level is zero. -/
theorem levelBy_eq_zero {n : ℕ} (n_notMem : n ∉ model.numbers) (now : model.Statement) (e : ℝ) :
    model.levelBy k now n e = 0 := by
  rw [levelBy, portAt_eq_none n_notMem]
  rfl

@[inherit_doc levelBy_eq_zero]
theorem level_eq_zero {n : ℕ} (n_notMem : n ∉ model.numbers) (now : model.Statement)
    (u : Lp ℝ³ 2 model.device.volume) : model.level k now u n = 0 :=
  levelBy_eq_zero k n_notMem now _

/-- The medium that enters has no greater concentration than what is stated. -/
theorem inletOf_le (now : model.Statement) : model.inletOf k now ≤ ‖now‖ :=
  max_le (norm_nonneg _) ((le_abs_self _).trans ((norm_le_pi_norm now.2.2 k).trans
    ((norm_snd_le now.2).trans (norm_snd_le now))))

/-! ### Levels follow the flow and what is stated -/

section Continuity

variable {X : Type*} [PseudoEMetricSpace X] {now : X → model.Statement} {n : ℕ}
  (states : LocallyLipschitz now)
include states

/-- What stands outside a port varies continuously with what is stated and with what enters. -/
theorem locallyLipschitz_outside (port : Port model.names) {e : X → ℝ}
    (enters : LocallyLipschitz e) :
    LocallyLipschitz fun x => model.outside k n port (now x) (e x) := by
  unfold outside
  cases port.media k with
  | some stated => exact .const _
  | none =>
    have shares : LocallyLipschitz fun x => model.share n port (now x) (e x) := by
      have cut : LocallyLipschitz fun a : ℝ => max 0 (min 1 a) :=
        ((LipschitzWith.id.const_min 1).const_max 0).locallyLipschitz
      unfold share
      split_ifs
      · refine cut.comp ?_
        unfold forPort
        split_ifs with here
        · exact ((LipschitzWith.eval (⟨n, here⟩ : model.numbers)).comp (LipschitzWith.prod_fst.comp
            LipschitzWith.prod_snd)).locallyLipschitz.comp states
        · exact .const _
      · have part (b : ℝ) : LocallyLipschitz fun a : ℝ => a / b := by
          simp only [div_eq_mul_inv, mul_comm _ b⁻¹]
          exact (b⁻¹ • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.locallyLipschitz
        exact cut.comp ((part _).comp enters)
    have stated : LocallyLipschitz fun now : model.Statement => now.2.2 k :=
      ((LipschitzWith.eval k).comp (LipschitzWith.prod_snd.comp
        LipschitzWith.prod_snd)).locallyLipschitz
    have inlets : LocallyLipschitz fun x => model.inletOf k (now x) :=
      (LipschitzWith.id.const_max 0).locallyLipschitz.comp (stated.comp states)
    have mixed : LocallyLipschitz fun p : ℝ × ℝ =>
        (((model.environment.media k).outlet : ℚ) : ℝ) +
          p.1 * (p.2 - ((model.environment.media k).outlet : ℚ)) :=
      ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)
    exact mixed.comp (shares.prodMk inlets)

/-- **The level of a signal varies continuously** with what is stated and with what enters. -/
theorem locallyLipschitz_levelBy {e : X → ℝ} (enters : LocallyLipschitz e) :
    LocallyLipschitz fun x => model.levelBy k (now x) n (e x) := by
  unfold levelBy
  cases model.portAt n with
  | none => exact .const _
  | some port =>
    simp only [Option.elim_some]
    split_ifs
    · exact .const _
    · exact locallyLipschitz_outside k states port enters

@[inherit_doc locallyLipschitz_levelBy]
theorem locallyLipschitz_level {u : X → Lp ℝ³ 2 model.device.volume}
    (enters : LocallyLipschitz fun x => model.device.entering n (u x)) :
    LocallyLipschitz fun x => model.level k (now x) (u x) n :=
  locallyLipschitz_levelBy k states enters

end Continuity

variable (model) in
/-- **The levels follow what enters at a bounded rate**, whatever is stated. -/
theorem exists_levelBy_sub_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ now : model.Statement, IsStated now →
    ∀ k n e e', |model.levelBy k now n e - model.levelBy k now n e'| ≤ K * |e - e'| := by
  obtain ⟨B, B_nonneg, statement_le⟩ := model.exists_norm_statement_le
  let part (k : Fin model.names.signals) (n : ℕ) : ℝ :=
    |((model.environment.mediaBlend : ℚ) * model.device.portArea n)⁻¹| *
      (B + ((model.environment.media k).outlet : ℚ))
  have part_nonneg (k n) : 0 ≤ part k n :=
    mul_nonneg (abs_nonneg _) (add_nonneg B_nonneg (outlet_nonneg k))
  refine ⟨∑ k, ∑ n ∈ model.numbers, part k n, Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun n _ => part_nonneg k n, fun now stated k n e e' => ?_⟩
  by_cases n_mem : n ∈ model.numbers
  swap
  · rw [levelBy_eq_zero k n_mem, levelBy_eq_zero k n_mem, sub_self, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun n _ => part_nonneg k n)
      (abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Finset.single_le_sum
    (fun n _ => part_nonneg k n) n_mem).trans (Finset.single_le_sum
      (f := fun k => ∑ n ∈ model.numbers, part k n)
        (fun k _ => Finset.sum_nonneg fun n _ => part_nonneg k n) (Finset.mem_univ k)))
          (abs_nonneg _))
  have none : 0 ≤ part k n * |e - e'| := mul_nonneg (part_nonneg k n) (abs_nonneg _)
  unfold levelBy outside
  cases model.portAt n with
  | none => simpa using none
  | some port =>
    simp only [Option.elim_some]
    split_ifs
    · simpa using none
    cases port.media k with
    | some => simpa using none
    | none =>
      have shares : |model.share n port now e - model.share n port now e'| ≤
          |((model.environment.mediaBlend : ℚ) * model.device.portArea n)⁻¹| * |e - e'| := by
        unfold share
        split_ifs
        · rw [sub_self, abs_zero]
          positivity
        · have cut (x y : ℝ) : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
            have low := abs_max_sub_max_le_max 0 (min 1 x) 0 (min 1 y)
            have high := abs_min_sub_min_le_max 1 x 1 y
            rw [sub_self, abs_zero, max_eq_right (a := (0 : ℝ)) (abs_nonneg _)] at low high
            exact low.trans high
          refine (cut _ _).trans_eq ?_
          rw [← abs_mul]
          congr 1
          ring
      have media : |model.inletOf k now - ((model.environment.media k).outlet : ℚ)| ≤
          B + ((model.environment.media k).outlet : ℚ) := by
        have inlet := (inletOf_le k now).trans (statement_le now stated)
        have := model.inletOf_nonneg k now
        have := outlet_nonneg k
        rw [abs_le]
        constructor <;> linarith
      simp only [Option.elim_none, add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
      refine (mul_le_mul shares media (abs_nonneg _) (by positivity)).trans_eq ?_
      simp only [part]
      ring

/-! ### How high they stand -/

/-- **No level is ever above some number.** -/
theorem bddAbove_levelBy : BddAbove (range fun q : (ℝ × ℕ) × ℝ =>
    model.levelBy k (model.statement q.1.1) q.1.2 q.2) := by
  obtain ⟨B, B_nonneg, statement_le⟩ := model.exists_norm_statement_le
  have inlet_le (t : ℝ) :=
    (inletOf_le k (model.statement t)).trans (statement_le _ (isStated_statement t))
  have each (n : ℕ) : ∃ M : ℝ, ∀ t e, model.levelBy k (model.statement t) n e ≤ M := by
    unfold levelBy outside
    cases model.portAt n with
    | none => exact ⟨0, fun _ _ => le_rfl⟩
    | some port =>
      simp only [Option.elim_some]
      split_ifs
      · exact ⟨0, fun _ _ => le_rfl⟩
      cases port.media k with
      | some => exact ⟨_, fun _ _ => le_rfl⟩
      | none =>
        refine ⟨B + ((model.environment.media k).outlet : ℚ), fun t e => ?_⟩
        obtain ⟨share_nonneg, share_le⟩ :=
          model.share_mem n port (model.statement t) e
        simp only [Option.elim_none]
        nlinarith [mul_nonneg share_nonneg (outlet_nonneg k),
          mul_le_mul share_le (inlet_le t) (model.inletOf_nonneg k _) zero_le_one]
  choose M le using each
  refine ⟨∑ n ∈ model.numbers, |M n|, ?_⟩
  rintro _ ⟨⟨⟨t, n⟩, e⟩, rfl⟩
  by_cases n_mem : n ∈ model.numbers
  · exact (le n t e).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun n => |M n|) (fun _ _ => abs_nonneg _) n_mem))
  · exact (levelBy_eq_zero k n_mem _ e).trans_le (Finset.sum_nonneg fun _ _ => abs_nonneg _)

variable (model) in
/-- **The highest level** at which a signal ever stands in a port or in what feeds a reservoir. -/
noncomputable def highest : ℝ :=
  max (⨆ q : (ℝ × ℕ) × ℝ, model.levelBy k (model.statement q.1.1) q.1.2 q.2)
    (model.tanks.held.sup (model.feed k) : ℝ≥0)

/-- No level is above it. -/
theorem levelBy_le_highest {now : model.Statement} (stated : IsStated now) (n : ℕ) (e : ℝ) :
    model.levelBy k now n e ≤ model.highest k :=
  stated.of_isClosed (p := fun now => model.levelBy k now n e ≤ model.highest k)
    (isClosed_le (locallyLipschitz_levelBy k .id (.const _)).continuous continuous_const) fun t =>
      (le_ciSup (bddAbove_levelBy k) ((t, n), e)).trans (le_max_left _ _)

@[inherit_doc levelBy_le_highest]
theorem level_le_highest {now : model.Statement} (stated : IsStated now)
    (u : Lp ℝ³ 2 model.device.volume) (n : ℕ) : model.level k now u n ≤ model.highest k :=
  levelBy_le_highest k stated n _

/-- Nothing is fed at a higher one. -/
theorem feed_le_highest {j : ℕ} (j_mem : j ∈ model.device.reservoirs.held) :
    (model.feed k j : ℝ) ≤ model.highest k :=
  (NNReal.coe_le_coe.mpr (Finset.le_sup (f := model.feed k) j_mem)).trans (le_max_right _ _)

/-- It is not negative. -/
theorem highest_nonneg : 0 ≤ model.highest k :=
  (level_nonneg k _ 0 0).trans (level_le_highest k (isStated_statement 0) 0 0)

/-! ### What the ports of a sound document carry -/

/-- Of numbers that add up to nothing, one is what the others lack. -/
private theorem sum_erase_eq {F : Finset ℕ} {n : ℕ} (n_mem : n ∈ F) {f : ℕ → ℝ}
    (none : ∑ m ∈ F, f m = 0) : f n = -∑ m ∈ F.erase n, f m := by
  rw [← Finset.add_sum_erase F f n_mem] at none
  linarith

section Sound

variable (opens : model.opensApart)
include opens

/-- **It is the steady flow** between ports of which each that holds a pressure holds the one that
it states. -/
theorem exists_isSteady_fluid (t : ℝ) : ∃ P : ℕ → ℝ,
    (∀ n ∉ model.stating, P n = model.stated n t) ∧ ∃ U : model.resistance.free,
      model.resistance.velocity U = model.fluid t ∧ Device.IsSteady model.resistance P U := by
  let P (n : ℕ) : ℝ := if n ∈ model.stating then 0 else model.stated n t
  obtain ⟨P', same, steady⟩ := model.resistance.exists_isSteady_driven port_eq_empty
    (nonempty_solutes_untied opens) (Finset.filter_subset _ _ : model.stating ⊆ model.numbers) P
      (model.push t).1
  refine ⟨P', fun n n_notMem => (same n n_notMem).trans (ite_eq_right n_notMem),
    model.resistance.driven model.stating (model.push t), rfl, ?_⟩
  have force : (model.push t).2 =
      -∑ n ∈ model.numbers, P n • (model.device.mark n).snd := by
    rw [push_eq, Prod.snd_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases n_mem : n ∈ model.stating <;> simp [pushOne, P, n_mem]
  rw [← force] at steady
  exact steady

/-- **If one port alone holds a pressure, what enters there follows from the speeds** of the others,
in every flow that keeps to them. So the cells do not turn it around. -/
theorem intake_eq_of_sub_mem (bounded : Bornology.IsBounded model.device.Ω) {n : ℕ}
    (n_mem : n ∈ model.numbers) (alone : ∀ m ∈ model.numbers, m ≠ n → m ∈ model.stating)
    {u u' : model.device.Flow} (free : u.1 - u'.1 ∈ model.device.holding model.stating) :
    model.device.intake n u = model.device.intake n u' := by
  have none := (Device.mem_holding_iff (u - u')).mp free
  have all := Device.sum_intake port_eq_empty (nonempty_solutes_untied opens) bounded (u - u')
  refine sub_eq_zero.mp ((map_sub _ _ _).symm.trans ((sum_erase_eq n_mem all).trans ?_))
  rw [Finset.sum_eq_zero fun m m_mem => none m (alone m (Finset.mem_of_mem_erase m_mem)
    (Finset.ne_of_mem_erase m_mem)), neg_zero]

omit opens in
/-- Outside a port that states its speed stands the same whatever enters. -/
theorem levelBy_eq_of_mem_stating (k : Fin model.names.signals) (now : model.Statement) {n : ℕ}
    (n_mem : n ∈ model.stating) (e e' : ℝ) :
    model.levelBy k now n e = model.levelBy k now n e' := by
  obtain ⟨port, port_eq, states⟩ := mem_stating_iff.mp n_mem
  simp only [levelBy, port_eq, Option.elim_some, outside, share, states, ite_true]

omit opens in
/-- So does it outside one that keeps its media. -/
theorem levelBy_eq_of_keepsMedia (k : Fin model.names.signals) {now : model.Statement}
    (follows : IsStated now) {n : ℕ} (keeps : (model.portAt n).all model.keepsMedia) (e e' : ℝ) :
    model.levelBy k now n e = model.levelBy k now n e' := by
  unfold levelBy
  cases port_eq : model.portAt n with
  | none => rfl
  | some port =>
  simp only [Option.elim_some]
  split_ifs with onto
  · rfl
  simp only [port_eq, Option.all_some, keepsMedia, onto, Bool.false_or, decide_eq_true_eq] at keeps
  unfold outside
  cases stated : port.media k with
  | some => rfl
  | none =>
    have same := (keeps k).resolve_left (by simp [stated])
    have value : model.inletOf k now = ((model.environment.media k).outlet : ℚ) := by
      have stands := follows.of_isClosed (p := fun now => now.2.2 k =
        (((model.environment.media k).outlet : ℚ) : ℝ))
          (isClosed_eq (by fun_prop) continuous_const) (Schedule.value_eq_of_standsAt same)
      rw [inletOf, stands, max_eq_right (outlet_nonneg k)]
    simp only [Option.elim_none, value, sub_self, mul_zero]

omit opens in
/-- **Where the cells cannot change what stands outside the ports**, what enters through one makes
no difference to its level, or all the others state their speeds. -/
theorem levelBy_eq_or_alone (settles : model.settlesMedia) {n : ℕ} (n_mem : n ∈ model.numbers) :
    (∀ (k : Fin model.names.signals) (now : model.Statement), IsStated now → ∀ e e',
      model.levelBy k now n e = model.levelBy k now n e') ∨
        ∀ m ∈ model.numbers, m ≠ n → m ∈ model.stating := by
  by_cases states : n ∈ model.stating
  · exact .inl fun k now _ => levelBy_eq_of_mem_stating k now states
  have holds : n ∈ model.numbers \ model.stating := Finset.mem_sdiff.mpr ⟨n_mem, states⟩
  rcases of_decide_eq_true settles with single | keeps
  · obtain ⟨last, only⟩ := Finset.card_eq_one.mp single
    refine .inr fun m m_mem ne => ?_
    by_contra m_notMem
    have m_last := only ▸ Finset.mem_sdiff.mpr ⟨m_mem, m_notMem⟩
    exact ne ((Finset.mem_singleton.mp m_last).trans
      (Finset.mem_singleton.mp (only ▸ holds)).symm)
  · exact .inl fun k now follows => levelBy_eq_of_keepsMedia k follows (keeps n holds)

/-- **The cells make no difference to what stands outside the ports** where the check finds so: in
every flow that keeps to the stated speeds the levels are the same. -/
theorem level_eq_of_sub_mem (bounded : Bornology.IsBounded model.device.Ω)
    (settles : model.settlesMedia) (k : Fin model.names.signals) {now : model.Statement}
    (follows : IsStated now)
    {u u' : model.device.Flow} (free : u.1 - u'.1 ∈ model.device.holding model.stating) :
    model.level k now u.1 = model.level k now u'.1 := by
  funext n
  by_cases n_mem : n ∈ model.numbers
  swap
  · rw [level_eq_zero k n_mem, level_eq_zero k n_mem]
  rcases levelBy_eq_or_alone settles n_mem with same | alone
  · exact same k now follows _ _
  · exact congrArg _ (intake_eq_of_sub_mem opens bounded n_mem alone free)

/-- **The check asks that fluid gets through** from a port that states a speed. -/
theorem admits_of_hasWays (through : model.environment.device.hasWays) {n : ℕ}
    (n_mem : n ∈ model.stating) : model.resistance.Admits model.stating n := by
  obtain ⟨port, port_eq, states⟩ := mem_stating_iff.mp n_mem
  obtain ⟨m, goal, goal_eq, holds, U, clings, moves⟩ :=
    model.environment.device.exists_motion_of_hasWays (pairwise_areApart opens) model.tanks port_eq
      states through
  have m_notMem : m ∉ model.stating := fun m_mem => by
    obtain ⟨other, other_eq, states'⟩ := mem_stating_iff.mp m_mem
    obtain rfl : goal = other := Option.some.inj (goal_eq.symm.trans other_eq)
    simp [holds] at states'
  obtain ⟨W, W_eq⟩ := exists_free clings
  refine ⟨W, fun k k_mem => ?_⟩
  have ne : m ≠ k := fun same => m_notMem (same ▸ k_mem)
  rw [Device.intake_apply]
  refine (congrArg (fun u => -⟪_, u⟫) W_eq).trans
    ((congrArg _ (moves _ _ (Device.mark_mem (nonempty_solutes_untied opens _)))).trans ?_)
  by_cases same : n = k
  · subst same
    simp [ne]
  · simp [ne, same, Ne.symm same]

/-- **A port that states a speed pushes in** that speed times its open area. -/
theorem intake_pushes (through : model.environment.device.hasWays) {n : ℕ}
    (n_mem : n ∈ model.stating) (P : model.Settings) :
    model.device.intake n (model.resistance.velocity (model.pushes P).1) =
      model.forPort P n * model.device.portArea n := by
  rw [pushes_eq, Prod.fst_sum, map_sum, map_sum]
  refine (Finset.sum_eq_single_of_mem n (Finset.mem_of_mem_filter n n_mem) fun m _ ne => ?_).trans
    ?_
  · by_cases m_mem : m ∈ model.stating
    · simp [pushOne, m_mem,
        Device.Resistance.intake_carrier (admits_of_hasWays opens through m_mem) n_mem,
        ne.symm]
    · simp [pushOne, m_mem]
  · simp [pushOne, n_mem,
      Device.Resistance.intake_carrier (admits_of_hasWays opens through n_mem) n_mem]

/-- **It carries that much**, whatever stands behind it. -/
theorem intake_fluid_of_statesSpeed (through : model.environment.device.hasWays) {n : ℕ}
    (n_mem : n ∈ model.stating) (t : ℝ) :
    model.device.intake n (model.fluid t) = model.stated n t * model.device.portArea n :=
  (Device.Resistance.intake_driven _ _ n_mem).trans
    ((intake_pushes opens through n_mem _).trans (by rw [forPort_settings]))

end Sound

end Model

end MicroSimulator
