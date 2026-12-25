module

public import MicroSimulator.Document.Check.Valid /- opensApart -/
public import MicroSimulator.Document.Meaning.Opening /- Shape.portArea_le -/
public import MicroSimulator.Document.Meaning.Reservoirs /- Model.device -/
public import MicroSimulator.Document.Meaning.Resistance /- Model.resistance -/
public import MicroSimulator.Document.Meaning.Schedule /- Schedule.value -/
public import MicroSimulator.Flow.Steady.Driven /- driven, Push -/
public import MicroSimulator.Flow.Steady.Drawn /- supplies_of_sum_intake_le -/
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
outside is a mixture, `Model.share`, until the fluid enters at 1 µm a minute. So the level is a
Lipschitz function of the flow, `Model.exists_level_sub_le`, and changes gradually where the flow
does, `Model.isGradual_level`. A port onto a reservoir stands at the concentration of the reservoir,
whichever way the fluid goes, and its level says nothing.

No reservoir runs dry, `Model.supplies`. Two ports that touch would not do. At different pressures
they would drive an infinite flux around the edge between them, and at different levels no
concentration of finite energy would stand at both.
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

/-- **The push of the ports** at the time `t`. -/
noncomputable def push (t : ℝ) : model.resistance.Push := model.pushes (model.settings t)

/-- It is the sum of what each does. -/
theorem push_eq (t : ℝ) :
    model.push t = ∑ n ∈ model.numbers, model.stated n t • model.pushOne n := by
  rw [push, pushes, sum_apply]
  exact Finset.sum_coe_sort model.numbers fun n => model.stated n t • model.pushOne n

/-- What a port states moves along lines. -/
theorem isPiecewiseLine_stated (n : ℕ) : IsPiecewiseLine (model.stated n) := by
  unfold stated
  cases model.portAt n with
  | none => exact .const 0
  | some port => exact Schedule.isPiecewiseLine_value _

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
    Bornology.IsBounded model.device.Ω ∨ ∀ t, model.fluid t = 0 := by
  suffices still : Bornology.IsBounded model.shell.Ω ∨ model.numbers = ∅ from
    still.imp_right fun none t => by
      change model.resistance.velocity (model.resistance.driven _ (model.push t)) = 0
      rw [push_eq, none, Finset.sum_empty, map_zero, map_zero]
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
/-- **How much of what stands outside a port is the inlet medium**, where the fluid has the
velocities `u`: all or nothing where the port states its speed. Where it holds a pressure the share
rises along a line, from none at rest to all where the fluid enters at the speed
`Environment.mediaBlend`. -/
noncomputable def share (n : ℕ) (port : Port model.names) (t : ℝ)
    (u : Lp ℝ³ 2 model.device.volume) : ℝ :=
  if port.statesSpeed then if Enters port t then 1 else 0
  else max 0 (min 1 (model.device.entering n u /
    ((model.environment.mediaBlend : ℚ) * model.device.portArea n)))

/-- **The concentration of a signal in the medium that enters**, which is never negative. -/
noncomputable def inletAt (k : Fin model.names.signals) (t : ℝ) : ℝ :=
  max 0 ((model.environment.media k).inlet.value t)

/-- **The concentration of a signal outside a port** where the fluid has the velocities `u`: what
the port states or, where it states nothing, that of the mixture of what enters and leaves there. -/
noncomputable def outside (k : Fin model.names.signals) (n : ℕ) (port : Port model.names) (t : ℝ)
    (u : Lp ℝ³ 2 model.device.volume) : ℝ :=
  (port.media k).elim
    (((model.environment.media k).outlet : ℚ) + model.share n port t u *
      (model.inletAt k t - ((model.environment.media k).outlet : ℚ))) fun stated => (stated : ℚ)

/-- **The level of a signal** at the port of each number, where the fluid has the velocities `u`. It
is zero where there is no port, and where a reservoir stands behind the port. -/
noncomputable def level (k : Fin model.names.signals) (t : ℝ) (u : Lp ℝ³ 2 model.device.volume)
    (n : ℕ) : ℝ :=
  (model.portAt n).elim 0 fun port =>
    if port.reservoir.isSome then 0 else model.outside k n port t u

/-- The medium that enters has no negative concentration. -/
theorem inletAt_nonneg (k : Fin model.names.signals) (t : ℝ) : 0 ≤ model.inletAt k t :=
  le_max_left _ _

variable {model}

/-- A share is one. -/
theorem share_mem (n : ℕ) (port : Port model.names) (t : ℝ) (u : Lp ℝ³ 2 model.device.volume) :
    model.share n port t u ∈ Icc 0 1 := by
  unfold share
  split_ifs
  · simp
  · simp
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

variable (k : Fin model.names.signals)

/-- The outlet medium has no negative concentration. -/
theorem outlet_nonneg : (0 : ℝ) ≤ (((model.environment.media k).outlet : ℚ) : ℝ) :=
  Rat.cast_nonneg.mpr (NNRat.coe_nonneg _)

/-- No level is negative. -/
theorem level_nonneg (t : ℝ) (u : Lp ℝ³ 2 model.device.volume) (n : ℕ) :
    0 ≤ model.level k t u n := by
  unfold level outside
  cases model.portAt n with
  | none => exact le_rfl
  | some port =>
    simp only [Option.elim_some]
    split_ifs
    · exact le_rfl
    · cases port.media k with
      | some stated => exact Rat.cast_nonneg.mpr (NNRat.coe_nonneg _)
      | none =>
        obtain ⟨share_nonneg, share_le⟩ := model.share_mem n port t u
        have inlet := model.inletAt_nonneg k t
        simp only [Option.elim_none]
        nlinarith [mul_nonneg share_nonneg inlet,
          mul_nonneg (sub_nonneg.mpr share_le) (outlet_nonneg k)]

/-- Where no port is the level is zero. -/
theorem level_eq_zero {n : ℕ} (n_notMem : n ∉ model.numbers) (t : ℝ)
    (u : Lp ℝ³ 2 model.device.volume) : model.level k t u n = 0 := by
  rw [level, portAt_eq_none n_notMem]
  rfl

/-- There is a greatest concentration in the medium that enters. -/
theorem exists_inletAt_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, model.inletAt k t ≤ B := by
  obtain ⟨B, le⟩ := (model.environment.media k).inlet.exists_abs_value_le
  have B_nonneg := (abs_nonneg _).trans (le 0)
  exact ⟨B, B_nonneg, fun t => max_le B_nonneg ((le_abs_self _).trans (le t))⟩

/-! ### Levels follow the flow -/

/-- **A share is a Lipschitz function of the velocities.** -/
theorem exists_share_sub_le (n : ℕ) (port : Port model.names) : ∃ N : ℝ, 0 ≤ N ∧
    ∀ t (u u' : Lp ℝ³ 2 model.device.volume),
      |model.share n port t u - model.share n port t u'| ≤ N * ‖u - u'‖ := by
  let b : ℝ := (model.environment.mediaBlend : ℚ) * model.device.portArea n
  refine ⟨‖model.device.entering n‖ / |b|, by positivity, fun t u u' => ?_⟩
  unfold share
  split_ifs
  · simpa using by positivity
  · simpa using by positivity
  · rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [min_comm 1, min_comm 1]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simpa using by positivity))
    rw [← sub_div, ← map_sub, abs_div, div_mul_eq_mul_div]
    gcongr
    exact (model.device.entering n).le_opNorm _

/-- **So is the level of a signal**, at all ports and all times alike. -/
theorem exists_level_sub_le : ∃ N : ℝ, 0 ≤ N ∧
    ∀ t (u u' : Lp ℝ³ 2 model.device.volume) n,
      |model.level k t u n - model.level k t u' n| ≤ N * ‖u - u'‖ := by
  obtain ⟨B, B_nonneg, inlet_le⟩ := exists_inletAt_le k
  let o : ℝ := ((model.environment.media k).outlet : ℚ)
  have o_nonneg : 0 ≤ o := outlet_nonneg k
  have each (n : ℕ) : ∃ N : ℝ, 0 ≤ N ∧ ∀ t (u u' : Lp ℝ³ 2 model.device.volume),
      |model.level k t u n - model.level k t u' n| ≤ N * ‖u - u'‖ := by
    unfold level outside
    cases model.portAt n with
    | none => exact ⟨0, le_rfl, fun _ _ _ => by simp⟩
    | some port =>
      obtain ⟨N, N_nonneg, near⟩ := exists_share_sub_le n port
      refine ⟨N * (B + o), by positivity, fun t u u' => ?_⟩
      simp only [Option.elim_some]
      split_ifs
      · simpa using by positivity
      · cases port.media k with
        | some => simpa using by positivity
        | none =>
          have wide : |model.inletAt k t - o| ≤ B + o :=
            abs_sub_le_iff.mpr ⟨by linarith [inlet_le t], by linarith [model.inletAt_nonneg k t]⟩
          simp only [Option.elim_none]
          rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
          refine (mul_le_mul (near t u u') wide (abs_nonneg _) (by positivity)).trans_eq ?_
          ring
  choose N N_nonneg near using each
  refine ⟨∑ n ∈ model.numbers, N n, Finset.sum_nonneg fun n _ => N_nonneg n, fun t u u' n => ?_⟩
  by_cases n_mem : n ∈ model.numbers
  · exact (near n t u u').trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun n _ => N_nonneg n) n_mem) (norm_nonneg _))
  · rw [level_eq_zero k n_mem, level_eq_zero k n_mem, sub_zero, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun n _ => N_nonneg n) (norm_nonneg _)

/-- The medium that enters moves along lines. -/
theorem isPiecewiseLine_inletAt : IsPiecewiseLine (model.inletAt k) := by
  have line := Schedule.isPiecewiseLine_value (model.environment.media k).inlet
  convert line.ite_pos line (.const 0) using 2 with t
  unfold inletAt
  split_ifs with pos
  · exact max_eq_right pos.le
  · exact max_eq_left (not_lt.mp pos)

/-- **Levels change gradually where the flow does.** For a family of flows it is enough that what
enters through each port changes gradually. -/
theorem isGradual_level {ι : Type*} {u : ι → ℝ → Lp ℝ³ 2 model.device.volume} (a : ℝ) {n : ℕ}
    (gradual : IsGradual fun i t => model.device.entering n (u i t)) :
    IsGradual fun i t => model.level k (a + t) (u i t) n := by
  unfold level outside
  cases model.portAt n with
  | none => exact (IsPiecewiseLine.const 0).isGradual
  | some port =>
    simp only [Option.elim_some]
    split_ifs
    · exact (IsPiecewiseLine.const 0).isGradual
    cases port.media k with
    | some => exact (IsPiecewiseLine.const _).isGradual
    | none =>
      have shares : IsGradual fun i t => model.share n port (a + t) (u i t) := by
        unfold share Enters
        have speed := (Schedule.isPiecewiseLine_value port.value).later a
        split_ifs
        · exact (speed.ite_nonneg (.const 1) (.const 0)).isGradual
        · exact (speed.ite_pos (.const 1) (.const 0)).isGradual
        · let b : ℝ := (model.environment.mediaBlend : ℚ) * model.device.portArea n
          have law : LocallyLipschitz fun x : ℝ => max 0 (min 1 (x / b)) := by
            simp only [div_eq_mul_inv, mul_comm _ b⁻¹]
            exact (((ContinuousLinearMap.lipschitzWith (b⁻¹ • ContinuousLinearMap.id ℝ ℝ)).const_min
              1).const_max 0).locallyLipschitz
          exact gradual.comp law
      have mixed : LocallyLipschitz fun p : ℝ × ℝ =>
          (((model.environment.media k).outlet : ℚ) : ℝ) +
            p.1 * (p.2 - ((model.environment.media k).outlet : ℚ)) :=
        ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)
      exact (shares.prodMk ((isPiecewiseLine_inletAt k).later a).isGradual).comp mixed

/-! ### How high they stand -/

/-- **No level is ever above some number.** -/
theorem bddAbove_level : BddAbove (range fun q : (ℝ × Lp ℝ³ 2 model.device.volume) × ℕ =>
    model.level k q.1.1 q.1.2 q.2) := by
  obtain ⟨B, B_nonneg, inlet_le⟩ := exists_inletAt_le k
  have each (n : ℕ) : ∃ M : ℝ, ∀ t u, model.level k t u n ≤ M := by
    unfold level outside
    cases model.portAt n with
    | none => exact ⟨0, fun _ _ => le_rfl⟩
    | some port =>
      simp only [Option.elim_some]
      split_ifs
      · exact ⟨0, fun _ _ => le_rfl⟩
      cases port.media k with
      | some => exact ⟨_, fun _ _ => le_rfl⟩
      | none =>
        refine ⟨B + ((model.environment.media k).outlet : ℚ), fun t u => ?_⟩
        obtain ⟨share_nonneg, share_le⟩ := model.share_mem n port t u
        simp only [Option.elim_none]
        nlinarith [mul_nonneg share_nonneg (outlet_nonneg k),
          mul_le_mul share_le (inlet_le t) (model.inletAt_nonneg k t) zero_le_one]
  choose M le using each
  refine ⟨∑ n ∈ model.numbers, |M n|, ?_⟩
  rintro _ ⟨⟨⟨t, u⟩, n⟩, rfl⟩
  by_cases n_mem : n ∈ model.numbers
  · exact (le n t u).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun n => |M n|) (fun _ _ => abs_nonneg _) n_mem))
  · exact (level_eq_zero k n_mem t u).trans_le (Finset.sum_nonneg fun _ _ => abs_nonneg _)

variable (model) in
/-- **The highest level** at which a signal ever stands in a port or in what feeds a reservoir. -/
noncomputable def highest : ℝ :=
  max (⨆ q : (ℝ × Lp ℝ³ 2 model.device.volume) × ℕ, model.level k q.1.1 q.1.2 q.2)
    (model.tanks.held.sup (model.feed k) : ℝ≥0)

/-- No level is above it. -/
theorem level_le_highest (t : ℝ) (u : Lp ℝ³ 2 model.device.volume) (n : ℕ) :
    model.level k t u n ≤ model.highest k :=
  (le_ciSup (bddAbove_level k) ((t, u), n)).trans (le_max_left _ _)

/-- Nothing is fed at a higher one. -/
theorem feed_le_highest {j : ℕ} (j_mem : j ∈ model.device.reservoirs.held) :
    (model.feed k j : ℝ) ≤ model.highest k :=
  (NNReal.coe_le_coe.mpr (Finset.le_sup (f := model.feed k) j_mem)).trans (le_max_right _ _)

/-- It is not negative. -/
theorem highest_nonneg : 0 ≤ model.highest k :=
  (level_nonneg k 0 0 0).trans (level_le_highest k 0 0 0)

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

/-- **The cells make no difference to what stands outside the ports** where the check finds so: in
every flow that keeps to the stated speeds the levels are the same. -/
theorem level_eq_of_sub_mem (bounded : Bornology.IsBounded model.device.Ω)
    (settles : model.settlesMedia) (k : Fin model.names.signals) (t : ℝ)
    {u u' : model.device.Flow} (free : u.1 - u'.1 ∈ model.device.holding model.stating) :
    model.level k t u.1 = model.level k t u'.1 := by
  funext n
  by_cases n_mem : n ∈ model.numbers
  swap
  · rw [level_eq_zero k n_mem, level_eq_zero k n_mem]
  unfold level
  cases port_eq : model.portAt n with
  | none => rfl
  | some port =>
  simp only [Option.elim_some]
  split_ifs with onto
  · rfl
  by_cases states : port.statesSpeed
  · simp only [outside, share, states, ite_true]
  have holds : n ∈ model.numbers \ model.stating := Finset.mem_sdiff.mpr ⟨n_mem, fun stated => by
    obtain ⟨other, other_eq, other_states⟩ := mem_stating_iff.mp stated
    exact states (Option.some.inj (port_eq.symm.trans other_eq) ▸ other_states)⟩
  rcases of_decide_eq_true settles with single | keeps
  · obtain ⟨last, only⟩ := Finset.card_eq_one.mp single
    have alone (m : ℕ) (m_mem : m ∈ model.numbers) (ne : m ≠ n) : m ∈ model.stating := by
      by_contra m_notMem
      have m_last := only ▸ Finset.mem_sdiff.mpr ⟨m_mem, m_notMem⟩
      exact ne ((Finset.mem_singleton.mp m_last).trans
        (Finset.mem_singleton.mp (only ▸ holds)).symm)
    have same : model.device.entering n u.1 = model.device.entering n u'.1 :=
      intake_eq_of_sub_mem opens bounded n_mem alone free
    unfold outside share
    rw [same]
  · have keeps := keeps n holds
    simp only [port_eq, Option.all_some, keepsMedia, onto, Bool.false_or,
      decide_eq_true_eq] at keeps
    unfold outside
    cases stated : port.media k with
    | some => rfl
    | none =>
      have same := (keeps k).resolve_left (by simp [stated])
      have value : model.inletAt k t = ((model.environment.media k).outlet : ℚ) := by
        rw [inletAt, Schedule.value_eq_of_standsAt same t, max_eq_right (outlet_nonneg k)]
      simp only [Option.elim_none, value, sub_self, mul_zero]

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
theorem intake_push (through : model.environment.device.hasWays) {n : ℕ} (n_mem : n ∈ model.stating)
    (t : ℝ) :
    model.device.intake n (model.resistance.velocity (model.push t).1) =
      model.stated n t * model.device.portArea n := by
  rw [push_eq, Prod.fst_sum, map_sum, map_sum]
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
  (Device.Resistance.intake_driven _ _ n_mem).trans (intake_push opens through n_mem t)

/-- What enters by a port that states a speed, times a sign, is no more than the check counts. -/
private theorem sign_mul_intake_le {sign : ℚ} {n : ℕ} (n_mem : n ∈ model.stating) (t : ℝ) :
    sign * (model.stated n t * model.device.portArea n) ≤ (model.mostThrough sign n : ℚ) := by
  obtain ⟨port, port_eq, -⟩ := mem_stating_iff.mp n_mem
  have stands : port.side.axis ≠ 2 := by
    simp only [opensApart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at opens
    exact opens.1.1.1.1.2 port (Shape.mem_ports_of_getElem? port_eq)
  have opened : model.device.portArea n ≤ model.environment.device.openArea port :=
    model.environment.device.portArea_le port_eq stands
  rw [stated, mostThrough, port_eq, Option.elim_some, Option.elim_some, ← mul_assoc, Rat.cast_mul]
  exact mul_le_mul (port.value.sign_mul_value_le sign t) opened ENNReal.toReal_nonneg
    (Rat.cast_nonneg.mpr (port.value.most_nonneg sign))

/-- **No reservoir runs dry** in a flow that keeps to the speeds of the ports. -/
theorem supplies (bounded : Bornology.IsBounded model.device.Ω) (supplied : model.isSupplied)
    {u : model.device.Flow} {t : ℝ} (keeps : ∀ n ∈ model.stating,
      model.device.intake n u = model.stated n t * model.device.portArea n) :
    model.device.Supplies u.1 := by
  refine Device.supplies_of_sum_intake_le port_eq_empty (nonempty_solutes_untied opens)
    (areApart opens) fun j j_mem => ?_
  obtain ⟨m, onto, -⟩ := mouth_mem j_mem
  have m_mem : m ∈ model.numbers := by
    by_contra m_notMem
    simp [tankAt, portAt_eq_none m_notMem] at onto
  obtain ⟨most, most_eq, most_le⟩ := of_decide_eq_true supplied m m_mem j onto
  rw [size_mul_renewal, Finset.filter_congr fun n _ => (behind_eq_iff (n := n)).trans
    (and_iff_left j_mem)]
  have most_le : (most : ℝ) ≤ model.feedFlowOf j := by exact_mod_cast most_le
  refine le_trans ?_ most_le
  have all := Device.sum_intake port_eq_empty (nonempty_solutes_untied opens) bounded u
  rw [← Finset.sum_filter_add_sum_filter_not _ fun n => model.tankAt n = some j] at all
  unfold mostDrawn at most_eq
  dsimp only at most_eq
  split_ifs at most_eq with onto_states others_state
  · obtain rfl := Option.some.inj most_eq
    push_cast
    refine Finset.sum_le_sum fun n n_mem => ?_
    rw [keeps n (onto_states n_mem)]
    simpa using sign_mul_intake_le opens (sign := 1) (onto_states n_mem) t
  · obtain rfl := Option.some.inj most_eq
    rw [eq_neg_of_add_eq_zero_left all, ← Finset.sum_neg_distrib]
    push_cast
    refine Finset.sum_le_sum fun n n_mem => ?_
    rw [keeps n (others_state n_mem)]
    simpa using sign_mul_intake_le opens (sign := -1) (others_state n_mem) t
  · simp at most_eq

end Sound

end Model

end MicroSimulator
