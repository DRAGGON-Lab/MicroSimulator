module

public import MicroSimulator.Coupling.History.History /- Stretch -/
public import MicroSimulator.WellPosedness.Equations.Moves /- drifting, rotating -/
public import Mathlib.MeasureTheory.SpecificCodomains.Pi /- Integrable.of_eval -/

/-!
# A colony between events

Between events a colony in range stays in range. Growth is not negative, so no cell shortens at rest
and the biomass never falls. The reach of the colony, `Model.reachAt`, grows by what its cells
lengthen, and by how far they push each other and the fluid carries them.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

open Document Monomial

namespace Model

variable {model : Model} {limits : model.Limits} {reach T : ℝ} {start : model.State}

/-- **Motions** of the cells of a state of a document. -/
abbrev MotionFrom (start : model.State) :=
  Motion model.device (Fin model.names.signals) (Fin model.names.species)
    model.names.Chance (Mark model.names) start.alive

variable {motion : MotionFrom start}

/-- **The posture of a motion** after the time `t`. -/
noncomputable abbrev postureAt (motion : MotionFrom start) (t : ℝ) : model.Posture :=
  motion.posture start.t t

/-- The rate at which a cell grows in a motion, under its load. -/
noncomputable abbrev rateAt (motion : MotionFrom start) (i : start.alive) (t : ℝ) : ℝ :=
  model.growing (postureAt motion t) i

section Laws

variable (solves : model.coupled.IsSolution T start motion)
include solves

omit solves in
/-- Cells that solve the laws bear what pushes them. -/
theorem bears (solves : model.coupled.IsSolution T start motion) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    model.Bears (postureAt motion t) :=
  ⟨solves.rod_eq_pressed t_mem, solves.contact t t_mem⟩

/-- **A cell drifts** with the fluid and by what pushes it. -/
theorem drifts (T_nonneg : 0 ≤ T) (i : start.alive) :
    Integrates T (fun t => (motion.cell t i).rest.x) fun t => drifting (postureAt motion t) i := by
  refine (solves.moves i).congr_ae T_nonneg (fun _ _ => rfl) ?_
  filter_upwards [solves.flow] with t flowing t_mem
  exact velocity_eq (motion.instant start.t t) i (flowing t_mem)

/-- Its axis turns so. -/
theorem rotates (T_nonneg : 0 ≤ T) (i : start.alive) :
    Integrates T (fun t => (motion.cell t i).rest.p) fun t => rotating (postureAt motion t) i := by
  refine (solves.turns i).congr_ae T_nonneg (fun _ _ => rfl) ?_
  filter_upwards [solves.flow] with t flowing t_mem
  exact turning_eq (motion.instant start.t t) i (flowing t_mem)

/-- Where nothing pushes, a cell keeps its length at rest. -/
theorem C_eq (none : model.mechanics.enabled = false) (unpressed : ∀ i, (start.cell i).C = 0)
    {t : ℝ} (t_mem : t ∈ Icc 0 T) (i : start.alive) : (motion.cell t i).C = 0 := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  set K : ℝ := model.coupled.stiffness
  have K_pos : 0 < K := model.coupled.stiffness_pos
  set r := (start.cell i).rest.r
  have r_pos : 0 < r := (start.cell i).rest.r_pos
  set μ : ℝ := ((model.environment.viscosity : ℚ) : ℝ)
  have μ_pos : 0 < μ := Rat.cast_pos.mpr model.environment.viscosity.2
  have law := solves.yields i
  have continuous := law.continuousOn T_nonneg
  have start_eq : (motion.cell 0 i).C = 0 := by rw [solves.cell_start, unpressed i]
  -- the delay is that of a sphere of the width of the cell at least
  have rate_le : ∀ s ∈ Icc 0 T, ‖model.coupled.yielding (motion.instant start.t s) i‖ ≤
      12 * K / (Real.pi * μ * r / 5 * (2 * r)) * ‖(motion.cell s i).C‖ := by
    intro s s_mem
    have free : motion.g s i = ⟨0, 0, 0, 0⟩ := by
      refine ((bears solves s_mem).forces_eq i).trans ?_
      rw [contacts_eq_none model none]
      exact Contacts.on_none _ _ _
    have wide : 2 * r ≤ (motion.rod s i).L := by
      have same : (motion.rod s i).r = r :=
        (solves.rod_r s s_mem i).trans (solves.radius s s_mem i)
      have := (motion.rod s i).l_nonneg
      unfold Rod.L
      linarith
    have crowd := model.crowding_nonneg (fun j => (motion.rod s j).place) i
    set ζ := alongIn μ (motion.rod s i).l (motion.rod s i).r
      (model.crowding (fun j => (motion.rod s j).place) i) with ζ_eq
    have ζ_le : Real.pi * μ * r / 5 ≤ ζ := by
      have r_eq : (motion.rod s i).r = r :=
        (solves.rod_r s s_mem i).trans (solves.radius s s_mem i)
      have open_le := le_dragAlong μ_pos (motion.rod s i).l_nonneg (motion.rod s i).r_pos
      rw [r_eq] at open_le
      refine open_le.trans ?_
      rw [ζ_eq, r_eq]
      exact le_alongIn μ_pos (motion.rod s i).l_nonneg r_pos crowd
    have ζ_pos : 0 < ζ := (by positivity : 0 < Real.pi * μ * r / 5).trans_le ζ_le
    have L_pos := (motion.rod s i).L_pos
    have rate : model.coupled.yielding (motion.instant start.t s) i =
        -(12 * K / (ζ * (motion.rod s i).L) * (motion.cell s i).C) := by
      change ((motion.rod s i).l * (motion.g s i).load / K - (motion.cell s i).C) /
        (ζ * (motion.rod s i).L / (12 * K)) = _
      rw [free]
      field_simp
      ring
    rw [rate, norm_neg, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
  have integrable : IntervalIntegrable (fun s => ‖(motion.cell s i).C‖) volume 0 T :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le T_nonneg]; exact continuous.norm)
  have bound := le_mul_exp_of_le_integral (a := 0)
    (b := 12 * K / (Real.pi * μ * r / 5 * (2 * r))) (by positivity)
    integrable (fun s s_mem => ?_) t t_mem
  · rw [zero_mul] at bound
    exact norm_le_zero_iff.mp bound
  · rw [law.eq s s_mem, start_eq, zero_add, zero_add,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le s_mem.1
      (.of_forall fun u u_mem => rate_le u ⟨u_mem.1.le, u_mem.2.trans s_mem.2⟩)
      ((integrable.mono_set (uIcc_subset_uIcc_left
        (by rwa [uIcc_of_le T_nonneg]))).const_mul _)

/-- A cell lengthens at the rate of its growth. -/
theorem lengthens (i : start.alive) : Integrates T (fun t => (motion.cell t i).rest.l)
    fun t => rateAt motion i t * (motion.cell t i).rest.L := by
  have same : (fun t => model.coupled.elongation (motion.instant start.t t) i) =
      fun t => rateAt motion i t * (motion.cell t i).rest.L := funext fun _ => mul_right_comm _ _ _
  exact same ▸ solves.elongates i

omit solves in
/-- The gain of a cell is its growth times its biomass. -/
theorem gain_eq (t : ℝ) (i : start.alive) :
    model.coupled.gain (motion.instant start.t t) i =
      rateAt motion i t * (motion.cell t i).rest.B := by
  have same : model.coupled.elongation (motion.instant start.t t) i =
      rateAt motion i t * (motion.cell t i).rest.L := mul_right_comm _ _ _
  unfold CoupledModel.gain
  rw [same]
  change Real.pi * (motion.cell t i).rest.r ^ 2 * _ = _
  unfold Rod.B Rod.L
  ring

/-- A cell gains biomass at the rate of its growth. -/
theorem gains (T_nonneg : 0 ≤ T) (i : start.alive) :
    Integrates T (fun t => (motion.cell t i).rest.B)
    fun t => rateAt motion i t * (motion.cell t i).rest.B := by
  set r := (start.cell i).rest.r
  have law := lengthens solves i
  -- the rate, where the radius is the first
  have rate : ∀ t ∈ Icc 0 T, rateAt motion i t * (motion.cell t i).rest.B =
      Real.pi * r ^ 2 * (rateAt motion i t * (motion.cell t i).rest.L) := by
    intro t t_mem
    have r_eq : (motion.cell t i).rest.r = r := solves.radius t t_mem i
    rw [← r_eq]
    unfold Rod.B Rod.L
    ring
  refine ⟨?_, fun t t_mem => ?_⟩
  · refine (law.integrable.const_mul (Real.pi * r ^ 2)).congr fun t t_mem => ?_
    rw [uIoc_of_le T_nonneg] at t_mem
    exact (rate t ⟨t_mem.1.le, t_mem.2⟩).symm
  · have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, t_mem.1.trans t_mem.2⟩
    have integral : ∫ s in 0..t, rateAt motion i s * (motion.cell s i).rest.B =
        Real.pi * r ^ 2 * ∫ s in 0..t, rateAt motion i s * (motion.cell s i).rest.L := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s s_mem => ?_
      rw [uIcc_of_le t_mem.1] at s_mem
      exact rate s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
    have now := law.eq t t_mem
    simp only [integral]
    unfold Rod.B
    rw [solves.radius t t_mem i, solves.radius 0 zero_mem i, now]
    ring

variable (sound : model.isSound) (inRange : InRange limits reach start)
include sound inRange

omit sound in
/-- At every time a colony is in range of some reach. -/
theorem exists_inRange {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    ∃ far, InRange limits far (postureAt motion t).toState := by
  have mark := solves.mark t t_mem
  have pos : 0 < Real.pi * limits.thinnest ^ 2 := by
    have := limits.thinnest_pos
    positivity
  let state := (postureAt motion t).toState
  let place (i : start.alive) : ℝ :=
    ‖(motion.cell t i).rest.x‖ + (motion.cell t i).rest.L + limits.longest
  let far : ℝ := ∑ i, |place i| + ∑ i, |(motion.cell t i).mark.divisionLength| +
    ∑ i, ‖(motion.cell t i).mark.anchor‖ + |state.biomass| / (Real.pi * limits.thinnest ^ 2)
  have far_eq : far = ∑ i, |place i| + ∑ i, |(motion.cell t i).mark.divisionLength| +
    ∑ i, ‖(motion.cell t i).mark.anchor‖ + |state.biomass| / (Real.pi * limits.thinnest ^ 2) := rfl
  have first : 0 ≤ ∑ i, |place i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have second : 0 ≤ ∑ i, |(motion.cell t i).mark.divisionLength| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have third : 0 ≤ |state.biomass| / (Real.pi * limits.thinnest ^ 2) := by positivity
  have fourth : 0 ≤ ∑ i, ‖(motion.cell t i).mark.anchor‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have anchor_le (i : start.alive) : ‖(motion.cell t i).mark.anchor‖ ≤ far := by
    have := Finset.single_le_sum (f := fun i => ‖(motion.cell t i).mark.anchor‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  have place_le (i : start.alive) : place i ≤ far := by
    have := (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |place i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    linarith
  have length_le (i : start.alive) : |(motion.cell t i).mark.divisionLength| ≤ far := by
    have := Finset.single_le_sum (f := fun i => |(motion.cell t i).mark.divisionLength|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  refine ⟨far, ⟨⟨fun i => ?_, solves.isPressed t_mem, fun i sort => ?_,
    fun i j k rest descends => ?_⟩, fun i => ?_, fun i => ?_,
    fun none => C_eq solves none (inRange.unpressed none) t_mem,
    fun i s => solves.species_nonneg t t_mem i s, fun k => solves.c_nonneg k t t_mem,
    fun k => (solves.c_bounded k).imp fun _ le => le t t_mem, fun i => ?_, fun i => ?_,
    fun i _ => ?_, anchor_le, ?_⟩⟩
  · exact (inRange.orderly.thick i).trans_eq (solves.radius t t_mem i).symm
  · refine le_of_le_of_eq ?_ ((solves.waits i sort).eq t t_mem).symm
    rw [solves.cell_start]
    exact add_nonneg (inRange.orderly.waited_nonneg i sort)
      (intervalIntegral.integral_nonneg t_mem.1 fun _ _ => model.events.hazard_nonneg _ _ _)
  · obtain ⟨sort, count, less, same⟩ := inRange.orderly.apart i j k rest descends
    exact ⟨sort, count, less.trans_eq (congrFun (solves.chances t t_mem i) sort).symm, same⟩
  · change ((model.rangeOf (motion.cell t i).mark.strain).leastRadius : ℝ) ≤
      (motion.cell t i).rest.r
    rw [mark i, solves.radius t t_mem i]
    exact inRange.least_radius i
  · change (motion.cell t i).rest.r ≤
      ((model.rangeOf (motion.cell t i).mark.strain).greatestRadius : ℝ)
    rw [mark i, solves.radius t t_mem i]
    exact inRange.greatest_radius i
  · change ((motion.cell t i).mark.strain, (motion.cell t i).mark.property) ∈ limits.marks
    rw [mark i]
    exact inRange.mark_mem i
  · exact place_le i
  · exact length_le i
  · have mass : state.biomass ≤ Real.pi * limits.thinnest ^ 2 *
        (|state.biomass| / (Real.pi * limits.thinnest ^ 2)) := by
      rw [mul_div_cancel₀ _ pos.ne']
      exact le_abs_self _
    refine mass.trans (mul_le_mul_of_nonneg_left ?_ pos.le)
    linarith

/-- No cell shrinks. -/
theorem rateAt_nonneg {t : ℝ} (t_mem : t ∈ Icc 0 T) (i : start.alive) : 0 ≤ rateAt motion i t := by
  obtain ⟨far, within⟩ := exists_inRange solves inRange t_mem
  exact within.growing_nonneg sound (bears solves t_mem) i

/-- The biomass of a cell never falls. -/
theorem B_mono {s t : ℝ} (s_mem : s ∈ Icc 0 T) (t_mem : t ∈ Icc 0 T) (le : s ≤ t)
    (i : start.alive) : (motion.cell s i).rest.B ≤ (motion.cell t i).rest.B := by
  have law := gains solves (s_mem.1.trans s_mem.2) i
  have split := intervalIntegral.integral_add_adjacent_intervals (law.integrable_of_mem s_mem)
    ((law.integrable_of_mem s_mem).symm.trans (law.integrable_of_mem t_mem))
  have positive : 0 ≤ ∫ u in s..t, rateAt motion i u * (motion.cell u i).rest.B := by
    refine intervalIntegral.integral_nonneg le fun u u_mem => mul_nonneg
      (rateAt_nonneg solves sound inRange ⟨s_mem.1.trans u_mem.1, u_mem.2.trans t_mem.2⟩ i) ?_
    have r_pos := (motion.cell u i).rest.r_pos
    have l_nonneg := (motion.cell u i).rest.l_nonneg
    unfold Rod.B
    positivity
  have now := law.eq s s_mem
  have later := law.eq t t_mem
  linarith

/-- **How fast a colony spreads**: the greatest speed of its cells. -/
noncomputable def spreading (motion : MotionFrom start) (t : ℝ) : ℝ :=
  ‖fun i => drifting (postureAt motion t) i‖

omit solves sound inRange in
/-- That is not negative. -/
theorem spreading_nonneg (t : ℝ) : 0 ≤ spreading motion t :=
  norm_nonneg _

omit sound inRange in
/-- It can be integrated. -/
theorem intervalIntegrable_spreading (T_nonneg : 0 ≤ T) :
    IntervalIntegrable (spreading motion) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T_nonneg]
  have whole : IntegrableOn (fun t (i : start.alive) => drifting (postureAt motion t) i)
      (Ioc 0 T) volume := Integrable.of_eval fun i =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T_nonneg).mp
      (drifts solves T_nonneg i).integrable
  exact whole.norm

omit solves sound inRange in
/-- What a colony has spread is not negative. -/
theorem integral_spreading_nonneg {t : ℝ} (t_nonneg : 0 ≤ t) :
    0 ≤ ∫ s in 0..t, spreading motion s :=
  intervalIntegral.integral_nonneg t_nonneg fun s _ => spreading_nonneg s

omit sound inRange in
/-- No cell goes farther than the colony spreads. -/
theorem norm_x_le {t : ℝ} (t_mem : t ∈ Icc 0 T) (i : start.alive) :
    ‖(motion.cell t i).rest.x‖ ≤
      ‖(start.cell i).rest.x‖ + ∫ s in 0..t, spreading motion s := by
  have T_nonneg := t_mem.1.trans t_mem.2
  rw [(drifts solves T_nonneg i).eq t t_mem, solves.cell_start]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  exact intervalIntegral.norm_integral_le_of_norm_le t_mem.1
    (.of_forall fun s _ => norm_le_pi_norm (fun i => drifting (postureAt motion s) i) i)
    ((intervalIntegrable_spreading solves T_nonneg).mono_set (uIcc_subset_uIcc_left
      (by rwa [uIcc_of_le T_nonneg])))

/-- **The reach of a colony** in a motion, which grows with its biomass and as it spreads. -/
noncomputable def reachAt (limits : model.Limits) (reach : ℝ) (motion : MotionFrom start)
    (t : ℝ) : ℝ :=
  reach + ((postureAt motion t).biomass - start.biomass) / (Real.pi * limits.thinnest ^ 2) +
    ∫ s in 0..t, spreading motion s

/-- **A colony in range stays in range** between events. -/
theorem inRange_postureAt {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    InRange limits (reachAt limits reach motion t) (postureAt motion t).toState := by
  obtain ⟨far, within⟩ := exists_inRange solves inRange t_mem
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, t_mem.1.trans t_mem.2⟩
  have thin := limits.thinnest_pos
  have pos : 0 < Real.pi * limits.thinnest ^ 2 := by positivity
  have grown : (postureAt motion t).biomass - start.biomass =
      ∑ i, ((motion.cell t i).rest.B - (start.cell i).rest.B) :=
    (Finset.sum_sub_distrib _ _).symm
  have cell_le (i : start.alive) :
      (motion.cell t i).rest.B - (start.cell i).rest.B ≤
        (postureAt motion t).biomass - start.biomass := by
    rw [grown]
    refine Finset.single_le_sum (f := fun i =>
      (motion.cell t i).rest.B - (start.cell i).rest.B) (fun j _ => ?_) (Finset.mem_univ i)
    have := B_mono solves sound inRange zero_mem t_mem t_mem.1 j
    rw [solves.cell_start] at this
    exact sub_nonneg.mpr this
  have grown_nonneg : 0 ≤ (postureAt motion t).biomass - start.biomass := by
    rw [grown]
    refine Finset.sum_nonneg fun j _ => ?_
    have := B_mono solves sound inRange zero_mem t_mem t_mem.1 j
    rw [solves.cell_start] at this
    exact sub_nonneg.mpr this
  have spread_nonneg := integral_spreading_nonneg (motion := motion) t_mem.1
  refine { within with
    place_le := fun i => ?_
    divisionLength_le := fun i bounded => ?_
    anchor_le := fun i => ?_
    biomass_le := ?_ }
  · have before := inRange.place_le i
    have longer : (motion.cell t i).rest.L - (start.cell i).rest.L ≤
        ((postureAt motion t).biomass - start.biomass) / (Real.pi * limits.thinnest ^ 2) := by
      rw [le_div_iff₀ pos]
      refine le_trans ?_ (cell_le i)
      have thick := inRange.orderly.thick i
      have L_le : (start.cell i).rest.L ≤ (motion.cell t i).rest.L := by
        have mass := B_mono solves sound inRange zero_mem t_mem t_mem.1 i
        rw [solves.cell_start] at mass
        unfold Rod.B at mass
        rw [solves.radius t t_mem i] at mass
        have r_pos := (start.cell i).rest.r_pos
        unfold Rod.L
        rw [solves.radius t t_mem i]
        exact le_of_mul_le_mul_left mass (by positivity)
      have square := pow_le_pow_left₀ thin.le thick 2
      have form : (motion.cell t i).rest.B - (start.cell i).rest.B =
          ((motion.cell t i).rest.L - (start.cell i).rest.L) *
            (Real.pi * (start.cell i).rest.r ^ 2) := by
        unfold Rod.B Rod.L
        rw [solves.radius t t_mem i]
        ring
      rw [form]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left square Real.pi_pos.le)
        (sub_nonneg.mpr L_le)
    change ‖(motion.cell t i).rest.x‖ + (motion.cell t i).rest.L + limits.longest ≤ _
    unfold reachAt
    linarith [norm_x_le solves t_mem i]
  · have mark := solves.mark t t_mem i
    change |(motion.cell t i).mark.divisionLength| ≤ _
    change (model.rangeOf (motion.cell t i).mark.strain).holdsLength at bounded
    rw [mark] at bounded ⊢
    refine (inRange.divisionLength_le i bounded).trans ?_
    have more : 0 ≤ ((postureAt motion t).biomass - start.biomass) /
        (Real.pi * limits.thinnest ^ 2) := by positivity
    unfold reachAt
    linarith
  · change ‖(motion.cell t i).mark.anchor‖ ≤ _
    rw [solves.mark t t_mem i]
    have more : 0 ≤ ((postureAt motion t).biomass - start.biomass) /
        (Real.pi * limits.thinnest ^ 2) := by positivity
    have far := inRange.anchor_le i
    unfold reachAt
    linarith
  · unfold reachAt
    rw [mul_add, mul_add, mul_div_cancel₀ _ pos.ne']
    linarith [inRange.biomass_le, mul_nonneg pos.le spread_nonneg]

end Laws

end Model

end MicroSimulator
