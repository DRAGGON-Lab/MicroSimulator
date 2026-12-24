module

public import MicroSimulator.Coupling.History /- Stretch -/
public import MicroSimulator.Document.Moves /- drifting, exists_drifting_le -/
public import MicroSimulator.Transport.Diffusing /- exists_isTestSolute_one -/
public import Mathlib.MeasureTheory.SpecificCodomains.Pi /- Integrable.of_eval -/

/-!
# A colony between events

Between events a colony in range stays in range, and its census grows by no more than what
`Production` allows at each instant,

  `y_v(t) ≤ y_v(0) + C ∫₀ᵗ (t₁(y) + ⋯ + tₙ(y))`,

which is `Model.exists_census_le`.

Growth is not negative, so no cell shortens at rest and the biomass never falls. The reach of the
colony grows by what its cells lengthen, and by how far they push each other. A species is diluted
as its cell grows, and only its rule adds to it. The amount of a signal changes by what the cells
release, take up, and break down, since none crosses the sides of the device. The law of a signal is
stated for test fields, and the amount is that law for a field that is one all over the device.
-/

@[expose] public section

open MeasureTheory Set
open scoped Gradient

namespace MicroSimulator

open Document Monomial

/-- A sum of monomials of quantities that vary continuously does so. -/
theorem Monomial.continuousOn_total {κ ξ : Type*} [Fintype κ] [Fintype ξ]
    (list : List (Monomial κ ξ)) {y : ℝ → Document.Quantity κ ξ → ℝ} {s : Set ℝ}
    (continuous : ∀ v, ContinuousOn (fun t => y t v) s) :
    ContinuousOn (fun t => total list (y t)) s := by
  induction list with
  | nil => simpa [total] using continuousOn_const
  | cons t list step =>
    simp only [total, List.map_cons, List.sum_cons] at step ⊢
    refine ContinuousOn.add ?_ step
    unfold value
    exact continuousOn_finsetProd _ fun v _ =>
      (continuous v).rpow_const fun _ _ => .inr (NNRat.cast_nonneg _)

namespace Model

variable {model : Model} {limits : model.Limits} {reach T : ℝ} {start : model.State}
  {motion : Motion model.device (Fin model.names.signals) (Fin model.names.species)
    (Mark model.names) start.alive}

/-- **The posture of a motion** after the time `t`. -/
noncomputable abbrev postureAt (motion : Motion model.device (Fin model.names.signals)
    (Fin model.names.species) (Mark model.names) start.alive) (t : ℝ) : model.Posture :=
  motion.posture start.t t

/-- The rate at which a cell grows in a motion, under its load. -/
noncomputable abbrev rateAt (motion : Motion model.device (Fin model.names.signals)
    (Fin model.names.species) (Mark model.names) start.alive) (i : start.alive) (t : ℝ) : ℝ :=
  model.growing (postureAt motion t) i

section Laws

variable (solves : model.coupled.IsSolution T start motion)
include solves

omit solves in
/-- Cells that solve the laws bear what pushes them. -/
theorem bears (solves : model.coupled.IsSolution T start motion) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    model.Bears (postureAt motion t) :=
  ⟨solves.rod_eq_pressed t_mem, solves.contact t t_mem⟩

/-- **A cell drifts** by what pushes it. -/
theorem drifts (T_nonneg : 0 ≤ T) (i : start.alive) :
    Integrates T (fun t => (motion.cell t i).rest.x) fun t => drifting (postureAt motion t) i := by
  refine (solves.moves i).congr_ae T_nonneg (fun _ _ => rfl) ?_
  filter_upwards [solves.flow] with t still t_mem
  have rest : motion.u t = 0 := still t_mem
  exact velocity_eq (motion.instant start.t t) i rest

/-- Its axis turns so. -/
theorem rotates (T_nonneg : 0 ≤ T) (i : start.alive) :
    Integrates T (fun t => (motion.cell t i).rest.p) fun t => rotating (postureAt motion t) i := by
  refine (solves.turns i).congr_ae T_nonneg (fun _ _ => rfl) ?_
  filter_upwards [solves.flow] with t still t_mem
  have rest : motion.u t = 0 := still t_mem
  exact turning_eq (motion.instant start.t t) i rest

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
      exact Contacts.on_none _ _
    have wide : 2 * r ≤ (motion.rod s i).L := by
      have same : (motion.rod s i).r = r :=
        (solves.rod_r s s_mem i).trans (solves.radius s s_mem i)
      have := (motion.rod s i).l_nonneg
      unfold Rod.L
      linarith
    set ζ := dragAlong μ (motion.rod s i).l (motion.rod s i).r with ζ_eq
    have ζ_le : Real.pi * μ * r / 5 ≤ ζ := by
      have r_eq : (motion.rod s i).r = r :=
        (solves.rod_r s s_mem i).trans (solves.radius s s_mem i)
      exact r_eq ▸ le_dragAlong μ_pos (motion.rod s i).l_nonneg (motion.rod s i).r_pos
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
    |state.biomass| / (Real.pi * limits.thinnest ^ 2)
  have far_eq : far = ∑ i, |place i| + ∑ i, |(motion.cell t i).mark.divisionLength| +
    |state.biomass| / (Real.pi * limits.thinnest ^ 2) := rfl
  have first : 0 ≤ ∑ i, |place i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have second : 0 ≤ ∑ i, |(motion.cell t i).mark.divisionLength| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have third : 0 ≤ |state.biomass| / (Real.pi * limits.thinnest ^ 2) := by positivity
  have place_le (i : start.alive) : place i ≤ far := by
    have := (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |place i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    linarith
  have length_le (i : start.alive) : |(motion.cell t i).mark.divisionLength| ≤ far := by
    have := Finset.single_le_sum (f := fun i => |(motion.cell t i).mark.divisionLength|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  refine ⟨far, ⟨⟨fun i => ?_, solves.isPressed t_mem, fun i => ?_, fun i j k rest descends => ?_⟩,
    fun i => ?_, fun i => ?_,
    fun none => C_eq solves none (inRange.unpressed none) t_mem,
    fun i s => solves.species_nonneg t t_mem i s, fun k => solves.c_nonneg k t t_mem, fun i => ?_,
    fun i => ?_, fun i _ => ?_, ?_⟩⟩
  · exact (inRange.orderly.thick i).trans_eq (solves.radius t t_mem i).symm
  · refine ((solves.waits i).eq t t_mem).trans ?_
    have still : ∀ s,
        model.coupled.events.hazard (motion.posture start.t s) i = 0 := fun _ => rfl
    simp only [still, intervalIntegral.integral_zero, add_zero, solves.cell_start]
    exact inRange.orderly.waited_eq i
  · exact (inRange.orderly.descends i j k rest descends).trans_eq
      (congrArg (2 * ·) (solves.events t t_mem i).symm)
  · change ((model.strain (motion.cell t i).mark.strain).leastRadius : ℝ) ≤
      (motion.cell t i).rest.r
    rw [mark i, solves.radius t t_mem i]
    exact inRange.least_radius i
  · change (motion.cell t i).rest.r ≤
      ((model.strain (motion.cell t i).mark.strain).greatestRadius : ℝ)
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
noncomputable def spreading (motion : Motion model.device (Fin model.names.signals)
    (Fin model.names.species) (Mark model.names) start.alive) (t : ℝ) : ℝ :=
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
noncomputable def reachAt (limits : model.Limits) (reach : ℝ) (motion : Motion model.device
    (Fin model.names.signals) (Fin model.names.species) (Mark model.names) start.alive)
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
    change (model.strain (motion.cell t i).mark.strain).HoldsDivisionLength at bounded
    rw [mark] at bounded ⊢
    refine (inRange.divisionLength_le i bounded).trans ?_
    have more : 0 ≤ ((postureAt motion t).biomass - start.biomass) /
        (Real.pi * limits.thinnest ^ 2) := by positivity
    unfold reachAt
    linarith
  · unfold reachAt
    rw [mul_add, mul_add, mul_div_cancel₀ _ pos.ne']
    linarith [inRange.biomass_le, mul_nonneg pos.le spread_nonneg]

end Laws

/-! ### The census in time -/

/-- **The census of a motion** after the time `t`. -/
noncomputable def censusAt (limits : model.Limits) (reach : ℝ) (motion : Motion model.device
    (Fin model.names.signals) (Fin model.names.species) (Mark model.names) start.alive)
    (t : ℝ) : model.names.Quantity → ℝ :=
  census (postureAt motion t).toState (reachAt limits reach motion t)

section Laws

variable (solves : model.coupled.IsSolution T start motion)
include solves

/-- **The amount of a signal** is the integral of a rate that is at most what the cells release. -/
theorem exists_amount (sound : model.isSound) (covered : model.coversDevice)
    (inRange : InRange limits reach start) (k : Fin model.names.signals) :
    ∃ rate : ℝ → ℝ, Integrates T (fun t => ∫ x in model.device.Ω, (motion.c t k).fst x) rate ∧
      ∀ t ∈ Icc 0 T, rate t ≤
        ∑ i, max ((model.strainOf (postureAt motion t) i).valueOf
          (model.reading (postureAt motion t) i) (rateAt motion i t * (motion.cell t i).rest.B)
            ((model.strainOf (postureAt motion t) i).exchange k)) 0 := by
  obtain ⟨φ, test, one⟩ := Device.exists_isTestSolute_one (isBounded_device covered k)
  have law := solves.transports k φ test
  have measurable := model.device.open_Ω.measurableSet
  have same : (fun t => ∫ x in model.device.Ω, (motion.c t k).fst x * φ x) =
      fun t => ∫ x in model.device.Ω, (motion.c t k).fst x := funext fun t =>
    setIntegral_congr_fun measurable fun x x_mem => by simp only [(one x x_mem).1, mul_one]
  rw [same] at law
  refine ⟨_, law, fun t t_mem => ?_⟩
  obtain ⟨far, within⟩ := exists_inRange solves inRange t_mem
  have c_nonneg := (Lp.coeFn_nonneg _).mpr (solves.c_nonneg k t t_mem)
  have inside : ∀ᵐ x ∂model.device.volume, x ∈ model.device.Ω := ae_restrict_mem measurable
  -- nothing crosses the sides
  have crossing : ∫ x in model.device.Ω, inner ℝ ((motion.c t k).fst x • (motion.u t).fst x -
      (model.coupled.D k * model.coupled.slowing (motion.rod t) (fun i => (motion.cell t i).mark) x)
        • (motion.c t k).snd x) (∇ φ x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x x_mem => by
      rw [(one x x_mem).2, inner_zero_right]
  -- the cells only break the signal down
  have broken : 0 ≤ ∫ x in model.device.Ω,
      model.coupled.loss (motion.instant start.t t) k x * (motion.c t k).fst x * φ x := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [c_nonneg, inside] with x x_nonneg x_mem
    rw [(one x x_mem).1, mul_one]
    refine mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg ?_ ?_)
      (model.coupled.crowdKernel.nonneg _ x)) x_nonneg
    · have strain := isSound_strain sound (motion.cell t i).mark.strain
      simp only [Strain.isSound, Bool.and_eq_true] at strain
      have meets := of_decide_eq_true strain.1.1.1.2 k
      change 0 ≤ (model.strain (motion.cell t i).mark.strain).valueOf
        (model.reading (postureAt motion t) i) 0
          ((model.strain (motion.cell t i).mark.strain).degradation k)
      cases rule : (model.strain (motion.cell t i).mark.strain).degradation k with
      | none => exact le_rfl
      | some rule' =>
        rw [rule] at meets
        obtain ⟨x, x_eq, sign⟩ := (Option.any_eq_true _ _).mp meets
        exact ((Sight.reads (limits.least_property _ (within.mark_mem i))
          (limits.greatest_property _ (within.mark_mem i))).valueOf (absent := none) (by simp)
            (fun _ => 0) x_eq).nonneg sign (within.sight (bears solves t_mem) i)
    · have r_pos := (motion.cell t i).rest.r_pos
      have l_nonneg := (motion.cell t i).rest.l_nonneg
      change 0 ≤ (motion.cell t i).rest.B
      unfold Rod.B
      positivity
  -- a cell takes up what it does not release
  have cells : ∑ i, (max (model.coupled.exchange (motion.instant start.t t) i k) 0 *
        model.coupled.exchangeKernel.read (motion.rod t i) φ -
      max (-model.coupled.exchange (motion.instant start.t t) i k) 0 *
        (model.coupled.exchangeKernel.read (motion.rod t i) (fun x => (motion.c t k).fst x * φ x) /
          model.coupled.exchangeKernel.read (motion.rod t i) (motion.c t k).fst)) ≤
      ∑ i, max (model.coupled.exchange (motion.instant start.t t) i k) 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have whole : model.coupled.exchangeKernel.read (motion.rod t i) φ = 1 := by
      refine Eq.trans ?_ (Kernel.setIntegral_tent model.device
        model.environment.device.region.nearest model.environment.device.region.nearest_mem
        (fun rod => 5 / 2 * rod.r) (fun rod => mul_pos (by norm_num) rod.r_pos) (motion.rod t i))
      exact setIntegral_congr_fun measurable fun x x_mem => by
        simp only [(one x x_mem).1, smul_eq_mul, mul_one]
        rfl
    have read_nonneg : 0 ≤ model.coupled.exchangeKernel.read (motion.rod t i)
        (motion.c t k).fst := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [c_nonneg] with x x_nonneg
      exact mul_nonneg (model.coupled.exchangeKernel.nonneg _ x) x_nonneg
    have read_nonneg' : 0 ≤ model.coupled.exchangeKernel.read (motion.rod t i)
        (fun x => (motion.c t k).fst x * φ x) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [c_nonneg, inside] with x x_nonneg x_mem
      rw [(one x x_mem).1, mul_one]
      exact mul_nonneg (model.coupled.exchangeKernel.nonneg _ x) x_nonneg
    rw [whole, mul_one]
    exact sub_le_self _ (mul_nonneg (le_max_right _ _) (div_nonneg read_nonneg' read_nonneg))
  have gains (i : start.alive) : model.coupled.exchange (motion.instant start.t t) i k =
      (model.strainOf (postureAt motion t) i).valueOf (model.reading (postureAt motion t) i)
        (rateAt motion i t * (motion.cell t i).rest.B)
          ((model.strainOf (postureAt motion t) i).exchange k) := by
    unfold CoupledModel.exchange
    rw [gain_eq]
    rfl
  have total : model.coupled.transport (motion.instant start.t t) k φ ≤ _ :=
    add_le_add (sub_le_self _ broken) cells
  refine total.trans_eq ((congrArg (· + _) crossing).trans ((zero_add _).trans ?_))
  exact Finset.sum_congr rfl fun i _ => congrArg (max · 0) (gains i)

variable (T_nonneg : 0 ≤ T) (sound : model.isSound) (inRange : InRange limits reach start)
include T_nonneg sound inRange

/-- The numbers of a census vary continuously between events. -/
theorem continuousOn_censusAt (covered : model.coversDevice) (v : model.names.Quantity) :
    ContinuousOn (fun t => censusAt limits reach motion t v) (Icc 0 T) := by
  have mass (i : start.alive) := (gains solves T_nonneg i).continuousOn T_nonneg
  cases v with
  | signal k =>
    obtain ⟨rate, law, _⟩ := exists_amount solves sound covered inRange k
    exact law.continuousOn T_nonneg
  | species s =>
    have parts : ContinuousOn (fun t i => (motion.cell t i).q s) (Icc 0 T) := by
      refine continuousOn_pi.mpr fun i => ?_
      have B_pos (t : ℝ) : 0 < (motion.cell t i).rest.B := by
        have r_pos := (motion.cell t i).rest.r_pos
        have l_nonneg := (motion.cell t i).rest.l_nonneg
        unfold Rod.B
        positivity
      refine (((solves.expresses i s).continuousOn T_nonneg).div (mass i)
        fun t _ => (B_pos t).ne').congr fun t _ => ?_
      exact (mul_div_cancel_right₀ _ (B_pos t).ne').symm
    exact parts.norm
  | length =>
    have parts : ContinuousOn (fun t i => (motion.cell t i).rest.L) (Icc 0 T) := by
      refine continuousOn_pi.mpr fun i => ?_
      refine (((lengthens solves i).continuousOn T_nonneg).add
        (continuousOn_const (c := 2 * (start.cell i).rest.r))).congr fun t t_mem => ?_
      change (motion.cell t i).rest.l + 2 * (motion.cell t i).rest.r = _
      rw [solves.radius t t_mem i]
      rfl
    exact parts.norm
  | colony =>
    have whole : ContinuousOn (fun t => ∑ i, (motion.cell t i).rest.B) (Icc 0 T) :=
      continuousOn_finsetSum _ fun i _ => mass i
    have spread := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_spreading solves T_nonneg) left_mem_uIcc
    rw [uIcc_of_le T_nonneg] at spread
    exact (continuousOn_const.add ((whole.sub continuousOn_const).div_const _)).add spread

/-- A cell keeps to `q(t) ≤ q(0) + ∫ h`, where `h` is above the rate of its rule. Growth only
dilutes what it has. -/
theorem species_le {h : ℝ → ℝ} (integrable : IntervalIntegrable h volume 0 T)
    (h_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ h t) (i : start.alive) (s : Fin model.names.species)
    (le : ∀ t ∈ Icc 0 T, (model.strainOf (postureAt motion t) i).valueOf
      (model.reading (postureAt motion t) i) (rateAt motion i t * (motion.cell t i).rest.B)
        ((model.strainOf (postureAt motion t) i).expression s) ≤ h t)
    {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    (motion.cell t i).q s ≤ (start.cell i).q s + ∫ u in 0..t, h u := by
  have B_pos (t : ℝ) : 0 < (motion.cell t i).rest.B := by
    have r_pos := (motion.cell t i).rest.r_pos
    have l_nonneg := (motion.cell t i).rest.l_nonneg
    unfold Rod.B
    positivity
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_nonneg⟩
  have part : uIcc 0 t ⊆ uIcc 0 T :=
    uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])
  have law := solves.expresses i s
  have now := law.eq t t_mem
  have rises : ∫ u in 0..t, model.coupled.rules.expression
        (model.coupled.reading (motion.instant start.t u) i)
        (model.coupled.gain (motion.instant start.t u) i) s * (motion.cell u i).rest.B ≤
      (∫ u in 0..t, h u) * (motion.cell t i).rest.B := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on t_mem.1 (law.integrable_of_mem t_mem)
      ((integrable.mono_set part).mul_const _) fun u u_mem => ?_
    have u_mem' : u ∈ Icc 0 T := ⟨u_mem.1, u_mem.2.trans t_mem.2⟩
    rw [gain_eq]
    exact mul_le_mul (le u u_mem') (B_mono solves sound inRange u_mem' t_mem u_mem.2 i)
      (B_pos u).le (h_nonneg u u_mem')
  have before := B_mono solves sound inRange zero_mem t_mem t_mem.1 i
  have q_nonneg := solves.species_nonneg 0 zero_mem i s
  refine le_of_mul_le_mul_right ?_ (B_pos t)
  rw [← solves.cell_start, add_mul]
  exact now.trans_le (add_le_add (mul_le_mul_of_nonneg_left before q_nonneg) rises)

omit sound inRange in
/-- The reach rises by at most the integrals of `h`, which is above the gain of the colony, and of
`h'`, which is above the speed of its cells. -/
theorem reach_le {h h' : ℝ → ℝ} (integrable : IntervalIntegrable h volume 0 T)
    (integrable' : IntervalIntegrable h' volume 0 T)
    (le : ∀ t ∈ Icc 0 T, ∑ i, rateAt motion i t * (motion.cell t i).rest.B ≤ h t)
    (le' : ∀ t ∈ Icc 0 T, spreading motion t ≤ h' t) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    reachAt limits reach motion t ≤
      reach + (∫ u in 0..t, h u) / (Real.pi * limits.thinnest ^ 2) + ∫ u in 0..t, h' u := by
  have law : Integrates T (fun t => (postureAt motion t).biomass)
      fun t => ∑ i, rateAt motion i t * (motion.cell t i).rest.B := by
    refine ⟨?_, fun t t_mem => ?_⟩
    · simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
        fun i _ => (gains solves T_nonneg i).integrable
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (gains solves T_nonneg i).integrable_of_mem t_mem]
    unfold State.biomass
    refine Eq.trans ?_ Finset.sum_add_distrib
    exact Finset.sum_congr rfl fun i _ => (gains solves T_nonneg i).eq t t_mem
  have rises := law.le integrable le t_mem
  have first : (postureAt motion 0).biomass = start.biomass :=
    Finset.sum_congr rfl fun i _ => congrArg (fun cell => (cell i).rest.B) solves.cell_start
  simp only [first] at rises
  unfold reachAt
  have := limits.thinnest_pos
  have part : uIcc 0 t ⊆ uIcc 0 T :=
    uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])
  refine add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))) ?_
  · linarith
  · exact intervalIntegral.integral_mono_on t_mem.1
      ((intervalIntegrable_spreading solves T_nonneg).mono_set part) (integrable'.mono_set part)
      fun u u_mem => le' u ⟨u_mem.1, u_mem.2.trans t_mem.2⟩

end Laws

/-! ### The census grows as the check says -/

/-- **How a census grows between events.** For what the monomials hide below `K`, there is one
constant `C` for all motions of colonies in range: no number of the census rises by more than `C`
times the integral of its production. For a species this holds of each cell. -/
theorem exists_census_le (limits : model.Limits) (sound : model.isSound)
    (covered : model.coversDevice) (v : model.names.Quantity) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T reach : ℝ) (start : model.State) (motion : Motion model.device
        (Fin model.names.signals) (Fin model.names.species) (Mark model.names) start.alive),
      model.coupled.IsSolution T start motion → InRange limits reach start →
      (∀ t ∈ Icc 0 T, Within (model.production v) (censusAt limits reach motion t) K) →
      ∀ t ∈ Icc 0 T,
        let made := C * ∫ u in 0..t, total (model.production v) (censusAt limits reach motion u)
        match v with
        | .species s => ∀ i, (motion.cell t i).q s ≤ (start.cell i).q s + made
        | _ => censusAt limits reach motion t v ≤ census start reach v + made := by
  -- what all four cases share
  have shared {T reach : ℝ} {start : model.State} {motion : Motion model.device
        (Fin model.names.signals) (Fin model.names.species) (Mark model.names) start.alive}
      (solves : model.coupled.IsSolution T start motion) (inRange : InRange limits reach start)
      (T_nonneg : 0 ≤ T) (C : ℝ) :
      IntervalIntegrable
        (fun u => C * total (model.production v) (censusAt limits reach motion u)) volume 0 T :=
    ((continuousOn_total _ fun w =>
      continuousOn_censusAt solves T_nonneg sound inRange covered w).const_smul
        C).intervalIntegrable_of_Icc T_nonneg
  cases v with
  | signal k =>
    obtain ⟨C, C_nonneg, bound⟩ := exists_release_le limits sound covered k K
    refine ⟨C, C_nonneg, fun T reach start motion solves inRange within t t_mem => ?_⟩
    have T_nonneg := t_mem.1.trans t_mem.2
    obtain ⟨rate, law, le⟩ := exists_amount solves sound covered inRange k
    have := law.le (shared solves inRange T_nonneg C) (fun u u_mem => (le u u_mem).trans
      (bound _ _ (inRange_postureAt solves sound inRange u_mem)
        (bears solves u_mem)
        (within u u_mem))) t_mem
    rw [intervalIntegral.integral_const_mul, solves.c_start] at this
    exact this
  | species s =>
    obtain ⟨C, C_nonneg, bound⟩ := exists_expression_le limits sound covered s K
    refine ⟨C, C_nonneg, fun T reach start motion solves inRange within t t_mem i => ?_⟩
    have T_nonneg := t_mem.1.trans t_mem.2
    have := species_le solves T_nonneg sound inRange (shared solves inRange T_nonneg C)
      (fun u u_mem => mul_nonneg C_nonneg
        (total_nonneg (inRange_postureAt solves sound inRange u_mem).census_nonneg)) i s
      (fun u u_mem => bound _ _ (inRange_postureAt solves sound inRange u_mem)
        (bears solves u_mem) (within u u_mem) i) t_mem
    rwa [intervalIntegral.integral_const_mul] at this
  | length =>
    obtain ⟨C, C_nonneg, bound⟩ := exists_length_le limits sound covered K
    refine ⟨C, C_nonneg, fun T reach start motion solves inRange within t t_mem => ?_⟩
    have T_nonneg := t_mem.1.trans t_mem.2
    have made_nonneg : 0 ≤ C * ∫ u in 0..t,
        total (model.production .length) (censusAt limits reach motion u) :=
      mul_nonneg C_nonneg (intervalIntegral.integral_nonneg t_mem.1 fun u u_mem => total_nonneg
        (inRange_postureAt solves sound inRange ⟨u_mem.1, u_mem.2.trans t_mem.2⟩).census_nonneg)
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) made_nonneg)).mpr fun i => ?_
    have law := (lengthens solves i).le (shared solves inRange T_nonneg C) (fun u u_mem =>
      bound _ _ (inRange_postureAt solves sound inRange u_mem)
        (bears solves u_mem)
        (within u u_mem) i) t_mem
    rw [intervalIntegral.integral_const_mul, solves.cell_start] at law
    have before := (le_abs_self _).trans (norm_le_pi_norm (fun i => (start.cell i).rest.L) i)
    refine (abs_of_pos (motion.cell t i).rest.L_pos).trans_le ?_
    change (motion.cell t i).rest.l + 2 * (motion.cell t i).rest.r ≤ _
    rw [solves.radius t t_mem i]
    change (start.cell i).rest.l + 2 * (start.cell i).rest.r ≤ _ at before
    change _ ≤ ‖fun i => (start.cell i).rest.L‖ + _
    linarith
  | colony =>
    obtain ⟨C, C_nonneg, bound⟩ := exists_gain_le limits sound covered K
    obtain ⟨C', C'_nonneg, bound'⟩ := exists_drifting_le limits sound
    have thin := limits.thinnest_pos
    refine ⟨C / (Real.pi * limits.thinnest ^ 2) + C', by positivity,
      fun T reach start motion solves inRange within t t_mem => ?_⟩
    have T_nonneg := t_mem.1.trans t_mem.2
    have := reach_le (limits := limits) (reach := reach) solves T_nonneg
      (shared solves inRange T_nonneg C) (shared solves inRange T_nonneg C')
      (fun u u_mem => bound _ _ (inRange_postureAt solves sound inRange u_mem)
        (bears solves u_mem) (within u u_mem))
      (fun u u_mem => bound' _ _ (inRange_postureAt solves sound inRange u_mem)
        (bears solves u_mem)) t_mem
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      mul_div_right_comm, add_assoc, ← add_mul] at this
    exact this

end Model

end MicroSimulator
