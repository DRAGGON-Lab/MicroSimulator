module

public import MicroSimulator.Coupling.Colony.AboveLevels /- IsCourse.above_le -/
public import MicroSimulator.WellPosedness.Boundedness.Production /- production, exists_drifting_le -/
public import MicroSimulator.WellPosedness.Equations.Signals /- isCourse_isSolution -/
public import Mathlib.MeasureTheory.SpecificCodomains.Pi /- Integrable.of_eval -/

/-!
# The quantities grow as the check says

Between events a quantity of a colony grows by no more than what `Production` allows at each
instant,

  `y_v(t) ≤ y_v(0) + C ∫₀ᵗ (t₁(y) + ⋯ + tₙ(y))`,

which is `Model.exists_quantity_le`.

The reach of the colony grows by what its cells lengthen, by how far they push each other, and by
how far the fluid carries them. A species is diluted as its cell grows, and only its rule adds to
it. The amount of a signal above the levels of its ports grows by at most what the cells release,
`Model.amount_le`. What enters through a port stands no higher than the highest level, so it adds
nothing to that amount, and what leaves, or is taken up, only lowers it.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

open Document Monomial

/-- A sum of monomials of quantities that vary continuously does so. -/
theorem Monomial.continuousOn_total {κ ξ π : Type*} [Fintype κ] [Fintype ξ] [Fintype π]
    (list : List (Monomial κ ξ π)) {y : ℝ → Document.Quantity κ ξ π → ℝ} {s : Set ℝ}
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
  {motion : MotionFrom start}

/-! ### The quantities in time -/

/-- **The quantities of a motion** after the time `t`. -/
noncomputable def quantitiesAt (limits : model.Limits) (reach : ℝ) (motion : MotionFrom start)
    (t : ℝ) : model.names.Quantity → ℝ :=
  quantities (postureAt motion t).toState (reachAt limits reach motion t)

section Laws

variable (solves : model.coupled.IsSolution T start motion)
include solves

/-- **What a cell releases** along a motion is what its rule states, where that is not negative. -/
theorem releases_eq [IsFiniteMeasure model.device.volume] (sound : model.isSound)
    (inRange : InRange limits reach start) {weights : Weights start model.device.volume}
    (tents : weights.AreTents) {t : ℝ} (t_mem : t ∈ Icc 0 T) (i : start.alive)
    (k : Fin model.names.signals) :
    (moving sound inRange weights).releases ((moving sound inRange weights).senses
      (MovingColony.contents (fun k => (motion.c t k).fst) (numbersOf (motion.cell t)))) i k =
        max ((model.strainOf (postureAt motion t) i).valueOf
          (model.reading (postureAt motion t) i) (rateAt motion i t * (motion.cell t i).rest.B)
            ((model.strainOf (postureAt motion t) i).exchange k)) 0 := by
  have reads (i k) := read_nonneg (solves.c_nonneg k t t_mem) (motion.cell t i).rest
  have senses := senses_isSolution (ρ := fun t i k => model.exchangeKernel.read
    (motion.cell t i).rest (motion.c t k).fst) solves inRange.unpressed t_mem (fun _ _ => rfl)
      reads
  have senses_eq := senses_contents inRange sound tents isProgram_statement
    (fun k => solves.c_nonneg k t t_mem) (numbersOf (motion.cell t))
  have cells (i) := (congrFun (cell_eq solves inRange.unpressed t_mem) i).symm
  simp only [cells] at senses_eq
  change max (givesOf ((moving sound inRange weights).senses (MovingColony.contents _ _)) i k) 0 = _
  rw [senses_eq, ← senses.exchange_eq i k]
  unfold CoupledModel.exchange
  rw [gain_eq]
  rfl

/-- **The amount of a signal above its ports** rises by at most the integral of `h`, which is above
what the cells release. -/
theorem amount_le (sound : model.isSound) (covered : model.isCovered)
    (inRange : InRange limits reach start) (k : Fin model.names.signals) {h : ℝ → ℝ}
    (integrable : IntervalIntegrable h volume 0 T)
    (le : ∀ t ∈ Icc 0 T, ∑ i, max ((model.strainOf (postureAt motion t) i).valueOf
      (model.reading (postureAt motion t) i) (rateAt motion i t * (motion.cell t i).rest.B)
        ((model.strainOf (postureAt motion t) i).exchange k)) 0 ≤ h t) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) :
    model.device.above (model.highest k) (motion.c t k).fst ≤
      model.device.above (model.highest k) (start.c k) + ∫ u in 0..t, h u := by
  have T_nonneg := t_mem.1.trans t_mem.2
  have bounded := isBounded_device sound k
  have finite : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
  obtain ⟨weights, tents⟩ := exists_weights bounded start
  have course := isCourse_isSolution inRange sound tents covered bounded T_nonneg solves
  obtain ⟨α, β, diffuses⟩ := model.exists_diffusesAmong bounded
  have numbers := course.continuousOn_numbers T_nonneg
  obtain ⟨releases, grows⟩ := course.above_le_later T_nonneg bounded
    ((diffuses inRange k).along measurableSet_Icc numbers)
    (course.memLp_answer_later
      ((isTimedRate_flowOf sound isProgram_statement inRange).later start.t) T_nonneg)
    (M := model.highest k) (fun t side => level_le_highest k (isStated_statement _) _ side)
    tents.integral_near_le
  have fed : (moving sound inRange weights).surplus k (model.highest k) = 0 := by
    refine MovingColony.surplus_eq_zero ?_
    change (weights.feed k).field 2 ≤ _
    rw [tents.feed_eq k]
    exact Device.field_fed_le fun j j_mem => feed_le_highest k j_mem
  refine (grows t t_mem).trans (add_le_add le_rfl ?_)
  rw [fed, mul_zero, add_zero]
  have part : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le t_mem.1]
    exact Icc_subset_Icc_right t_mem.2
  refine intervalIntegral.integral_mono_on t_mem.1
    (releases.mono part).intervalIntegrable
    (integrable.mono_set (by rwa [uIcc_of_le T_nonneg])) fun s s_mem => ?_
  have s_mem' : s ∈ Icc 0 T := ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
  exact (Finset.sum_congr rfl fun i _ =>
    releases_eq solves sound inRange tents s_mem' i k).trans_le (le s s_mem')

variable (T_nonneg : 0 ≤ T) (sound : model.isSound) (inRange : InRange limits reach start)
include T_nonneg sound inRange

omit sound inRange in
/-- The quantities vary continuously between events. -/
theorem continuousOn_quantitiesAt (sound : model.isSound) (v : model.names.Quantity) :
    ContinuousOn (fun t => quantitiesAt limits reach motion t v) (Icc 0 T) := by
  have mass (i : start.alive) := (gains solves T_nonneg i).continuousOn T_nonneg
  cases v with
  | signal k =>
    have bounded := isBounded_device sound k
    have finite : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
    exact (Device.continuous_above _).comp_continuousOn (solves.c_continuous k)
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
  | count p =>
    refine (continuousOn_const (c := quantities start reach (.count p))).congr fun t t_mem => ?_
    refine congrArg (fun held : start.alive → ℝ => ‖held‖) (funext fun i => ?_)
    exact congrArg (fun mark => (model.poolOf p mark.property : ℝ)) (solves.mark t t_mem i)
  | biomass =>
    have whole : ContinuousOn (fun t => ∑ i, (motion.cell t i).rest.B) (Icc 0 T) :=
      continuousOn_finsetSum _ fun i _ => mass i
    exact whole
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
/-- The biomass rises by at most the integral of `h`, which is above the gain of the colony. -/
theorem biomass_le {h : ℝ → ℝ} (integrable : IntervalIntegrable h volume 0 T)
    (le : ∀ t ∈ Icc 0 T, ∑ i, rateAt motion i t * (motion.cell t i).rest.B ≤ h t)
    {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    (postureAt motion t).biomass ≤ start.biomass + ∫ u in 0..t, h u := by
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
  rwa [first] at rises

omit sound inRange in
/-- The reach rises by at most the integrals of `h`, which is above the gain of the colony, and of
`h'`, which is above the speed of its cells at almost every time. -/
theorem reach_le {h h' : ℝ → ℝ} (integrable : IntervalIntegrable h volume 0 T)
    (integrable' : IntervalIntegrable h' volume 0 T)
    (le : ∀ t ∈ Icc 0 T, ∑ i, rateAt motion i t * (motion.cell t i).rest.B ≤ h t)
    (le' : ∀ᵐ t, t ∈ Icc 0 T → spreading motion t ≤ h' t) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    reachAt limits reach motion t ≤
      reach + (∫ u in 0..t, h u) / (Real.pi * limits.thinnest ^ 2) + ∫ u in 0..t, h' u := by
  have rises := biomass_le solves T_nonneg integrable le t_mem
  unfold reachAt
  have := limits.thinnest_pos
  have part : uIcc 0 t ⊆ uIcc 0 T :=
    uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])
  refine add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))) ?_
  · linarith
  · refine intervalIntegral.integral_mono_ae_restrict t_mem.1
      ((intervalIntegrable_spreading solves T_nonneg).mono_set part) (integrable'.mono_set part)
      ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
    filter_upwards [le'] with u le' u_mem
    exact le' ⟨u_mem.1, u_mem.2.trans t_mem.2⟩

end Laws

/-! ### The quantities grow as the check says -/

/-- What the quantities allow to be made can be integrated over a motion. -/
private theorem integrable_production {T reach : ℝ} {start : model.State}
    {motion : MotionFrom start} (solves : model.coupled.IsSolution T start motion)
    (sound : model.isSound) (v : model.names.Quantity) (T_nonneg : 0 ≤ T) (C : ℝ) :
    IntervalIntegrable
      (fun u => C * total (model.production v) (quantitiesAt limits reach motion u)) volume 0 T :=
  ((continuousOn_total _ fun w =>
    continuousOn_quantitiesAt solves T_nonneg sound w).const_smul
      C).intervalIntegrable_of_Icc T_nonneg

/-- **How the quantities grow between events.** For what the monomials hide below `K`, there is one
constant `C` for all motions of colonies in range: no quantity rises by more than `C`
times the integral of its production. For a species this holds of each cell. The counts stay as they
are, and for a pool it holds of what each cell has waited for the reactions that add to it, each
wait times what its reaction adds. -/
theorem exists_quantity_le (limits : model.Limits) (sound : model.isSound)
    (covered : model.isCovered) (v : model.names.Quantity) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T reach : ℝ) (start : model.State) (motion : MotionFrom start),
      model.coupled.IsSolution T start motion → InRange limits reach start →
      (∀ t ∈ Icc 0 T, Within (model.production v) (quantitiesAt limits reach motion t) K) →
      ∀ t ∈ Icc 0 T,
        let made := C * ∫ u in 0..t, total (model.production v) (quantitiesAt limits reach motion u)
        match v with
        | .species s => ∀ i, (motion.cell t i).q s ≤ (start.cell i).q s + made
        | .count p => ∀ i, ∑ sort, model.gainOf p sort * (motion.cell t i).waited sort ≤
            ∑ sort, model.gainOf p sort * (start.cell i).waited sort + made
        | _ => quantitiesAt limits reach motion t v ≤ quantities start reach v + made := by
  cases v with
  | signal k =>
    obtain ⟨C, C_nonneg, bound⟩ := exists_release_le limits sound k K
    refine ⟨C, C_nonneg, fun T reach start motion solves inRange within t t_mem => ?_⟩
    have T_nonneg := t_mem.1.trans t_mem.2
    have := amount_le solves sound covered inRange k
      (integrable_production solves sound _ T_nonneg C)
      (fun u u_mem => bound _ _ (inRange_postureAt solves sound inRange u_mem)
        (bears solves u_mem) (within u u_mem)) t_mem
    rw [intervalIntegral.integral_const_mul] at this
    exact this
  | species s =>
    obtain ⟨C, C_nonneg, bound⟩ := exists_expression_le limits sound s K
    refine ⟨C, C_nonneg, fun T reach start motion solves inRange within t t_mem i => ?_⟩
    have T_nonneg := t_mem.1.trans t_mem.2
    have := species_le solves T_nonneg sound inRange
      (integrable_production solves sound _ T_nonneg C)
      (fun u u_mem => mul_nonneg C_nonneg
        (total_nonneg (inRange_postureAt solves sound inRange u_mem).quantities_nonneg)) i s
      (fun u u_mem => bound _ _ (inRange_postureAt solves sound inRange u_mem)
        (bears solves u_mem) (within u u_mem) i) t_mem
    rwa [intervalIntegral.integral_const_mul] at this
  | length =>
    obtain ⟨C, C_nonneg, bound⟩ := exists_length_le limits sound K
    refine ⟨C, C_nonneg, fun T reach start motion solves inRange within t t_mem => ?_⟩
    have T_nonneg := t_mem.1.trans t_mem.2
    have made_nonneg : 0 ≤ C * ∫ u in 0..t,
        total (model.production .length) (quantitiesAt limits reach motion u) :=
      mul_nonneg C_nonneg (intervalIntegral.integral_nonneg t_mem.1 fun u u_mem => total_nonneg
        (inRange_postureAt solves sound inRange ⟨u_mem.1, u_mem.2.trans t_mem.2⟩).quantities_nonneg)
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) made_nonneg)).mpr fun i => ?_
    have law := (lengthens solves i).le (integrable_production solves sound _ T_nonneg C)
      (fun u u_mem => bound _ _ (inRange_postureAt solves sound inRange u_mem)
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
  | count p =>
    have subset : model.raising p ⊆ model.production (.count p) :=
      List.subset_append_left _ _
    obtain ⟨C', C'_nonneg, adds⟩ := exists_reacting_le limits sound p K
    obtain ⟨D, D_nonneg, fewer⟩ := exists_total_le_of_subset subset
    obtain ⟨C, C_eq⟩ : ∃ C, C = C' * D := ⟨_, rfl⟩
    have C_nonneg : 0 ≤ C := C_eq ▸ mul_nonneg C'_nonneg D_nonneg
    refine ⟨C, C_nonneg, fun T reach start motion solves inRange within t t_mem i => ?_⟩
    have T_nonneg := t_mem.1.trans t_mem.2
    have part {f : ℝ → ℝ} (integrable : IntervalIntegrable f volume 0 T) :
        IntervalIntegrable f volume 0 t :=
      integrable.mono_set (by
        rw [uIcc_of_le t_mem.1, uIcc_of_le T_nonneg]
        exact Icc_subset_Icc_right t_mem.2)
    have waits (sort : model.names.Chance) : IntervalIntegrable
        (fun u => model.hazard (postureAt motion u) i sort) volume 0 t :=
      part ((solves.waits i sort).integrable_of_mem ⟨T_nonneg, le_rfl⟩)
    have waited sort : (motion.cell t i).waited sort = (start.cell i).waited sort +
        ∫ u in 0..t, model.hazard (postureAt motion u) i sort := by
      have := (solves.waits i sort).eq t t_mem
      rwa [solves.cell_start] at this
    have sum : IntervalIntegrable (fun u => ∑ sort, model.gainOf p sort *
        model.hazard (postureAt motion u) i sort) volume 0 t := by
      have := IntervalIntegrable.sum Finset.univ fun sort _ =>
        (waits sort).const_mul (model.gainOf p sort : ℝ)
      simpa only [Finset.sum_fn] using this
    simp only [waited, mul_add, Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    calc ∑ sort, (model.gainOf p sort : ℝ) * ∫ u in 0..t, model.hazard (postureAt motion u) i sort
        = ∫ u in 0..t, ∑ sort, model.gainOf p sort * model.hazard (postureAt motion u) i sort := by
          rw [intervalIntegral.integral_finsetSum fun sort _ => (waits sort).const_mul _]
          simp only [intervalIntegral.integral_const_mul]
      _ ≤ ∫ u in 0..t, C *
            total (model.production (.count p)) (quantitiesAt limits reach motion u) := by
          refine intervalIntegral.integral_mono_on t_mem.1
            sum (part (integrable_production solves sound _ T_nonneg C))
            fun u u_mem => ?_
          have u_mem' : u ∈ Icc 0 T := ⟨u_mem.1, u_mem.2.trans t_mem.2⟩
          have range := inRange_postureAt solves sound inRange u_mem'
          refine (adds _ _ range (bears solves u_mem') ((within u u_mem').of_subset subset)
            i).trans ?_
          rw [C_eq, mul_assoc]
          exact mul_le_mul_of_nonneg_left (fewer _ range.quantities_nonneg) C'_nonneg
      _ = _ := intervalIntegral.integral_const_mul _ _
  | biomass =>
    obtain ⟨C, C_nonneg, bound⟩ := exists_gain_le limits sound K
    refine ⟨C, C_nonneg, fun T reach start motion solves inRange within t t_mem => ?_⟩
    have T_nonneg := t_mem.1.trans t_mem.2
    have := biomass_le solves T_nonneg (integrable_production solves sound _ T_nonneg C)
      (fun u u_mem => bound _ _ (inRange_postureAt solves sound inRange u_mem)
        (bears solves u_mem) (within u u_mem)) t_mem
    rw [intervalIntegral.integral_const_mul] at this
    exact this
  | colony =>
    obtain ⟨C, C_nonneg, bound⟩ := exists_gain_le limits sound K
    obtain ⟨C', C'_nonneg, bound'⟩ := exists_drifting_le limits sound K
    have thin := limits.thinnest_pos
    refine ⟨C / (Real.pi * limits.thinnest ^ 2) + C', by positivity,
      fun T reach start motion solves inRange within t t_mem => ?_⟩
    have T_nonneg := t_mem.1.trans t_mem.2
    have := reach_le (limits := limits) (reach := reach) solves T_nonneg
      (integrable_production solves sound _ T_nonneg C)
      (integrable_production solves sound _ T_nonneg C')
      (fun u u_mem => by
        have range := inRange_postureAt solves sound inRange u_mem
        exact (bound _ _ range (bears solves u_mem) ((within u u_mem).of_subset
          increase_subset)).trans (mul_le_mul_of_nonneg_left
            (total_increase_le range.quantities_nonneg) C_nonneg))
      (solves.flow.mono fun u flowing u_mem => bound' _ _ (motion.instant start.t u)
        (inRange_postureAt solves sound inRange u_mem) (bears solves u_mem) (flowing u_mem)
          (within u u_mem)) t_mem
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      mul_div_right_comm, add_assoc, ← add_mul] at this
    exact this

/-- **What a cell has waited to shed** a particle grows by at most a multiple of what the colony
makes of its biomass. -/
theorem exists_waited_shed_le (limits : model.Limits) (sound : model.isSound)
    (m : Fin model.names.strains) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T reach : ℝ) (start : model.State) (motion : MotionFrom start),
      model.coupled.IsSolution T start motion → InRange limits reach start →
      (∀ t ∈ Icc 0 T, Within (model.production .biomass) (quantitiesAt limits reach motion t) K) →
      ∀ t ∈ Icc 0 T, ∀ i : start.alive,
        (motion.cell t i).waited (.shed m) ≤ (start.cell i).waited (.shed m) +
          C * ∫ u in 0..t,
            total (model.production .biomass) (quantitiesAt limits reach motion u) := by
  obtain ⟨C, C_nonneg, bound⟩ := exists_shedding_le limits sound m K
  refine ⟨C, C_nonneg, fun T reach start motion solves inRange within t t_mem i => ?_⟩
  have T_nonneg := t_mem.1.trans t_mem.2
  have := (solves.waits i (.shed m)).le (integrable_production solves sound _ T_nonneg C)
    (fun u u_mem => bound _ _ (inRange_postureAt solves sound inRange u_mem)
      (bears solves u_mem) (within u u_mem) i) t_mem
  rwa [intervalIntegral.integral_const_mul, solves.cell_start] at this

end Model

end MicroSimulator
