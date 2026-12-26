module

public import MicroSimulator.WellPosedness.Boundedness.Bounds /- exists_piece_le -/
public import MicroSimulator.WellPosedness.Equations.Signals /- isSolution_isCourse -/

/-!
# Between events one thing happens

Two theorems say that a document that passes the check has one answer between events.

* `Model.exists_isSolution`: from every state in range, the colony moves by the laws of the document
  for as long as is asked.
* `Model.posture_eq_of_isSolution`: two such motions are the same.

Neither mentions the events. A motion exists for as long as it would go on if no event came, and an
event ends it where one is due.

The proof reads the document as a `MovingColony`, in which `exists_isAnsweredFrom` gives a course
for as long as its contents are bounded. That they are is what `Bounds` proves of all solutions of a
document, for any length of time.

A document without signals may have a device without end, where a signal would have no finite
amount. Its colony is then read with a box for its device, in which nothing is.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

namespace Model

open Document

variable {model : Model} {start : model.State} {limits : model.Limits} {reach T : ℝ}
  {motion : MotionFrom start}

/-! ### Solutions are bounded -/

/-- **One bound for all solutions** from a state in range that last at most the time `T`: of the
amount of each signal, and of the size of each number of the cells. -/
theorem exists_solution_le (sound : model.isSound) (covered : model.isCovered)
    (inRange : InRange limits reach start) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ motion, model.coupled.IsSolution t start motion →
      (∀ k, ∫ x, (motion.c t k).fst x ∂model.device.volume ≤ B) ∧
        ∀ j, |numbersOf (motion.cell t) j| ≤ B := by
  have probability : IsProbabilityMeasure (Draws.law (η := model.names.Chance)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ => Draws.lawOfOne))
  obtain ⟨draws, endless⟩ := (Draws.ae_isEndless (η := model.names.Chance)).exists
  obtain ⟨B, bound⟩ := exists_piece_le sound covered endless inRange T
  obtain ⟨Λ, Λ_nonneg, slow⟩ := exists_hazard_le limits sound |B|
  let mass : ℝ := Real.pi * limits.thickest ^ 2
  have mass_nonneg : 0 ≤ mass := by positivity
  let most : ℝ := ∑ i, ∑ sort, |(start.cell i).waited sort| + Λ * T
  refine ⟨max (max (max 1 |B|) (|B| * (mass * |B|))) most,
    zero_le_one.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun t t_mem motion solves => ?_⟩
  suffices parts : (∀ k, ∫ x, (motion.c t k).fst x ∂model.device.volume ≤
      max (max 1 |B|) (|B| * (mass * |B|))) ∧ ∀ j : Number start, (∀ sort, j.2 ≠ .waited sort) →
        |numbersOf (motion.cell t) j| ≤ max (max 1 |B|) (|B| * (mass * |B|)) by
    refine ⟨fun k => (parts.1 k).trans (le_max_left _ _), fun ⟨i, number⟩ => ?_⟩
    by_cases waits : ∃ sort, number = .waited sort
    · obtain ⟨sort, rfl⟩ := waits
      refine le_trans ?_ (le_max_right _ _)
      let stretch : ℕ → model.Stretch := fun _ => ⟨start, t, motion⟩
      have joined : model.coupled.IsJoined draws start 0 stretch :=
        ⟨rfl, fun _ _ => t_mem.1, fun _ _ => solves, fun _ none => absurd none (Nat.not_lt_zero _)⟩
      have law := solves.waits i sort
      have last : t ∈ Icc 0 t := ⟨t_mem.1, le_rfl⟩
      have rate (u) (u_mem : u ∈ Icc 0 t) :
          model.hazard (motion.posture start.t u) i sort ≤ Λ :=
        slow _ _ (inRange_postureAt solves sound inRange u_mem) (bears solves u_mem) (fun v =>
          (bound 0 stretch joined (by simpa [beginning, stretch] using t_mem.2) 0 le_rfl u
            u_mem v).trans (le_abs_self B)) i sort
      have more : ∫ u in 0..t, model.hazard (motion.posture start.t u) i sort ≤ Λ * t := by
        have := intervalIntegral.integral_mono_on t_mem.1 (law.integrable_of_mem last)
          (intervalIntegrable_const (c := Λ)) rate
        refine this.trans_eq ?_
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      have nonneg : 0 ≤ ∫ u in 0..t, model.hazard (motion.posture start.t u) i sort :=
        intervalIntegral.integral_nonneg t_mem.1 fun _ _ => model.hazard_nonneg _ _ _
      have waited_eq : (motion.cell t i).waited sort = (start.cell i).waited sort +
          ∫ u in 0..t, model.hazard (motion.posture start.t u) i sort := by
        have := law.eq t last
        rwa [solves.cell_start] at this
      have one := (Finset.single_le_sum (f := fun sort => |(start.cell i).waited sort|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ sort)).trans
          (Finset.single_le_sum (f := fun i => ∑ sort, |(start.cell i).waited sort|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      have longer := mul_le_mul_of_nonneg_left t_mem.2 Λ_nonneg
      change |(motion.cell t i).waited sort| ≤ most
      rw [waited_eq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg nonneg]
      exact add_le_add one (more.trans longer)
    · exact (parts.2 _ (not_exists.mp waits)).trans (le_max_left _ _)
  have B_le : |B| ≤ max (max 1 |B|) (|B| * (mass * |B|)) :=
    (le_max_right _ _).trans (le_max_left _ _)
  let stretch : ℕ → model.Stretch := fun _ => ⟨start, t, motion⟩
  have joined : model.coupled.IsJoined draws start 0 stretch :=
    ⟨rfl, fun _ _ => t_mem.1, fun _ _ => solves, fun _ none => absurd none (Nat.not_lt_zero _)⟩
  have quantity_le (v : model.names.Quantity) : quantitiesAt limits reach motion t v ≤ |B| :=
    (bound 0 stretch joined (by simpa [beginning, stretch] using t_mem.2) 0 le_rfl t
      ⟨t_mem.1, le_rfl⟩ v).trans (le_abs_self B)
  have now : t ∈ Icc 0 t := ⟨t_mem.1, le_rfl⟩
  have L_le (i : start.alive) : (motion.cell t i).rest.L ≤ |B| :=
    ((le_abs_self _).trans (norm_le_pi_norm (fun i => (motion.cell t i).rest.L) i)).trans
      (quantity_le .length)
  have l_le (i : start.alive) : (motion.cell t i).rest.l ≤ |B| := by
    refine le_trans ?_ (L_le i)
    change (motion.cell t i).rest.l ≤ (motion.cell t i).rest.l + 2 * (motion.cell t i).rest.r
    linarith [(motion.cell t i).rest.r_pos]
  refine ⟨fun k => ?_, ?_⟩
  · have finite : IsFiniteMeasure model.device.volume :=
      ⟨by simpa using (isBounded_device sound k).measure_lt_top⟩
    exact (Device.integral_le_above _ _).trans ((quantity_le (.signal k)).trans B_le)
  rintro ⟨i, j | j | _ | _ | q | _⟩ moves
  · refine le_trans ?_ ((quantity_le .colony).trans B_le)
    have place := (inRange_postureAt solves sound inRange now).place_le i
    have longest := limits.longest_nonneg
    have L_pos := (motion.cell t i).rest.L_pos
    change ‖(motion.cell t i).rest.x‖ + (motion.cell t i).rest.L + _ ≤ _ at place
    have coordinate : |(motion.cell t i).rest.x j| ≤ ‖(motion.cell t i).rest.x‖ :=
      PiLp.norm_apply_le (motion.cell t i).rest.x j
    change |(motion.cell t i).rest.x j| ≤ reachAt limits reach motion t
    linarith
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
    exact (PiLp.norm_apply_le (motion.cell t i).rest.p j).trans_eq (motion.cell t i).rest.unit_p
  · refine (abs_of_nonneg (motion.cell t i).pressed.l_nonneg).trans_le ?_
    exact ((solves.isPressed now i).l_le.trans (l_le i)).trans B_le
  · refine (abs_of_nonneg (solves.isPressed now i).1).trans_le ?_
    exact ((solves.isPressed now i).2.trans (l_le i)).trans B_le
  · have q_le : (motion.cell t i).q q ≤ |B| :=
      ((le_abs_self _).trans (norm_le_pi_norm (fun i => (motion.cell t i).q q) i)).trans
        (quantity_le (.species q))
    have r_le : (motion.cell t i).rest.r ≤ limits.thickest := by
      rw [solves.radius t now i]
      exact (inRange.greatest_radius i).trans (limits.le_thickest _)
    have r_pos := (motion.cell t i).rest.r_pos
    have mass_le : (motion.cell t i).rest.B ≤ mass * |B| :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r_pos.le r_le 2) Real.pi_pos.le)
        (L_le i) (motion.cell t i).rest.L_pos.le mass_nonneg
    refine (abs_of_nonneg (mul_nonneg (solves.species_nonneg t now i q)
      (motion.cell t i).rest.B_pos.le)).trans_le ?_
    exact (mul_le_mul q_le mass_le (motion.cell t i).rest.B_pos.le (abs_nonneg B)).trans
      (le_max_right _ _)
  · exact absurd rfl (moves _)

/-! ### Where there are no signals -/

/-- **A box in which nothing is**, for the cells of a document without signals. -/
noncomputable def emptyBox : Device ℕ :=
  .box (fun _ => 0) (fun _ => 1) (fun _ => ∅) fun _ => empty_subset _

instance : IsFiniteMeasure emptyBox.volume :=
  emptyBox.isFiniteMeasure_volume (isBounded_boxRegion _ _)

/-- Nothing flows through it, whatever the cells sense. -/
noncomputable abbrev noStream (_ : ℝ) (_ : Sensed start) : emptyBox.Flow := 0

/-- That is a rate which stays the same. -/
theorem isTimedRate_noStream : IsTimedRate (noStream (start := start)) :=
  .of_locallyLipschitz (.const 0)

/-- **The cells of a document without signals, in the empty box.** -/
noncomputable abbrev alone (inRange : InRange limits reach start) (sound : model.isSound) :=
  moving sound inRange (.none start emptyBox.volume)

section Alone

variable [none : IsEmpty (Fin model.names.signals)] (inRange : InRange limits reach start)
  (sound : model.isSound)

/-- A course of the cells alone makes a solution. -/
theorem isSolution_alone (T_nonneg : 0 ≤ T)
    {p : ℝ → Fin model.names.signals → emptyBox.SoluteField} {z : ℝ → Number start → ℝ}
    (course : (alone inRange sound).IsAnsweredFrom (fun _ _ _ _ => 0) (fun _ _ => 0) noStream
      start.t T
      isEmptyElim (numbersOf start.cell) p z) :
    IsOfCells (z T) ∧ model.coupled.IsSolution T start (motionOf (fun _ => isEmptyElim) z) := by
  have numbers (j) : Integrates T (fun t => z t j) fun t =>
      changeAt (start.t + t) (sensedOf (fun _ => isEmptyElim) z t) j :=
    (course.numbers j).congr T_nonneg fun s _ =>
      congrArg (fun reads => changeAt (start.t + s) (reads, z s) j)
        (funext fun _ => funext isEmptyElim)
  have continuous : ContinuousOn (sensedOf (fun _ => isEmptyElim) z) (Icc 0 T) :=
    ((continuousOn_const (c := fun _ => isEmptyElim)).prodMk (continuousOn_pi.mpr fun j =>
      (course.numbers j).continuousOn T_nonneg)).congr fun t _ =>
        Prod.ext (funext fun _ => funext isEmptyElim) rfl
  have ofCells (u) (u_mem : u ∈ Icc 0 T) : IsOfCells (z u) := isOfCells_of_integrates
    (s := sensedOf (fun _ => isEmptyElim) z) inRange sound
      (exists_feltOf_le sound inRange continuous start.t).choose_spec T_nonneg numbers
        course.z_start course.z_nonneg u_mem
  exact ⟨ofCells T ⟨T_nonneg, le_rfl⟩, isSolution_motionOf T_nonneg inRange.orderly.pressed
    inRange.unpressed inRange.species_nonneg (fun _ _ _ => isEmptyElim) course.z_start
    ofCells numbers isEmptyElim isEmptyElim isEmptyElim isEmptyElim isEmptyElim isEmptyElim
      isEmptyElim⟩

/-- A solution is a course of the cells alone. -/
theorem isCourse_alone (T_nonneg : 0 ≤ T) (solves : model.coupled.IsSolution T start motion) :
    (alone inRange sound).IsAnsweredFrom (fun _ _ _ _ => 0) (fun _ _ => 0) noStream start.t T
      isEmptyElim (numbersOf start.cell) (fun _ => isEmptyElim)
        fun t => numbersOf (motion.cell t) := by
  refine ⟨isEmptyElim, congrArg numbersOf solves.cell_start, fun _ _ => isEmptyElim,
    fun t t_mem j => (isOfCells_isSolution solves inRange.unpressed t_mem).nonneg j,
    fun j => ?_, isEmptyElim⟩
  refine (numbers_isSolution (ρ := fun _ _ => isEmptyElim) solves inRange.unpressed T_nonneg
    (fun _ _ _ => isEmptyElim) (fun _ _ _ => isEmptyElim) j).congr T_nonneg fun t _ => ?_
  exact congrArg (fun reads =>
    changeAt (start.t + t) (reads, numbersOf (motion.cell t)) j)
      (funext fun _ => funext isEmptyElim)

end Alone

/-! ### Existence and uniqueness -/

/-- **From every state in range a document has a solution**, for as long as is asked. -/
theorem exists_isSolution (sound : model.isSound) (covered : model.isCovered)
    (inRange : InRange limits reach start) (T_nonneg : 0 ≤ T) :
    ∃ motion, model.coupled.IsSolution T start motion := by
  obtain ⟨B, B_nonneg, bound⟩ := exists_solution_le sound covered inRange T
  have start_nonneg := (isOfCells_numbersOf (start := start) inRange.orderly.pressed
    inRange.unpressed inRange.species_nonneg).nonneg
  rcases isEmpty_or_nonempty (Fin model.names.signals) with none | ⟨⟨k₀⟩⟩
  · -- without signals
    obtain ⟨p, z, course⟩ := (alone inRange sound).exists_isAnsweredFrom
      (ports := fun _ _ _ _ => 0) (slowed := fun _ _ => 0) (α := 1) (β := 1) (flow := noStream)
      (c₀ := isEmptyElim) (z₀ := numbersOf start.cell) (B := B) start.t isEmptyElim T_nonneg
      isTimedRate_noStream (fun _ _ => Device.supplies_of_alone rfl _) isEmptyElim isEmptyElim
      start_nonneg
      (fun _ _ => (integral_zero _ _).trans_le zero_le_one)
      fun t t_mem p z course => by
        obtain ⟨ofCells, solves⟩ := isSolution_alone inRange sound t_mem.1 course
        have le := (bound t t_mem _ solves).2
        change ∀ j, |numbersOf (cellOf (z t)) j| ≤ B at le
        rw [numbersOf_cellOf ofCells] at le
        exact max_le ((pi_norm_le_iff_of_nonneg B_nonneg).mpr isEmptyElim)
          ((pi_norm_le_iff_of_nonneg B_nonneg).mpr le)
    exact ⟨_, (isSolution_alone inRange sound T_nonneg course).2⟩
  · -- with signals
    have bounded := isBounded_device sound k₀
    have finite : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
    obtain ⟨weights, tents⟩ := exists_weights bounded start
    obtain ⟨α, β, diffuses⟩ := model.exists_diffusesAmong bounded
    obtain ⟨p, z, course⟩ := (moving sound inRange weights).exists_isAnsweredFrom
      (ports := portsOf start) (slowed := slowedOf start)
      (flow := fun t s => flowOf s (model.settings t))
      (c₀ := start.c) (z₀ := numbersOf start.cell) (B := B) start.t
      (fun k => carries_of_isSound sound inRange bounded (diffuses inRange k)) T_nonneg
      (isTimedRate_flowOf sound inRange)
      (fun t s => supplies_flowOf sound covered bounded s t) inRange.c_nonneg
      inRange.c_bounded start_nonneg tents.integral_near_le
      fun t t_mem p z course => by
        obtain ⟨ofCells, solves⟩ :=
          isSolution_isCourse inRange sound tents covered bounded t_mem.1 course
        obtain ⟨c_le, le⟩ := bound t t_mem _ solves
        have now : t ∈ Icc 0 t := ⟨t_mem.1, le_rfl⟩
        change ∀ j, |numbersOf (cellOf (z t)) j| ≤ B at le
        rw [numbersOf_cellOf (ofCells t now)] at le
        refine max_le ((pi_norm_le_iff_of_nonneg B_nonneg).mpr fun k => ?_)
          ((pi_norm_le_iff_of_nonneg B_nonneg).mpr le)
        · refine Eq.trans_le ?_ (c_le k)
          change ‖toAmount _ (p t k).fst‖ = _
          rw [norm_toAmount]
          refine integral_congr_ae ?_
          filter_upwards [(Lp.coeFn_nonneg _).mpr (course.c_nonneg t now k)] with x x_nonneg
          exact abs_of_nonneg x_nonneg
    exact ⟨_, (isSolution_isCourse inRange sound tents covered bounded T_nonneg course).2⟩

/-- **A document has one solution**: two from the same state have the same cells and signals at
every time. -/
theorem eq_of_isSolution (sound : model.isSound) (covered : model.isCovered)
    (inRange : InRange limits reach start) (T_nonneg : 0 ≤ T)
    (solves : model.coupled.IsSolution T start motion) {motion' : MotionFrom start}
    (solves' : model.coupled.IsSolution T start motion') :
    ∀ t ∈ Icc 0 T, motion.cell t = motion'.cell t ∧
      ∀ k, (motion.c t k).fst = (motion'.c t k).fst := by
  suffices same : ∀ t ∈ Icc 0 T, (∀ k, (motion.c t k).fst = (motion'.c t k).fst) ∧
      numbersOf (motion.cell t) = numbersOf (motion'.cell t) from fun t t_mem =>
    ⟨by rw [cell_eq solves inRange.unpressed t_mem, cell_eq solves' inRange.unpressed t_mem,
      (same t t_mem).2], (same t t_mem).1⟩
  rcases isEmpty_or_nonempty (Fin model.names.signals) with none | ⟨⟨k₀⟩⟩
  · exact fun t t_mem => ⟨isEmptyElim,
      ((isCourse_alone inRange sound T_nonneg solves).unique_answered
      (isCourse_alone inRange sound T_nonneg solves') (α := 1) (β := 1) isEmptyElim
        isTimedRate_noStream T_nonneg
        t t_mem).2⟩
  · have bounded := isBounded_device sound k₀
    have finite : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
    obtain ⟨weights, tents⟩ := exists_weights bounded start
    obtain ⟨α, β, diffuses⟩ := model.exists_diffusesAmong bounded
    have course {motion : MotionFrom start} (solves : model.coupled.IsSolution T start motion) :=
      isCourse_isSolution inRange sound tents covered bounded T_nonneg solves
    exact (course solves).unique_answered (course solves')
      (fun k => carries_of_isSound sound inRange bounded (diffuses inRange k))
      (isTimedRate_flowOf sound inRange) T_nonneg

/-- **The postures of two solutions are the same**, and with them all that an event depends on. -/
theorem posture_eq_of_isSolution (sound : model.isSound) (covered : model.isCovered)
    (inRange : InRange limits reach start) (T_nonneg : 0 ≤ T)
    (solves : model.coupled.IsSolution T start motion) {motion' : MotionFrom start}
    (solves' : model.coupled.IsSolution T start motion') {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    postureAt motion t = postureAt motion' t := by
  obtain ⟨cell_same, c_same⟩ :=
    eq_of_isSolution sound covered inRange T_nonneg solves solves' t t_mem
  have rod_same : motion.rod t = motion'.rod t := funext fun i => by
    rw [solves.rod_eq_pressed t_mem i, solves'.rod_eq_pressed t_mem i, cell_same]
  have g_same : motion.g t = motion'.g t := funext fun i => by
    refine ((bears solves t_mem).forces_eq i).trans (Eq.trans ?_
      ((bears solves' t_mem).forces_eq i).symm)
    exact congrArg₂ (fun (cell : start.alive → model.names.Cell) (rod : start.alive → Rod) =>
      model.pushing (fun j => (cell j).mark) rod i) cell_same rod_same
  unfold postureAt Motion.posture
  rw [cell_same, rod_same, g_same, funext c_same]

end Model

end MicroSimulator
