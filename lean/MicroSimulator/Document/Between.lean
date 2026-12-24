module

public import MicroSimulator.Document.Bounds /- exists_piece_le -/
public import MicroSimulator.Document.StillMotion /- isSolution_motionOf, transport_eq -/

/-!
# Between events one thing happens

Two theorems say that a document that passes the check has one answer between events.

* `Model.exists_isSolution`: from every state in range, the colony moves by the laws of the document
  for as long as is asked.
* `Model.posture_eq_of_isSolution`: two such motions are the same.

Neither mentions the events. A motion exists for as long as it would go on if no event came, and an
event ends it where one is due.

The proof reads the document as a `MovingColony`, in which `exists_isCourse` gives a course for as
long as its contents are bounded. That they are is what `Bounds` proves of all solutions of a
document, for any length of time.

A document without signals may have a device without end, where a signal would have no finite
amount. Its colony is then read with a box for its device, in which nothing is.
-/

@[expose] public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator

/-- The weight of a cell that reads nothing. -/
def Weight.none (μ : Measure ℝ³) : Weight μ where
  w _ := 0
  most := 0
  measurable := aestronglyMeasurable_const
  nonneg _ := le_rfl
  le_most _ := le_rfl

namespace Model

open Document

variable {model : Model} {start : model.State} {limits : model.Limits} {reach T : ℝ}
  {motion : MotionFrom start}

/-! ### The device of a document with signals -/

/-- **Signals diffuse in the device of a covered document.** -/
theorem diffuses_device (covered : model.coversDevice) (k : Fin model.names.signals)
    (level : Empty → ℝ) : model.device.Diffuses level := by
  have some_signal : model.names.signals ≠ 0 := fun none => (none ▸ k).elim0
  unfold coversDevice at covered
  unfold device
  cases shape : model.environment.device with
  | substrate => simp [shape, some_signal] at covered
  | layout | dish => simp [shape] at covered
  | chamber walls lattice blocks ports =>
    cases lattice with
    | none => simp [shape, some_signal] at covered
    | some lattice =>
      exact Device.diffuses_box (fun i => lt_add_of_pos_right _ (mul_pos
        (Nat.cast_pos.mpr (lattice.shape i).pos) (Rat.cast_pos.mpr (lattice.spacing i).2)))
        nofun nofun level

/-- The weights of a tent in a bounded device. -/
theorem exists_weight (bounded : Bornology.IsBounded model.device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) (rod : Rod) :
    ∃ weight : Weight model.device.volume, weight.w = (model.tentOf R R_pos).w rod := by
  obtain ⟨W, _, le⟩ := Kernel.exists_tent_le model.device bounded
    model.environment.device.region.nearest model.environment.device.region.nearest_mem R R_pos
    (greatest := R rod) (R_pos rod)
  exact ⟨⟨_, W, ((model.tentOf R R_pos).integrable rod).aestronglyMeasurable.restrict,
    (model.tentOf R R_pos).nonneg rod, le rod le_rfl le_rfl⟩, rfl⟩

/-! ### Solutions and courses, where there are signals -/

section Signals

variable (inRange : InRange limits reach start) (sound : model.isSound)
  [IsFiniteMeasure model.device.volume] {near around : start.alive → Weight model.device.volume}

/-- **What the colony senses** of signals that are not negative is what its cells read. -/
theorem senses_contents (near_eq : ∀ i, (near i).w = model.exchangeKernel.w (start.cell i).rest)
    {c : Fin model.names.signals → Lp ℝ 2 model.device.volume} (c_nonneg : ∀ k, 0 ≤ c k)
    (z : Number start → ℝ) :
    (still inRange sound near around).senses (MovingColony.contents c z) =
      (fun i k => model.exchangeKernel.read (start.cell i).rest (c k), z) := by
  refine Prod.ext (funext fun i => funext fun k => ?_) rfl
  refine ((near i).norm_weigh (toAmount_nonneg.mpr (c_nonneg k))).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toAmount (c k)] with x same
  rw [same, near_eq i]
  rfl

omit [IsFiniteMeasure model.device.volume] in
/-- A cell reads nothing negative of such signals. -/
theorem read_nonneg {f : Lp ℝ 2 model.device.volume} (f_nonneg : 0 ≤ f) (rod : Rod) :
    0 ≤ model.exchangeKernel.read rod f := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [(Lp.coeFn_nonneg _).mpr f_nonneg] with x x_nonneg
  exact mul_nonneg (model.exchangeKernel.nonneg _ x) x_nonneg

variable (near_eq : ∀ i, (near i).w = model.exchangeKernel.w (start.cell i).rest)
  (around_eq : ∀ i, (around i).w = model.coupled.crowdKernel.w (start.cell i).rest)
include near_eq around_eq

/-- **A solution of the document is a course** of its colony. -/
theorem isCourse_isSolution (T_nonneg : 0 ≤ T) (solves : model.coupled.IsSolution T start motion) :
    (still inRange sound near around).IsCourse (fun _ => nofun) model.coupled.D T start.c
      (numbersOf start.cell) motion.c fun t => numbersOf (motion.cell t) := by
  have senses_eq (t) (t_mem : t ∈ Icc 0 T) := senses_contents (around := around) inRange sound
    near_eq (fun k => solves.c_nonneg k t t_mem) (numbersOf (motion.cell t))
  have reads (t) (t_mem : t ∈ Icc 0 T) (i k) :=
    read_nonneg (solves.c_nonneg k t t_mem) (start.cell i).rest
  refine ⟨solves.c_start, congrArg numbersOf solves.cell_start,
    fun t t_mem k => solves.c_nonneg k t t_mem, fun t t_mem j _ => numbersOf_nonneg solves t_mem j,
    fun j => ?_, fun k => ⟨solves.square_integrable k, ?_, fun φ test => ?_⟩⟩
  · refine (numbers_isSolution solves T_nonneg inRange.unpressed (fun _ _ _ _ => rfl)
      reads j).congr T_nonneg fun t t_mem => ?_
    rw [senses_eq t t_mem]
    rfl
  · filter_upwards [solves.c_mem k] with t t_mem inside
    exact t_mem inside
  · refine (solves.transports k φ test).congr_ae T_nonneg (fun _ _ => rfl) ?_
    filter_upwards [solves.flow] with t still t_mem
    have law := transport_eq inRange sound near_eq around_eq
      (senses_isSolution (ρ := fun t i k => model.exchangeKernel.read (start.cell i).rest
        (motion.c t k).fst) solves inRange.unpressed t_mem (fun _ _ => rfl) (reads t t_mem))
      (still t_mem) k test
    rw [← senses_eq t t_mem] at law
    exact law

/-- **A course of the colony makes a solution of the document.** -/
theorem isSolution_isCourse (T_nonneg : 0 ≤ T)
    {p : ℝ → Fin model.names.signals → model.device.SoluteField} {z : ℝ → Number start → ℝ}
    (course : (still inRange sound near around).IsCourse (fun _ => nofun) model.coupled.D T start.c
      (numbersOf start.cell) p z) : model.coupled.IsSolution T start (motionOf p z) := by
  have senses_eq (t) (t_mem : t ∈ Icc 0 T) := senses_contents (around := around) inRange sound
    near_eq (course.c_nonneg t t_mem) (z t)
  have reads (t) (t_mem : t ∈ Icc 0 T) (i k) :=
    read_nonneg (course.c_nonneg t t_mem k) (start.cell i).rest
  refine isSolution_motionOf T_nonneg inRange.unpressed inRange.species_nonneg
    (fun _ _ _ _ => rfl) reads course.z_start
    (fun t t_mem j => course.z_nonneg t t_mem j not_false) (fun j => ?_) course.c_start
    (fun k => (course.signals k).square_integrable) (fun k => (course.signals k).mem)
    (fun k t t_mem => course.c_nonneg t t_mem k) fun k φ test => ?_
  · refine (course.numbers j).congr T_nonneg fun t t_mem => ?_
    rw [senses_eq t t_mem]
    rfl
  · refine ((course.signals k).weak φ test).congr T_nonneg fun t t_mem => ?_
    have law := transport_eq (motion := motionOf p z) inRange sound near_eq around_eq
      (senses_motionOf (ρ := fun t i k => model.exchangeKernel.read (start.cell i).rest
        (p t k).fst) (fun _ _ => rfl) (reads t t_mem)) rfl k test
    rw [← senses_eq t t_mem] at law
    exact law.symm

end Signals

/-! ### Solutions are bounded -/

/-- **One bound for all solutions** from a state in range that last at most the time `T`: of the
amount of each signal, and of each number of the cells. -/
theorem exists_solution_le (sound : model.isSound) (covered : model.coversDevice)
    (inRange : InRange limits reach start) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ motion, model.coupled.IsSolution t start motion →
      (∀ k, ∫ x in model.device.Ω, (motion.c t k).fst x ≤ B) ∧
        ∀ j, numbersOf (motion.cell t) j ≤ B := by
  let draws : Draws := fun _ => (1, fun _ => 0)
  obtain ⟨B, bound⟩ := exists_piece_le (draws := draws) sound covered (fun _ => one_pos) inRange T
  let mass : ℝ := Real.pi * limits.thickest ^ 2
  have mass_nonneg : 0 ≤ mass := by positivity
  refine ⟨max |B| (|B| * (mass * |B|)), (abs_nonneg B).trans (le_max_left _ _),
    fun t t_mem motion solves => ?_⟩
  let stretch : ℕ → model.Stretch := fun _ => ⟨start, t, motion⟩
  have joined : model.coupled.IsJoined draws start 0 stretch :=
    ⟨rfl, fun _ _ => t_mem.1, fun _ _ => solves, fun _ none => absurd none (Nat.not_lt_zero _)⟩
  have census_le (v : model.names.Quantity) : censusAt limits reach motion t v ≤ |B| :=
    (bound 0 stretch joined (by simpa [beginning, stretch] using t_mem.2) 0 le_rfl t
      ⟨t_mem.1, le_rfl⟩ v).trans (le_abs_self B)
  have now : t ∈ Icc 0 t := ⟨t_mem.1, le_rfl⟩
  have L_le (i : start.alive) : (motion.cell t i).rest.L ≤ |B| :=
    ((le_abs_self _).trans (norm_le_pi_norm (fun i => (motion.cell t i).rest.L) i)).trans
      (census_le .length)
  refine ⟨fun k => (census_le (.signal k)).trans (le_max_left _ _), ?_⟩
  rintro ⟨i, _ | q⟩
  · refine le_trans ?_ ((L_le i).trans (le_max_left _ _))
    change (motion.cell t i).rest.l ≤ (motion.cell t i).rest.l + 2 * (motion.cell t i).rest.r
    linarith [(motion.cell t i).rest.r_pos]
  · have q_le : (motion.cell t i).q q ≤ |B| :=
      ((le_abs_self _).trans (norm_le_pi_norm (fun i => (motion.cell t i).q q) i)).trans
        (census_le (.species q))
    have r_le : (motion.cell t i).rest.r ≤ limits.thickest := by
      rw [solves.radius t now i]
      exact (inRange.greatest_radius i).trans (limits.le_thickest _)
    have r_pos := (motion.cell t i).rest.r_pos
    have B_le : (motion.cell t i).rest.B ≤ mass * |B| :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r_pos.le r_le 2) Real.pi_pos.le)
        (L_le i) (motion.cell t i).rest.L_pos.le mass_nonneg
    exact (mul_le_mul q_le B_le (motion.cell t i).rest.B_pos.le (abs_nonneg B)).trans
      (le_max_right _ _)

/-! ### Existence and uniqueness -/

/-- **From every state in range a document has a solution**, for as long as is asked. -/
theorem exists_isSolution (sound : model.isSound) (covered : model.coversDevice)
    (inRange : InRange limits reach start) (T_nonneg : 0 ≤ T) :
    ∃ motion, model.coupled.IsSolution T start motion := by
  obtain ⟨B, B_nonneg, bound⟩ := exists_solution_le sound covered inRange T
  have start_nonneg : 0 ≤ numbersOf start.cell := by
    rintro ⟨i, _ | q⟩
    · exact (start.cell i).rest.l_nonneg
    · exact mul_nonneg (inRange.species_nonneg i q) (start.cell i).rest.B_pos.le
  rcases isEmpty_or_nonempty (Fin model.names.signals) with none | ⟨⟨k₀⟩⟩
  · -- without signals
    let box : Device Empty := .box (fun _ => 0) (fun _ => 1) nofun nofun
    have finite : IsFiniteMeasure box.volume := isFiniteMeasure_boxRegion
    let colony := still inRange sound (fun _ => .none box.volume) fun _ => .none box.volume
    have solution {t : ℝ} (t_nonneg : 0 ≤ t) {p : ℝ → Fin model.names.signals → box.SoluteField}
        {z : ℝ → Number start → ℝ} (course : colony.IsCourse (fun _ => nofun) model.coupled.D t
          isEmptyElim (numbersOf start.cell) p z) :
        model.coupled.IsSolution t start (motionOf (fun _ => isEmptyElim) z) := by
      refine isSolution_motionOf (ρ := fun _ _ => isEmptyElim) t_nonneg inRange.unpressed
        inRange.species_nonneg
        (fun _ _ _ => isEmptyElim) (fun _ _ _ => isEmptyElim) course.z_start
        (fun t t_mem j => course.z_nonneg t t_mem j not_false)
        (fun j => (course.numbers j).congr t_nonneg fun s _ => ?_) isEmptyElim isEmptyElim
        isEmptyElim isEmptyElim isEmptyElim
      exact congrArg (fun reads => changeOf (reads, z s) j) (funext fun _ => funext isEmptyElim)
    obtain ⟨p, z, course⟩ := colony.exists_isCourse (level := fun _ => nofun)
      (D := model.coupled.D) (c₀ := isEmptyElim) (z₀ := numbersOf start.cell) (B := B)
      isEmptyElim isEmptyElim T_nonneg isEmptyElim (fun j _ => start_nonneg j)
      fun t t_mem p z course => by
        have le := (bound t t_mem _ (solution t_mem.1 course)).2
        have z_nonneg : 0 ≤ z t := fun j => course.z_nonneg t ⟨t_mem.1, le_rfl⟩ j not_false
        change ∀ j, numbersOf (cellOf (z t)) j ≤ B at le
        rw [numbersOf_cellOf z_nonneg] at le
        refine max_le ((pi_norm_le_iff_of_nonneg B_nonneg).mpr isEmptyElim)
          ((pi_norm_le_iff_of_nonneg B_nonneg).mpr fun j => ?_)
        exact (Real.norm_of_nonneg (z_nonneg j)).trans_le (le j)
    exact ⟨_, solution T_nonneg course⟩
  · -- with signals
    have bounded := isBounded_device covered k₀
    have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
    choose near near_eq using fun i : start.alive => exists_weight bounded
      (fun rod => 5 / 2 * rod.r) (fun rod => mul_pos (by norm_num) rod.r_pos) (start.cell i).rest
    choose around around_eq using fun i : start.alive => exists_weight bounded
      (fun _ => (model.degradationRadius : ℚ))
      (fun _ => Rat.cast_pos.mpr model.degradationRadius.2) (start.cell i).rest
    obtain ⟨p, z, course⟩ := (still inRange sound near around).exists_isCourse
      (level := fun _ => nofun) (D := model.coupled.D) (c₀ := start.c)
      (z₀ := numbersOf start.cell) (B := B) (fun k => diffuses_device covered k _)
      model.coupled.D_pos T_nonneg inRange.c_nonneg (fun j _ => start_nonneg j)
      fun t t_mem p z course => by
        obtain ⟨c_le, le⟩ := bound t t_mem _
          (isSolution_isCourse inRange sound near_eq around_eq t_mem.1 course)
        have now : t ∈ Icc 0 t := ⟨t_mem.1, le_rfl⟩
        have z_nonneg : 0 ≤ z t := fun j => course.z_nonneg t now j not_false
        change ∀ j, numbersOf (cellOf (z t)) j ≤ B at le
        rw [numbersOf_cellOf z_nonneg] at le
        refine max_le ((pi_norm_le_iff_of_nonneg B_nonneg).mpr fun k => ?_)
          ((pi_norm_le_iff_of_nonneg B_nonneg).mpr fun j => ?_)
        · refine Eq.trans_le ?_ (c_le k)
          change ‖toAmount _ (p t k).fst‖ = _
          rw [norm_toAmount]
          refine integral_congr_ae ?_
          filter_upwards [(Lp.coeFn_nonneg _).mpr (course.c_nonneg t now k)] with x x_nonneg
          exact abs_of_nonneg x_nonneg
        · exact (Real.norm_of_nonneg (z_nonneg j)).trans_le (le j)
    exact ⟨_, isSolution_isCourse inRange sound near_eq around_eq T_nonneg course⟩

/-- **A document has one solution**: two from the same state have the same cells and signals at
every time. -/
theorem eq_of_isSolution (sound : model.isSound) (covered : model.coversDevice)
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
  · let box : Device Empty := .box (fun _ => 0) (fun _ => 1) nofun nofun
    have finite : IsFiniteMeasure box.volume := isFiniteMeasure_boxRegion
    let colony := still inRange sound (fun _ => .none box.volume) fun _ => .none box.volume
    have course {motion : MotionFrom start} (solves : model.coupled.IsSolution T start motion) :
        colony.IsCourse (fun _ => nofun) model.coupled.D T isEmptyElim (numbersOf start.cell)
          (fun _ => isEmptyElim) fun t => numbersOf (motion.cell t) := by
      refine ⟨isEmptyElim, congrArg numbersOf solves.cell_start, fun _ _ => isEmptyElim,
        fun t t_mem j _ => numbersOf_nonneg solves t_mem j, fun j => ?_, isEmptyElim⟩
      refine (numbers_isSolution (ρ := fun _ _ => isEmptyElim) solves T_nonneg inRange.unpressed
        (fun _ _ _ => isEmptyElim) (fun _ _ _ => isEmptyElim) j).congr T_nonneg fun t _ => ?_
      exact congrArg (fun reads => changeOf (reads, numbersOf (motion.cell t)) j)
        (funext fun _ => funext isEmptyElim)
    exact fun t t_mem => ⟨isEmptyElim, ((course solves).unique (course solves') isEmptyElim
      isEmptyElim isEmptyElim T_nonneg t t_mem).2⟩
  · have bounded := isBounded_device covered k₀
    have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
    choose near near_eq using fun i : start.alive => exists_weight bounded
      (fun rod => 5 / 2 * rod.r) (fun rod => mul_pos (by norm_num) rod.r_pos) (start.cell i).rest
    choose around around_eq using fun i : start.alive => exists_weight bounded
      (fun _ => (model.degradationRadius : ℚ))
      (fun _ => Rat.cast_pos.mpr model.degradationRadius.2) (start.cell i).rest
    exact (isCourse_isSolution inRange sound near_eq around_eq T_nonneg solves).unique
      (isCourse_isSolution inRange sound near_eq around_eq T_nonneg solves')
      (fun k => diffuses_device covered k _) model.coupled.D_pos (fun _ => bounded) T_nonneg

/-- **The postures of two solutions are the same**, and with them all that an event depends on. -/
theorem posture_eq_of_isSolution (sound : model.isSound) (covered : model.coversDevice)
    (inRange : InRange limits reach start) (T_nonneg : 0 ≤ T)
    (solves : model.coupled.IsSolution T start motion) {motion' : MotionFrom start}
    (solves' : model.coupled.IsSolution T start motion') {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    postureAt motion t = postureAt motion' t := by
  obtain ⟨cell_same, c_same⟩ :=
    eq_of_isSolution sound covered inRange T_nonneg solves solves' t t_mem
  have rod_same : motion.rod t = motion'.rod t := funext fun i => by
    rw [rod_eq solves inRange.unpressed t_mem i, rod_eq solves' inRange.unpressed t_mem i,
      cell_same]
  have g_same : motion.g t = motion'.g t := funext fun i =>
    (solves.contact t t_mem i).trans (solves'.contact t t_mem i).symm
  unfold postureAt Motion.posture
  rw [cell_same, rod_same, g_same, funext c_same]

end Model

end MicroSimulator
