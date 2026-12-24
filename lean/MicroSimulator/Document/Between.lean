module

public import MicroSimulator.Cells.TentBound /- Kernel.exists_tent_sub_le -/
public import MicroSimulator.Document.Bounds /- exists_piece_le -/
public import MicroSimulator.Document.Courses /- isSolution_motionOf, transport_eq -/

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

/-- **The nearest point of a region** moves no farther than its point. -/
theorem lipschitzWith_nearest (model : Model) :
    LipschitzWith 1 model.environment.device.region.nearest := by
  cases model.environment.device with
  | chamber _ lattice =>
    cases lattice with
    | none => exact .id
    | some => exact lipschitzWith_nearestInBox _ _
  | substrate => exact lipschitzWith_nearestOverFloor
  | _ => exact .id

/-- **The weights of a tent follow its cell**, at all points of a bounded device alike. -/
theorem exists_tentOf_sub_le (bounded : Bornology.IsBounded model.device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) {least greatest : ℝ} (least_pos : 0 < least) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ rod rod' : Rod, least ≤ R rod → R rod ≤ greatest → least ≤ R rod' →
      R rod' ≤ greatest → ∀ x, |(model.tentOf R R_pos).w rod x - (model.tentOf R R_pos).w rod' x| ≤
        K * (dist rod.x rod'.x + |R rod - R rod'|) := by
  obtain ⟨K, K_nonneg, near⟩ := Kernel.exists_tent_sub_le model.device bounded
    model.environment.device.region.nearest model.environment.device.region.nearest_mem R R_pos
    (greatest := greatest) least_pos
  refine ⟨K, K_nonneg, fun rod rod' low high low' high' x =>
    (near rod rod' low high low' high' x).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) K_nonneg
  simpa using model.lipschitzWith_nearest.dist_le_mul rod.x rod'.x

/-- The place of a cell follows its numbers. -/
theorem exists_dist_centerOf_le (i : start.alive) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z z' : Number start → ℝ, dist (centerOf z i) (centerOf z' i) ≤ C * ‖z - z'‖ := by
  have numbers : LipschitzWith 1 fun (z : Number start → ℝ) (j : Fin 3) => z (i, .place j) :=
    .of_dist_le_mul fun z z' => by
      rw [NNReal.coe_one, one_mul]
      exact (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist z z' _
  have whole := (PiLp.lipschitzWith_toLp 2 fun _ : Fin 3 => ℝ).comp numbers
  exact ⟨_, NNReal.coe_nonneg _, fun z z' =>
    (whole.dist_le_mul z z').trans_eq (congrArg _ (dist_eq_norm _ _))⟩

/-- The weights of one tent, for cells that move and keep their radii. -/
private theorem exists_weight (bounded : Bornology.IsBounded model.device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) (keeps : ∀ (z z' : Number start → ℝ) i,
      R (cellOf z i).rest = R (cellOf z' i).rest) (i : start.alive) :
    ∃ weight : (Number start → ℝ) → Weight model.device.volume, Weight.Varies weight ∧
      ∀ z, (weight z).w = (model.tentOf R R_pos).w (cellOf z i).rest := by
  set r := R (cellOf (0 : Number start → ℝ) i).rest
  have r_eq (z : Number start → ℝ) : R (cellOf z i).rest = r := keeps z 0 i
  obtain ⟨W, W_nonneg, le⟩ := Kernel.exists_tent_le model.device bounded
    model.environment.device.region.nearest model.environment.device.region.nearest_mem R R_pos
    (least := r) (greatest := r) (R_pos _)
  obtain ⟨K, K_nonneg, near⟩ := exists_tentOf_sub_le bounded R R_pos (least := r) (greatest := r)
    (R_pos _)
  obtain ⟨C, C_nonneg, moves⟩ := exists_dist_centerOf_le i
  refine ⟨fun z => ⟨_, W,
    ((model.tentOf R R_pos).integrable (cellOf z i).rest).aestronglyMeasurable.restrict,
    (model.tentOf R R_pos).nonneg _, le _ (r_eq z).ge (r_eq z).le⟩,
    ⟨fun _ => ⟨W, W_nonneg, fun _ _ => le_rfl⟩, fun _ => ⟨K * C, by positivity,
      fun z z' _ _ x => ?_⟩⟩, fun _ => rfl⟩
  refine (near _ _ (r_eq z).ge (r_eq z).le (r_eq z').ge (r_eq z').le x).trans ?_
  rw [r_eq z, r_eq z', sub_self, abs_zero, add_zero, mul_assoc]
  exact mul_le_mul_of_nonneg_left (moves z z') K_nonneg

/-- **The cells of a document in a bounded device have their weights.** -/
theorem exists_weights (bounded : Bornology.IsBounded model.device.Ω) (start : model.State) :
    ∃ weights : Weights start model.device.volume, weights.AreTents := by
  choose near near_varies near_eq using exists_weight (start := start) bounded
    (fun rod => 5 / 2 * rod.r) (fun rod => mul_pos (by norm_num) rod.r_pos) fun _ _ _ => rfl
  choose around around_varies around_eq using exists_weight (start := start) bounded
    (fun _ => (model.degradationRadius : ℚ))
    (fun _ => Rat.cast_pos.mpr model.degradationRadius.2) fun _ _ _ => rfl
  exact ⟨⟨fun z i => near i z, fun z i => around i z, near_varies, around_varies⟩,
    fun z i => near_eq i z, fun z i => around_eq i z⟩

/-- The weights of cells that read nothing. -/
def Weights.none (start : model.State) (μ : Measure ℝ³) : Weights start μ where
  near _ _ := .none μ
  around _ _ := .none μ
  near_varies _ := .const _
  around_varies _ := .const _

/-! ### Solutions and courses, where there are signals -/

section Signals

variable (inRange : InRange limits reach start) (sound : model.isSound)
  [IsFiniteMeasure model.device.volume] {weights : Weights start model.device.volume}
  (tents : weights.AreTents)

include tents

/-- **What the colony senses** of signals that are not negative is what its cells read. -/
theorem senses_contents
    {c : Fin model.names.signals → Lp ℝ 2 model.device.volume} (c_nonneg : ∀ k, 0 ≤ c k)
    (z : Number start → ℝ) :
    (moving inRange sound weights).senses (MovingColony.contents c z) =
      (fun i k => model.exchangeKernel.read (cellOf z i).rest (c k), z) := by
  refine Prod.ext (funext fun i => funext fun k => ?_) rfl
  refine ((weights.near z i).norm_weigh (toAmount_nonneg.mpr (c_nonneg k))).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toAmount (c k)] with x same
  rw [same, tents.near_eq z i]
  rfl

omit [IsFiniteMeasure model.device.volume] tents in
/-- A cell reads nothing negative of such signals. -/
theorem read_nonneg {f : Lp ℝ 2 model.device.volume} (f_nonneg : 0 ≤ f) (rod : Rod) :
    0 ≤ model.exchangeKernel.read rod f := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [(Lp.coeFn_nonneg _).mpr f_nonneg] with x x_nonneg
  exact mul_nonneg (model.exchangeKernel.nonneg _ x) x_nonneg

/-- **A solution of the document is a course** of its colony. -/
theorem isCourse_isSolution (T_nonneg : 0 ≤ T) (solves : model.coupled.IsSolution T start motion) :
    (moving inRange sound weights).IsCourse (fun _ => nofun) model.coupled.D T start.c
      (numbersOf start.cell) motion.c fun t => numbersOf (motion.cell t) := by
  have senses_eq (t) (t_mem : t ∈ Icc 0 T) := senses_contents inRange sound tents
    (fun k => solves.c_nonneg k t t_mem) (numbersOf (motion.cell t))
  have reads (t) (t_mem : t ∈ Icc 0 T) (i k) :=
    read_nonneg (solves.c_nonneg k t t_mem) (motion.cell t i).rest
  have cells (t) (t_mem : t ∈ Icc 0 T) (i) :=
    (congrFun (cell_eq solves inRange.unpressed t_mem) i).symm
  refine ⟨solves.c_start, congrArg numbersOf solves.cell_start,
    fun t t_mem k => solves.c_nonneg k t t_mem, fun t t_mem j =>
    (isOfCells_isSolution solves inRange.unpressed t_mem).nonneg j, fun j => ?_,
    fun k => ⟨solves.square_integrable k, ?_, fun φ test => ?_⟩⟩
  · refine (numbers_isSolution solves inRange.unpressed T_nonneg (fun _ _ _ _ => rfl)
      reads j).congr T_nonneg fun t t_mem => ?_
    rw [senses_eq t t_mem]
    simp only [cells t t_mem]
    rfl
  · filter_upwards [solves.c_mem k] with t t_mem inside
    exact t_mem inside
  · refine (solves.transports k φ test).congr_ae T_nonneg (fun _ _ => rfl) ?_
    filter_upwards [solves.flow] with t still t_mem
    have law := transport_eq inRange sound tents
      (senses_isSolution (ρ := fun t i k => model.exchangeKernel.read (motion.cell t i).rest
        (motion.c t k).fst) solves inRange.unpressed t_mem (fun _ _ => rfl) (reads t t_mem))
      (still t_mem) k test
    have same := senses_eq t t_mem
    simp only [cells t t_mem] at same
    rw [← same] at law
    exact law

/-- **A course of the colony makes a solution of the document.** -/
theorem isSolution_isCourse (T_nonneg : 0 ≤ T)
    {p : ℝ → Fin model.names.signals → model.device.SoluteField} {z : ℝ → Number start → ℝ}
    (course : (moving inRange sound weights).IsCourse (fun _ => nofun) model.coupled.D T start.c
      (numbersOf start.cell) p z) :
    (∀ t ∈ Icc 0 T, IsOfCells (z t)) ∧ model.coupled.IsSolution T start (motionOf p z) := by
  let ρ (t : ℝ) (i : start.alive) (k : Fin model.names.signals) : ℝ :=
    model.exchangeKernel.read (cellOf (z t) i).rest (p t k).fst
  have senses_eq (t) (t_mem : t ∈ Icc 0 T) := senses_contents inRange sound tents
    (course.c_nonneg t t_mem) (z t)
  have reads (t) (t_mem : t ∈ Icc 0 T) (i k) : 0 ≤ ρ t i k :=
    read_nonneg (course.c_nonneg t t_mem k) _
  have numbers (j) : Integrates T (fun t => z t j) fun t => changeOf (ρ t, z t) j := by
    refine (course.numbers j).congr T_nonneg fun t t_mem => ?_
    rw [senses_eq t t_mem]
    rfl
  have ofCells (t) (t_mem : t ∈ Icc 0 T) : IsOfCells (z t) := isOfCells_of_integrates
    (s := fun t => (ρ t, z t)) inRange sound T_nonneg numbers course.z_start course.z_nonneg t_mem
  refine ⟨ofCells, ?_⟩
  refine isSolution_motionOf T_nonneg inRange.orderly.pressed inRange.unpressed
    inRange.species_nonneg (fun _ _ _ _ => rfl) reads course.z_start ofCells numbers course.c_start
    (fun k => (course.signals k).square_integrable) (fun k => (course.signals k).mem)
    (fun k t t_mem => course.c_nonneg t t_mem k) fun k φ test => ?_
  refine ((course.signals k).weak φ test).congr T_nonneg fun t t_mem => ?_
  have law := transport_eq (motion := motionOf p z) inRange sound tents
    (senses_motionOf (ofCells t t_mem).unit (fun _ _ => rfl) (reads t t_mem)) rfl k test
  rw [← senses_eq t t_mem] at law
  exact law.symm

end Signals

/-! ### Solutions are bounded -/

/-- **One bound for all solutions** from a state in range that last at most the time `T`: of the
amount of each signal, and of the size of each number of the cells. -/
theorem exists_solution_le (sound : model.isSound) (covered : model.coversDevice)
    (inRange : InRange limits reach start) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ motion, model.coupled.IsSolution t start motion →
      (∀ k, ∫ x in model.device.Ω, (motion.c t k).fst x ≤ B) ∧
        ∀ j, |numbersOf (motion.cell t) j| ≤ B := by
  let draws : Draws := fun _ => (1, fun _ => 0)
  obtain ⟨B, bound⟩ := exists_piece_le (draws := draws) sound covered (fun _ => one_pos) inRange T
  let mass : ℝ := Real.pi * limits.thickest ^ 2
  have mass_nonneg : 0 ≤ mass := by positivity
  refine ⟨max (max 1 |B|) (|B| * (mass * |B|)),
    zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _)), fun t t_mem motion solves => ?_⟩
  have B_le : |B| ≤ max (max 1 |B|) (|B| * (mass * |B|)) :=
    (le_max_right _ _).trans (le_max_left _ _)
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
  have l_le (i : start.alive) : (motion.cell t i).rest.l ≤ |B| := by
    refine le_trans ?_ (L_le i)
    change (motion.cell t i).rest.l ≤ (motion.cell t i).rest.l + 2 * (motion.cell t i).rest.r
    linarith [(motion.cell t i).rest.r_pos]
  refine ⟨fun k => (census_le (.signal k)).trans B_le, ?_⟩
  rintro ⟨i, j | j | _ | _ | q⟩
  · refine le_trans ?_ ((census_le .colony).trans B_le)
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
        (census_le (.species q))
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

/-! ### Existence and uniqueness -/

/-- **From every state in range a document has a solution**, for as long as is asked. -/
theorem exists_isSolution (sound : model.isSound) (covered : model.coversDevice)
    (inRange : InRange limits reach start) (T_nonneg : 0 ≤ T) :
    ∃ motion, model.coupled.IsSolution T start motion := by
  obtain ⟨B, B_nonneg, bound⟩ := exists_solution_le sound covered inRange T
  have start_nonneg := (isOfCells_numbersOf (start := start) inRange.orderly.pressed
    inRange.unpressed inRange.species_nonneg).nonneg
  rcases isEmpty_or_nonempty (Fin model.names.signals) with none | ⟨⟨k₀⟩⟩
  · -- without signals
    let box : Device Empty := .box (fun _ => 0) (fun _ => 1) nofun nofun
    have finite : IsFiniteMeasure box.volume := isFiniteMeasure_boxRegion
    let colony := moving inRange sound (.none start box.volume)
    have solution {t : ℝ} (t_nonneg : 0 ≤ t) {p : ℝ → Fin model.names.signals → box.SoluteField}
        {z : ℝ → Number start → ℝ} (course : colony.IsCourse (fun _ => nofun) model.coupled.D t
          isEmptyElim (numbersOf start.cell) p z) :
        IsOfCells (z t) ∧ model.coupled.IsSolution t start (motionOf (fun _ => isEmptyElim) z) := by
      have numbers (j) : Integrates t (fun t => z t j) fun t => changeOf (0, z t) j :=
        (course.numbers j).congr t_nonneg fun s _ =>
          congrArg (fun reads => changeOf (reads, z s) j) (funext fun _ => funext isEmptyElim)
      have ofCells (u) (u_mem : u ∈ Icc 0 t) : IsOfCells (z u) := isOfCells_of_integrates
        (s := fun t => (0, z t)) inRange sound t_nonneg numbers course.z_start course.z_nonneg u_mem
      exact ⟨ofCells t ⟨t_nonneg, le_rfl⟩, isSolution_motionOf t_nonneg inRange.orderly.pressed
        inRange.unpressed inRange.species_nonneg (fun _ _ _ => isEmptyElim)
        (fun _ _ _ => isEmptyElim) course.z_start ofCells numbers isEmptyElim isEmptyElim
        isEmptyElim isEmptyElim isEmptyElim⟩
    obtain ⟨p, z, course⟩ := colony.exists_isCourse (level := fun _ => nofun)
      (D := model.coupled.D) (c₀ := isEmptyElim) (z₀ := numbersOf start.cell) (B := B)
      isEmptyElim isEmptyElim T_nonneg isEmptyElim start_nonneg
      fun t t_mem p z course => by
        obtain ⟨ofCells, solves⟩ := solution t_mem.1 course
        have le := (bound t t_mem _ solves).2
        change ∀ j, |numbersOf (cellOf (z t)) j| ≤ B at le
        rw [numbersOf_cellOf ofCells] at le
        exact max_le ((pi_norm_le_iff_of_nonneg B_nonneg).mpr isEmptyElim)
          ((pi_norm_le_iff_of_nonneg B_nonneg).mpr le)
    exact ⟨_, (solution T_nonneg course).2⟩
  · -- with signals
    have bounded := isBounded_device covered k₀
    have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
    obtain ⟨weights, tents⟩ := exists_weights bounded start
    obtain ⟨p, z, course⟩ := (moving inRange sound weights).exists_isCourse
      (level := fun _ => nofun) (D := model.coupled.D) (c₀ := start.c)
      (z₀ := numbersOf start.cell) (B := B) (fun k => diffuses_device covered k _)
      model.coupled.D_pos T_nonneg inRange.c_nonneg start_nonneg
      fun t t_mem p z course => by
        obtain ⟨ofCells, solves⟩ := isSolution_isCourse inRange sound tents t_mem.1 course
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
    exact ⟨_, (isSolution_isCourse inRange sound tents T_nonneg course).2⟩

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
    let colony := moving inRange sound (.none start box.volume)
    have course {motion : MotionFrom start} (solves : model.coupled.IsSolution T start motion) :
        colony.IsCourse (fun _ => nofun) model.coupled.D T isEmptyElim (numbersOf start.cell)
          (fun _ => isEmptyElim) fun t => numbersOf (motion.cell t) := by
      refine ⟨isEmptyElim, congrArg numbersOf solves.cell_start, fun _ _ => isEmptyElim,
        fun t t_mem j => (isOfCells_isSolution solves inRange.unpressed t_mem).nonneg j,
        fun j => ?_, isEmptyElim⟩
      refine (numbers_isSolution (ρ := fun _ _ => isEmptyElim) solves inRange.unpressed T_nonneg
        (fun _ _ _ => isEmptyElim) (fun _ _ _ => isEmptyElim) j).congr T_nonneg fun t _ => ?_
      exact congrArg (fun reads => changeOf (reads, numbersOf (motion.cell t)) j)
        (funext fun _ => funext isEmptyElim)
    exact fun t t_mem => ⟨isEmptyElim, ((course solves).unique (course solves') isEmptyElim
      isEmptyElim isEmptyElim T_nonneg t t_mem).2⟩
  · have bounded := isBounded_device covered k₀
    have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
    obtain ⟨weights, tents⟩ := exists_weights bounded start
    exact (isCourse_isSolution inRange sound tents T_nonneg solves).unique
      (isCourse_isSolution inRange sound tents T_nonneg solves')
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
    rw [solves.rod_eq_pressed t_mem i, solves'.rod_eq_pressed t_mem i, cell_same]
  have g_same : motion.g t = motion'.g t := funext fun i => by
    refine ((bears solves t_mem).forces_eq i).trans (Eq.trans ?_
      ((bears solves' t_mem).forces_eq i).symm)
    exact congrArg (fun rod : start.alive → Rod => model.contacts.on (fun j => (rod j).place) i)
      rod_same
  unfold postureAt Motion.posture
  rw [cell_same, rod_same, g_same, funext c_same]

end Model

end MicroSimulator
