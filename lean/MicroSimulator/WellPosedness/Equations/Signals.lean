module

public import MicroSimulator.Cells.TentBound /- Kernel.exists_tent_sub_le -/
public import MicroSimulator.Coupling.Colony.NearCourse /- IsCourseFrom -/
public import MicroSimulator.WellPosedness.Equations.Courses /- isSolution_motionOf, transport_eq -/

/-!
# Solutions of a document with signals are courses

The cells of a document read its signals, and fill the space around them, by the weights of two
tents. In a bounded device these weights follow the cells with no jump, `Model.exists_weights`, so
the cells and the signals are a `MovingColony`. A solution of the document is a course of it,
`Model.isCourse_isSolution`, and a course is a solution, `Model.isSolution_isCourse`.

The current of a document and the levels of its ports follow the clock, so a course counts its time
from that at which the solution starts.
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

/-! ### The weights of the cells -/

/-- **The nearest point of a region** moves no farther than its point. -/
theorem lipschitzWith_nearest (model : Model) :
    LipschitzWith 1 model.environment.device.region.nearest := by
  cases model.environment.device with
  | chamber _ lattice =>
    cases lattice with
    | none => exact .id
    | some => exact lipschitzWith_nearestInBox _ _
  | substrate => exact lipschitzWith_nearestOverFloor
  | dish radius => exact lipschitzWith_nearestInDish (Rat.cast_pos.mpr radius.2).le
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
    (moving sound inRange weights).senses (MovingColony.contents c z) =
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

omit [IsFiniteMeasure model.device.volume] tents in
/-- The fluid of a solution is the stream. -/
theorem flowing_eq (t : ℝ) :
    (model.device.uniformVelocity (model.current t)).fst =ᵐ[model.device.volume] model.stream t :=
  (model.coeFn_uniformVelocity_current t).trans (model.device.coeFn_uniform _).symm

/-- **A solution of the document is a course** of its colony, from the time at which it starts. -/
theorem isCourse_isSolution (T_nonneg : 0 ≤ T) (solves : model.coupled.IsSolution T start motion) :
    (moving sound inRange weights).IsCourseFrom model.level model.coupled.D model.stream start.t T
      start.c (numbersOf start.cell) motion.c fun t => numbersOf (motion.cell t) := by
  have senses_eq (t) (t_mem : t ∈ Icc 0 T) := senses_contents inRange sound tents
    (fun k => solves.c_nonneg k t t_mem) (numbersOf (motion.cell t))
  have reads (t) (t_mem : t ∈ Icc 0 T) (i k) :=
    read_nonneg (solves.c_nonneg k t t_mem) (motion.cell t i).rest
  have cells (t) (t_mem : t ∈ Icc 0 T) (i) :=
    (congrFun (cell_eq solves inRange.unpressed t_mem) i).symm
  refine ⟨solves.c_start, congrArg numbersOf solves.cell_start,
    fun t t_mem k => solves.c_nonneg k t t_mem, fun t t_mem j =>
    (isOfCells_isSolution solves inRange.unpressed t_mem).nonneg j, fun j => ?_,
    fun k => ⟨solves.c_continuous k, solves.square_integrable k, ?_, fun φ test => ?_⟩⟩
  · refine (numbers_isSolution solves inRange.unpressed T_nonneg (fun _ _ _ _ => rfl)
      reads j).congr T_nonneg fun t t_mem => ?_
    change _ = changeOf (model.current (start.t + t))
      ((moving sound inRange weights).senses (MovingColony.contents _ _)) j
    rw [senses_eq t t_mem]
    simp only [cells t t_mem]
  · filter_upwards [solves.c_mem k] with t t_mem inside
    exact t_mem inside
  · refine (solves.transports k φ test).congr_ae T_nonneg (fun _ _ => rfl) ?_
    filter_upwards [solves.flow] with t flowing t_mem
    have law := transport_eq inRange sound tents
      (senses_isSolution (ρ := fun t i k => model.exchangeKernel.read (motion.cell t i).rest
        (motion.c t k).fst) solves inRange.unpressed t_mem (fun _ _ => rfl) (reads t t_mem))
      (w := model.stream (start.t + t)) (by
        rw [show motion.u t = _ from flowing t_mem]
        exact flowing_eq _) k test
    have same := senses_eq t t_mem
    simp only [cells t t_mem] at same
    rw [← same] at law
    exact law

/-- **A course of the colony makes a solution of the document.** -/
theorem isSolution_isCourse (T_nonneg : 0 ≤ T)
    {p : ℝ → Fin model.names.signals → model.device.SoluteField} {z : ℝ → Number start → ℝ}
    (course : (moving sound inRange weights).IsCourseFrom model.level model.coupled.D model.stream
      start.t T start.c (numbersOf start.cell) p z) :
    (∀ t ∈ Icc 0 T, IsOfCells (z t)) ∧ model.coupled.IsSolution T start (motionOf p z) := by
  let ρ (t : ℝ) (i : start.alive) (k : Fin model.names.signals) : ℝ :=
    model.exchangeKernel.read (cellOf (z t) i).rest (p t k).fst
  have senses_eq (t) (t_mem : t ∈ Icc 0 T) := senses_contents inRange sound tents
    (course.c_nonneg t t_mem) (z t)
  have reads (t) (t_mem : t ∈ Icc 0 T) (i k) : 0 ≤ ρ t i k :=
    read_nonneg (course.c_nonneg t t_mem k) _
  have numbers (j) : Integrates T (fun t => z t j) fun t =>
      changeOf (model.current (start.t + t)) (ρ t, z t) j := by
    refine (course.numbers j).congr T_nonneg fun t t_mem => ?_
    change changeOf (model.current (start.t + t))
      ((moving sound inRange weights).senses (MovingColony.contents _ _)) j = _
    rw [senses_eq t t_mem]
  have ofCells (t) (t_mem : t ∈ Icc 0 T) : IsOfCells (z t) := isOfCells_of_integrates
    (s := fun t => (ρ t, z t)) inRange sound T_nonneg numbers course.z_start course.z_nonneg t_mem
  refine ⟨ofCells, ?_⟩
  refine isSolution_motionOf T_nonneg inRange.orderly.pressed inRange.unpressed
    inRange.species_nonneg (fun _ _ _ _ => rfl) reads course.z_start ofCells numbers course.c_start
    (fun k => (course.signals k).continuousOn)
    (fun k => (course.signals k).square_integrable) (fun k => (course.signals k).mem)
    (fun k t t_mem => course.c_nonneg t t_mem k) fun k φ test => ?_
  refine ((course.signals k).weak φ test).congr T_nonneg fun t t_mem => ?_
  have law := transport_eq (motion := motionOf p z) inRange sound tents
    (senses_motionOf (ofCells t t_mem).unit (fun _ _ => rfl) (reads t t_mem))
    (w := model.stream (start.t + t)) (flowing_eq _) k test
  rw [← senses_eq t t_mem] at law
  exact law.symm

end Signals

end Model

end MicroSimulator
