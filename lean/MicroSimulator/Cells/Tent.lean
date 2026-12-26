module

public import MicroSimulator.Cells.Kernel /- Kernel -/
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real /- measurability of a product -/
public import Mathlib.MeasureTheory.Function.LocallyIntegrable /- integrable with compact support -/

/-!
# The tent kernel

A cell feels its surroundings through a *tent*, a weight that is greatest at the cell's center and
falls along each axis in a straight line to zero at the distance `R`,

  `∏_i max(0, 1 - |x_i - y_i| / R)`.

The radius `R` is a length and not a number of sites, so what a cell feels does not depend on how a
calculation divides space. Beside a wall the part behind the wall is left out, and the rest is
divided by its integral, so that the weights still sum to one.

A cell whose center has left the device is taken to be at another place, the nearest point of a
simple shape that holds the device, such as a box. An obstacle inside the box is not left in this
way, since the nearest point outside of it jumps from one side to the other as a cell moves through
it. A cell whose center is pushed into an obstacle loses touch with the fluid instead: its
`exposure` falls from one, where the center is in the fluid, to zero, where it is two fifths of the
radius of the tent away from any. So the kernel varies continuously with the place of the cell,
wherever that is, and a cell whose center is in the fluid is touched by nothing of this.

A cell also compares what lies on one side of it with what lies on the other. It does so through
tents that stand a little *beside* it, at most two fifths of their radius away. The center of such a
tent may lie in a wall although that of the cell does not, and the tent reaches the fluid all the
same, so it still gives the mean of the part that is there. How much the cell is in touch with the
fluid remains a matter of its own center.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- **The tent** of radius `R` about `y`, before it is divided by its integral. -/
noncomputable def tent (R : ℝ) (y x : ℝ³) : ℝ :=
  ∏ i, max 0 (1 - |x i - y i| / R)

/-- A tent is not negative. -/
theorem tent_nonneg (R : ℝ) (y x : ℝ³) : 0 ≤ tent R y x :=
  Finset.prod_nonneg fun _ _ => le_max_left _ _

/-- A tent is continuous. -/
theorem continuous_tent (R : ℝ) (y : ℝ³) : Continuous (tent R y) := by
  unfold tent
  fun_prop

/-- A tent is positive within its radius of its center. -/
theorem tent_pos {R : ℝ} (R_pos : 0 < R) {y x : ℝ³} (near : dist x y < R) : 0 < tent R y x := by
  refine Finset.prod_pos fun i _ => lt_max_of_lt_right (sub_pos.mpr ((div_lt_one R_pos).mpr ?_))
  have coordinate := EuclideanSpace.norm_eq (x - y) ▸ Real.abs_le_sqrt
    (Finset.single_le_sum (f := fun j => ‖(x - y) j‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  rw [dist_eq_norm] at near
  exact lt_of_le_of_lt (by simpa using coordinate) near

/-- A tent is zero outside a ball. -/
theorem hasCompactSupport_tent {R : ℝ} (R_pos : 0 < R) (y : ℝ³) :
    HasCompactSupport (tent R y) := by
  refine HasCompactSupport.intro (isCompact_closedBall y (Real.sqrt (3 * R ^ 2))) fun x far => ?_
  by_contra supported
  refine far (Metric.mem_closedBall.mpr ?_)
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  have each : ∀ i, dist (x i) (y i) ^ 2 ≤ R ^ 2 := by
    intro i
    have factor := Finset.prod_ne_zero_iff.mp supported i (Finset.mem_univ i)
    have inside : |x i - y i| / R < 1 := by
      by_contra outside
      exact factor (max_eq_left (by linarith))
    rw [div_lt_one R_pos] at inside
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) inside.le 2
  calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin 3, R ^ 2 := Finset.sum_le_sum fun i _ => each i
    _ = 3 * R ^ 2 := by simp

/-- A tent can be integrated. -/
theorem integrable_tent {R : ℝ} (R_pos : 0 < R) (y : ℝ³) : Integrable (tent R y) :=
  (continuous_tent R y).integrable_of_hasCompactSupport (hasCompactSupport_tent R_pos y)

variable {σ : Type*} (device : Device σ)

/-- **The mass** of a tent within a device. -/
noncomputable def tentMass (R : ℝ) (y : ℝ³) : ℝ :=
  ∫ x in device.Ω, tent R y x

/-- A tent that reaches the fluid has a mass there. -/
theorem tentMass_pos {R : ℝ} (R_pos : 0 < R) {y : ℝ³} (part : device.Ω.Nonempty)
    (near : Metric.infDist y device.Ω < R) : 0 < tentMass device R y := by
  have open_part : IsOpen (Metric.ball y R ∩ device.Ω) := Metric.isOpen_ball.inter device.open_Ω
  obtain ⟨z, z_mem, z_near⟩ := (Metric.infDist_lt_iff part).mp near
  refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x => tent_nonneg R y x)
    (integrable_tent R_pos y).integrableOn).mpr ?_
  refine (open_part.measure_pos _ ⟨z, Metric.mem_ball'.mpr z_near, z_mem⟩).trans_le
    (measure_mono fun x x_mem => ⟨?_, x_mem.2⟩)
  exact (tent_pos R_pos x_mem.1).ne'

/-- **How much a cell at `y` is in touch with the fluid**: fully where `y` is in the fluid, and not
at all where it is two fifths of the radius of its tent away from any. -/
noncomputable def exposure (R : ℝ) (y : ℝ³) : ℝ :=
  max 0 (1 - Metric.infDist y device.Ω / (2 / 5 * R))

/-- A cell is in touch with the fluid by a share that is not negative. -/
theorem exposure_nonneg (R : ℝ) (y : ℝ³) : 0 ≤ exposure device R y := le_max_left _ _

/-- The share is at most one. -/
theorem exposure_le_one {R : ℝ} (R_pos : 0 < R) (y : ℝ³) : exposure device R y ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg Metric.infDist_nonneg (by positivity)))

/-- **A cell in the fluid, or at its boundary, is fully in touch with it.** -/
theorem exposure_eq_one (R : ℝ) {y : ℝ³} (y_mem : y ∈ closure device.Ω) :
    exposure device R y = 1 := by
  simp [exposure, Metric.infDist_zero_of_mem_closure y_mem]

/-- A cell in touch with the fluid is near it. -/
theorem infDist_lt_of_exposure {R : ℝ} (R_pos : 0 < R) {y : ℝ³}
    (touches : exposure device R y ≠ 0) : Metric.infDist y device.Ω < 2 / 5 * R := by
  by_contra far
  exact touches (max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity)).mpr (not_lt.mp far))))

/-- A place beside another is farther from the fluid by at most the way between them. -/
theorem infDist_add_le (y shift : ℝ³) :
    Metric.infDist (y + shift) device.Ω ≤ Metric.infDist y device.Ω + ‖shift‖ := by
  have moved := Metric.infDist_le_infDist_add_dist (s := device.Ω) (x := y + shift) (y := y)
  rwa [dist_eq_norm, add_sub_cancel_left] at moved

/-- A tent about its cell stands beside it by nothing. -/
theorem norm_zero_le_tent {R : Rod → ℝ} (R_pos : ∀ rod, 0 < R rod) (rod : Rod) :
    ‖(0 : ℝ³)‖ ≤ 2 / 5 * R rod :=
  norm_zero.trans_le (mul_nonneg (by norm_num) (R_pos rod).le)

/-- **The tent kernel**, of a radius `R` that may depend on the cell. The function `seat` gives the
place at which a cell is taken to be, which is in the fluid or at its boundary where the cell is.
The tent stands there, or beside it by `shift`. -/
noncomputable def Kernel.tent (seat : ℝ³ → ℝ³)
    (seat_mem : ∀ x ∈ device.Ω, seat x ∈ closure device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) (shift : Rod → ℝ³) (small : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod) :
    Kernel device where
  w rod := device.Ω.indicator fun x => exposure device (R rod) (seat rod.x) *
    (MicroSimulator.tent (R rod) (seat rod.x + shift rod) x /
      tentMass device (R rod) (seat rod.x + shift rod))
  nonneg rod _ := indicator_nonneg (fun _ _ => mul_nonneg (exposure_nonneg _ _ _)
    (div_nonneg (tent_nonneg _ _ _) (integral_nonneg (tent_nonneg _ _)))) _
  supported _ _ outside := indicator_of_notMem outside _
  integrable rod := (((integrable_tent (R_pos rod) _).div_const _).const_mul _).indicator
    device.open_Ω.measurableSet
  integral_eq_one rod inside := by
    have at_seat := seat_mem _ inside
    rw [integral_indicator device.open_Ω.measurableSet, integral_const_mul, integral_div,
      exposure_eq_one device _ at_seat, one_mul]
    refine div_self (tentMass_pos device (R_pos rod) ⟨_, inside⟩
      ((infDist_add_le device _ _).trans_lt ?_)).ne'
    rw [Metric.infDist_zero_of_mem_closure at_seat]
    linarith [small rod, R_pos rod]

end MicroSimulator
