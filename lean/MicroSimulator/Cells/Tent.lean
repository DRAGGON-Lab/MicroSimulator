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

A cell whose center has left the device is taken to be at the nearest point of it. The kernel then
varies continuously with the place of the cell, wherever that is.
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

/-- A tent about a point of a device, or of its boundary, has a mass. -/
theorem tentMass_pos {R : ℝ} (R_pos : 0 < R) {y : ℝ³} (y_mem : y ∈ closure device.Ω) :
    0 < tentMass device R y := by
  have open_part : IsOpen (Metric.ball y R ∩ device.Ω) := Metric.isOpen_ball.inter device.open_Ω
  have part : (Metric.ball y R ∩ device.Ω).Nonempty :=
    mem_closure_iff.mp y_mem _ Metric.isOpen_ball (Metric.mem_ball_self R_pos)
  refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x => tent_nonneg R y x)
    (integrable_tent R_pos y).integrableOn).mpr ?_
  refine (open_part.measure_pos _ part).trans_le (measure_mono fun x x_mem => ⟨?_, x_mem.2⟩)
  exact (tent_pos R_pos x_mem.1).ne'

/-- **The tent kernel**, of a radius `R` that may depend on the cell. The function
`nearest` gives the point of the device, or of its boundary, that is nearest to a place. -/
noncomputable def Kernel.tent (nearest : ℝ³ → ℝ³) (nearest_mem : ∀ x, nearest x ∈ closure device.Ω)
    (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod) : Kernel device where
  w rod := device.Ω.indicator fun x =>
    MicroSimulator.tent (R rod) (nearest rod.x) x / tentMass device (R rod) (nearest rod.x)
  nonneg rod _ := indicator_nonneg (fun _ _ => div_nonneg (tent_nonneg _ _ _)
    (tentMass_pos device (R_pos rod) (nearest_mem _)).le) _
  supported _ _ outside := indicator_of_notMem outside _
  integrable rod := ((integrable_tent (R_pos rod) _).div_const _).indicator
    device.open_Ω.measurableSet
  integral_eq_one rod _ := by
    rw [integral_indicator device.open_Ω.measurableSet, integral_div]
    exact div_self (tentMass_pos device (R_pos rod) (nearest_mem _)).ne'

end MicroSimulator
