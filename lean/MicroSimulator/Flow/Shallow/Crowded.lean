module

public import Mathlib.Analysis.InnerProductSpace.Adjoint /- adjoint -/
public import MicroSimulator.Device.Uniform /- uniformVelocity -/
public import MicroSimulator.Flow.Shallow.Resistance /- Resistance, weigh -/

/-!
# The flow of a gap among cells

Cells in a gap hold the fluid back. The floor and the ceiling resist its velocity `u` by
`12 μ / H²`, for the height `H` at each place, and each cell resists it where it is, through its
weight `w`, which is not negative and sums to at most one. The cell feels the mean `U = ∫ w u`,
`Obstruction.feel`, and what it does to the fluid is spread with the same weight,
`Obstruction.spread`. It is of two parts.

* The cell moves along with the fluid but for what holds it back, the friction of a wall. So it
  resists `U` by some `R U`, which takes energy from the fluid or none.
* Its drag `ζ` acts on the velocity at each place and not on the mean, and what this takes too much
  on the whole is given back, `ζ w (u - U)`. This takes the energy
  `ζ (∫ w |u|² - |U|²)`, which is not negative: the mean of a square is at least the square of the
  mean, `Obstruction.sq_norm_feel_le`.

So cells never drive the fluid by resisting it, `Resistance.among`. They do push it, by the
forces of their contacts and as they swim, but those do not depend on its velocity. Therefore the
fluid among any cells has one flow, `existsUnique_among`, for given pressures at the ports as for a
given flux through one of them.

The flow follows the cells, `isLipschitzWithin_among`: cells that are near those of another colony,
and push nearly as they do, stand in nearly the same flow. So cells that a flow moves and that
change the flow by moving have one motion, as far as the flow has a say in it.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace MicroSimulator

open Device

variable {σ : Type*} {device : Device σ}

/-- **A cell in the way of the fluid.** -/
structure Obstruction (device : Device σ) where
  /-- `w`, the weight of the cell at each place -/
  w : Lp ℝ ∞ device.volume
  /-- `ζ`, the drag between the cell and the fluid -/
  ζ : ℝ
  /-- `R`, what the cell resists of the velocity that it feels -/
  R : ℝ³ →L[ℝ] ℝ³
  /-- no weight is negative -/
  w_nonneg : 0 ≤ᵐ[device.volume] w
  /-- the weights sum to at most one -/
  integral_w_le : ∫ x, w x ∂device.volume ≤ 1
  /-- drag resists -/
  ζ_nonneg : 0 ≤ ζ
  /-- the cell takes energy from the fluid or none -/
  R_nonneg : ∀ U, 0 ≤ ⟪R U, U⟫

namespace Obstruction

variable (cell : Obstruction device)

/-- Weighing is symmetric. -/
theorem inner_weigh_comm (u v : Lp ℝ³ 2 device.volume) :
    ⟪weigh cell.w u, v⟫ = ⟪u, weigh cell.w v⟫ := by
  rw [real_inner_comm _ u, inner_weigh, inner_weigh]
  simp only [real_inner_comm]

/-- Weighing takes no energy. -/
theorem inner_weigh_self_nonneg (u : Lp ℝ³ 2 device.volume) : 0 ≤ ⟪weigh cell.w u, u⟫ := by
  rw [inner_weigh]
  refine integral_nonneg_of_ae ?_
  filter_upwards [cell.w_nonneg] with x nonneg
  exact mul_nonneg nonneg real_inner_self_nonneg

variable [IsFiniteMeasure device.volume]

/-- **A vector spread around the cell.** -/
noncomputable def spread : ℝ³ →L[ℝ] Lp ℝ³ 2 device.volume :=
  (weigh cell.w).comp (Lp.constL 2 device.volume ℝ)

/-- **What the cell feels of a velocity**, its mean by the weights of the cell. -/
noncomputable def feel : Lp ℝ³ 2 device.volume →L[ℝ] ℝ³ := cell.spread.adjoint

/-- **The square of the mean is at most the mean of the square.** -/
theorem sq_norm_feel_le (u : Lp ℝ³ 2 device.volume) :
    ‖cell.feel u‖ ^ 2 ≤ ⟪weigh cell.w u, u⟫ := by
  set U := cell.feel u
  let e : Lp ℝ³ 2 device.volume := Lp.constL 2 device.volume ℝ U
  have mean : ⟪weigh cell.w u, e⟫ = ‖U‖ ^ 2 := by
    rw [inner_weigh_comm, ← real_inner_self_eq_norm_sq]
    exact (ContinuousLinearMap.adjoint_inner_left cell.spread U u).symm
  have whole : ⟪weigh cell.w e, e⟫ ≤ ‖U‖ ^ 2 := by
    have value : ⟪weigh cell.w e, e⟫ = (∫ x, cell.w x ∂device.volume) * ‖U‖ ^ 2 := by
      rw [inner_weigh, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const (p := 2) (μ := device.volume) U] with x same
      change _ * ⟪(Lp.const 2 device.volume U) x, (Lp.const 2 device.volume U) x⟫ = _
      rw [same, Function.const_apply, real_inner_self_eq_norm_sq]
    rw [value]
    exact mul_le_of_le_one_left (sq_nonneg _) cell.integral_w_le
  have spread := cell.inner_weigh_self_nonneg (u - e)
  have other : ⟪weigh cell.w e, u⟫ = ‖U‖ ^ 2 := by
    rw [inner_weigh_comm, real_inner_comm, mean]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, mean, other] at spread
  linarith

/-- **How the cell resists the fluid**, `ζ w (u - U) + w R U`. -/
noncomputable def resistance : Lp ℝ³ 2 device.volume →L[ℝ] Lp ℝ³ 2 device.volume :=
  cell.ζ • (weigh cell.w - cell.spread.comp cell.feel) + cell.spread.comp (cell.R.comp cell.feel)

/-- **A cell takes energy from the fluid** by resisting it, or none. -/
theorem inner_resistance_nonneg (u : Lp ℝ³ 2 device.volume) :
    0 ≤ ⟪cell.resistance u, u⟫ := by
  have back (U : ℝ³) : ⟪cell.spread U, u⟫ = ⟪U, cell.feel u⟫ :=
    (ContinuousLinearMap.adjoint_inner_right cell.spread U u).symm
  have value : ⟪cell.resistance u, u⟫ = cell.ζ * (⟪weigh cell.w u, u⟫ - ‖cell.feel u‖ ^ 2) +
      ⟪cell.R (cell.feel u), cell.feel u⟫ := by
    change ⟪cell.ζ • (weigh cell.w u - cell.spread (cell.feel u)) +
      cell.spread (cell.R (cell.feel u)), u⟫ = _
    rw [inner_add_left, real_inner_smul_left, inner_sub_left, back, back,
      real_inner_self_eq_norm_sq]
  rw [value]
  exact add_nonneg (mul_nonneg cell.ζ_nonneg (sub_nonneg.mpr (cell.sq_norm_feel_le u)))
    (cell.R_nonneg _)

end Obstruction

variable [IsFiniteMeasure device.volume] {ι : Type*} [Fintype ι]

/-- **A gap among cells** resists by its floor and its ceiling, `R`, and by each cell. -/
noncomputable def Device.Resistance.among (R : Device.Resistance device)
    (cells : ι → Obstruction device) : Device.Resistance device where
  op := R.op + ∑ i, (cells i).resistance
  least := R.least
  least_pos := R.least_pos
  least_le u := by
    have value : ⟪(R.op + ∑ i, (cells i).resistance) u, u⟫ =
        ⟪R.op u, u⟫ + ∑ i, ⟪(cells i).resistance u, u⟫ := by
      simp [inner_add_left, sum_inner]
    rw [value]
    exact (R.least_le u).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (cells i).inner_resistance_nonneg u))

/-- **The fluid of a gap has one flow among any cells**, for the force `f` of the pressures and of
the cells, and for a flow `v` that carries what the ports state. `K` holds the flows that are free:
all that carry nothing through a port that states a speed. -/
theorem existsUnique_among (R : Device.Resistance device) (cells : ι → Obstruction device)
    (K : Submodule ℝ (Lp ℝ³ 2 device.volume)) [CompleteSpace K]
    (v f : Lp ℝ³ 2 device.volume) : ∃! u, Resisted (R.among cells).op K v f u :=
  existsUnique_resisted (R.among cells).least_pos (fun w _ => (R.among cells).least_le w) v f

/-! ### The flow follows the cells -/

section Follows

variable {E : Type*} [NormedAddCommGroup E] {bound : ℝ}

omit [IsFiniteMeasure device.volume] in
/-- Weighing follows the weights. -/
theorem _root_.MicroSimulator.Device.isLipschitzWithin_weigh {w : E → Lp ℝ ∞ device.volume}
    (w_near : IsLipschitzWithin bound w) : IsLipschitzWithin bound fun x => weigh (w x) := by
  obtain ⟨K, K_nonneg, near⟩ := w_near
  refine ⟨K, K_nonneg, fun x y x_le y_le => ?_⟩
  rw [← weigh_sub]
  exact (norm_weigh_le _).trans (near x y x_le y_le)

namespace Obstruction

variable {cell : E → Obstruction device} (w_near : IsLipschitzWithin bound fun x => (cell x).w)
include w_near

/-- How a cell spreads a vector follows its weights. -/
theorem isLipschitzWithin_spread : IsLipschitzWithin bound fun x => (cell x).spread :=
  (isLipschitzWithin_weigh w_near).clm_comp (.const _)

/-- So does what it feels. -/
theorem isLipschitzWithin_feel : IsLipschitzWithin bound fun x => (cell x).feel := by
  obtain ⟨K, K_nonneg, near⟩ := isLipschitzWithin_spread w_near
  refine ⟨K, K_nonneg, fun x y x_le y_le => ?_⟩
  unfold feel
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact near x y x_le y_le

/-- **What a cell does to the fluid follows the cell.** Where its weight, its drag, and what it
resists of the velocity that it feels follow something, how it resists the fluid does. -/
theorem isLipschitzWithin_resistance (ζ_near : IsLipschitzWithin bound fun x => (cell x).ζ)
    (R_near : IsLipschitzWithin bound fun x => (cell x).R) :
    IsLipschitzWithin bound fun x => (cell x).resistance := by
  have spreads := isLipschitzWithin_spread w_near
  have feels := isLipschitzWithin_feel w_near
  exact (ζ_near.smul ((isLipschitzWithin_weigh w_near).sub (spreads.clm_comp feels))).add
    (spreads.clm_comp (R_near.clm_comp feels))

end Obstruction

/-- **The flow among cells follows the cells.** Where every cell, the force on the fluid, and the
flow that the ports state change little, the flow does. The floor and the ceiling hold it back at
least as much whatever the cells do, so one constant serves for all colonies on a ball. -/
theorem isLipschitzWithin_among (R : Device.Resistance device) {cells : E → ι → Obstruction device}
    {K : Submodule ℝ (Lp ℝ³ 2 device.volume)} {v f u : E → Lp ℝ³ 2 device.volume}
    (flows : ∀ x, Resisted (R.among (cells x)).op K (v x) (f x) (u x))
    (w_near : ∀ i, IsLipschitzWithin bound fun x => (cells x i).w)
    (ζ_near : ∀ i, IsLipschitzWithin bound fun x => (cells x i).ζ)
    (R_near : ∀ i, IsLipschitzWithin bound fun x => (cells x i).R)
    (v_near : IsLipschitzWithin bound v) (f_near : IsLipschitzWithin bound f) :
    IsLipschitzWithin bound u :=
  Resisted.isLipschitzWithin R.least_pos (fun x w _ => (R.among (cells x)).least_le w) flows
    ((IsLipschitzWithin.const R.op).add (.sum fun i =>
      Obstruction.isLipschitzWithin_resistance (w_near i) (ζ_near i) (R_near i))) v_near f_near

end Follows

end MicroSimulator
