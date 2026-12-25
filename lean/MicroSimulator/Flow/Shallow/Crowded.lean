module

public import Mathlib.Analysis.InnerProductSpace.Adjoint /- adjoint -/
public import Mathlib.MeasureTheory.Function.Holder /- weights times velocities -/
public import MicroSimulator.Device.Uniform /- uniformVelocity -/
public import MicroSimulator.Foundations.Resisted /- Resisted -/
public import MicroSimulator.Transport.Signals.Flows /- Flow -/

/-!
# The flow of a gap among cells

Cells in a gap hold the fluid back. The floor and the ceiling resist its velocity `u` by
`c = 12 μ / H²` everywhere, and each cell resists it where it is, through its weight `w`, which is
not negative and sums to at most one. The cell feels the mean `U = ∫ w u`, `Obstruction.feel`, and
what it does to the fluid is spread with the same weight, `Obstruction.spread`. It is of two parts.

* The cell moves along with the fluid but for what holds it back, the friction of a wall. So it
  resists `U` by some `R U`, which takes energy from the fluid or none.
* Its drag `ζ` acts on the velocity at each place and not on the mean, and what this takes too much
  on the whole is given back, `ζ w (u - U)`. This takes the energy
  `ζ (∫ w |u|² - |U|²)`, which is not negative: the mean of a square is at least the square of the
  mean, `Obstruction.sq_norm_feel_le`.

So cells never drive the fluid by resisting it, `le_inner_gapResistance`. They do push it, by the
forces of their contacts and as they swim, but those do not depend on its velocity. Therefore the
fluid among any cells has one flow, `existsUnique_among`, for given pressures at the ports as for a
given flux through one of them.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace MicroSimulator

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

/-- **A velocity times the weight of the cell.** -/
noncomputable def weigh : Lp ℝ³ 2 device.volume →L[ℝ] Lp ℝ³ 2 device.volume :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL device.volume ∞ 2 2 cell.w

/-- At almost every place it is the velocity there times the weight there. -/
theorem coeFn_weigh (u : Lp ℝ³ 2 device.volume) :
    cell.weigh u =ᵐ[device.volume] fun x => cell.w x • u x :=
  ContinuousLinearMap.coeFn_holder _ _ _

/-- Weighing one velocity or the other is the same to their product. -/
theorem inner_weigh (u v : Lp ℝ³ 2 device.volume) :
    ⟪cell.weigh u, v⟫ = ∫ x, cell.w x * ⟪u x, v x⟫ ∂device.volume := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cell.coeFn_weigh u] with x same
  rw [same, real_inner_smul_left]

/-- Weighing is symmetric. -/
theorem inner_weigh_comm (u v : Lp ℝ³ 2 device.volume) :
    ⟪cell.weigh u, v⟫ = ⟪u, cell.weigh v⟫ := by
  rw [real_inner_comm _ u, inner_weigh, inner_weigh]
  simp only [real_inner_comm]

/-- Weighing takes no energy. -/
theorem inner_weigh_self_nonneg (u : Lp ℝ³ 2 device.volume) : 0 ≤ ⟪cell.weigh u, u⟫ := by
  rw [inner_weigh]
  refine integral_nonneg_of_ae ?_
  filter_upwards [cell.w_nonneg] with x nonneg
  exact mul_nonneg nonneg real_inner_self_nonneg

variable [IsFiniteMeasure device.volume]

/-- **A vector spread around the cell.** -/
noncomputable def spread : ℝ³ →L[ℝ] Lp ℝ³ 2 device.volume :=
  cell.weigh.comp (Lp.constL 2 device.volume ℝ)

/-- **What the cell feels of a velocity**, its mean by the weights of the cell. -/
noncomputable def feel : Lp ℝ³ 2 device.volume →L[ℝ] ℝ³ := cell.spread.adjoint

/-- **The square of the mean is at most the mean of the square.** -/
theorem sq_norm_feel_le (u : Lp ℝ³ 2 device.volume) :
    ‖cell.feel u‖ ^ 2 ≤ ⟪cell.weigh u, u⟫ := by
  set U := cell.feel u
  let e : Lp ℝ³ 2 device.volume := Lp.constL 2 device.volume ℝ U
  have mean : ⟪cell.weigh u, e⟫ = ‖U‖ ^ 2 := by
    rw [inner_weigh_comm, ← real_inner_self_eq_norm_sq]
    exact (ContinuousLinearMap.adjoint_inner_left cell.spread U u).symm
  have whole : ⟪cell.weigh e, e⟫ ≤ ‖U‖ ^ 2 := by
    have value : ⟪cell.weigh e, e⟫ = (∫ x, cell.w x ∂device.volume) * ‖U‖ ^ 2 := by
      rw [inner_weigh, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const (p := 2) (μ := device.volume) U] with x same
      change _ * ⟪(Lp.const 2 device.volume U) x, (Lp.const 2 device.volume U) x⟫ = _
      rw [same, Function.const_apply, real_inner_self_eq_norm_sq]
    rw [value]
    exact mul_le_of_le_one_left (sq_nonneg _) cell.integral_w_le
  have spread := cell.inner_weigh_self_nonneg (u - e)
  have other : ⟪cell.weigh e, u⟫ = ‖U‖ ^ 2 := by
    rw [inner_weigh_comm, real_inner_comm, mean]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, mean, other] at spread
  linarith

/-- **How the cell resists the fluid**, `ζ w (u - U) + w R U`. -/
noncomputable def resistance : Lp ℝ³ 2 device.volume →L[ℝ] Lp ℝ³ 2 device.volume :=
  cell.ζ • (cell.weigh - cell.spread.comp cell.feel) + cell.spread.comp (cell.R.comp cell.feel)

/-- **A cell takes energy from the fluid** by resisting it, or none. -/
theorem inner_resistance_nonneg (u : Lp ℝ³ 2 device.volume) :
    0 ≤ ⟪cell.resistance u, u⟫ := by
  have back (U : ℝ³) : ⟪cell.spread U, u⟫ = ⟪U, cell.feel u⟫ :=
    (ContinuousLinearMap.adjoint_inner_right cell.spread U u).symm
  have value : ⟪cell.resistance u, u⟫ = cell.ζ * (⟪cell.weigh u, u⟫ - ‖cell.feel u‖ ^ 2) +
      ⟪cell.R (cell.feel u), cell.feel u⟫ := by
    change ⟪cell.ζ • (cell.weigh u - cell.spread (cell.feel u)) +
      cell.spread (cell.R (cell.feel u)), u⟫ = _
    rw [inner_add_left, real_inner_smul_left, inner_sub_left, back, back,
      real_inner_self_eq_norm_sq]
  rw [value]
  exact add_nonneg (mul_nonneg cell.ζ_nonneg (sub_nonneg.mpr (cell.sq_norm_feel_le u)))
    (cell.R_nonneg _)

end Obstruction

variable [IsFiniteMeasure device.volume] {ι : Type*} [Fintype ι]

/-- **The resistance of a gap among cells**, `c` from its floor and ceiling and the rest from each
cell. -/
noncomputable def gapResistance (c : ℝ) (cells : ι → Obstruction device) :
    Lp ℝ³ 2 device.volume →L[ℝ] Lp ℝ³ 2 device.volume :=
  c • .id ℝ _ + ∑ i, (cells i).resistance

/-- **Cells only add to what the gap resists.** -/
theorem le_inner_gapResistance (c : ℝ) (cells : ι → Obstruction device)
    (u : Lp ℝ³ 2 device.volume) : c * ‖u‖ ^ 2 ≤ ⟪gapResistance c cells u, u⟫ := by
  have value : ⟪gapResistance c cells u, u⟫ =
      c * ‖u‖ ^ 2 + ∑ i, ⟪(cells i).resistance u, u⟫ := by
    simp [gapResistance, inner_add_left, real_inner_smul_left, sum_inner]
  rw [value]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (cells i).inner_resistance_nonneg u)

/-- **The fluid of a gap has one flow among any cells**, for the force `f` of the pressures and of
the cells, and for a flow `v` that carries what the ports state. `K` holds the flows that are free:
all that carry nothing through a port that states a speed. -/
theorem existsUnique_among {c : ℝ} (c_pos : 0 < c) (cells : ι → Obstruction device)
    (K : Submodule ℝ (Lp ℝ³ 2 device.volume)) [CompleteSpace K]
    (v f : Lp ℝ³ 2 device.volume) : ∃! u, Resisted (gapResistance c cells) K v f u :=
  existsUnique_resisted c_pos (fun w _ => le_inner_gapResistance c cells w) v f

end MicroSimulator
