module

public import Mathlib.Analysis.InnerProductSpace.Adjoint /- adjoint -/
public import MicroSimulator.Device.Uniform /- uniformVelocity -/
public import MicroSimulator.Flow.Steady.Resistance /- Resistance, weigh, bare -/
public import MicroSimulator.Foundations.LocallyLipschitz /- LocallyLipschitz.clm_comp -/

/-!
# The flow among cells

Cells in a device hold the fluid back. The device itself resists its motion, by `R`, and each cell
resists its velocity `u` where the cell is, through its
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

The flow follows the cells, `locallyLipschitz_among`: cells that are near those of another colony,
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

/-- **A device among cells** resists by itself, `R`, and by each cell. -/
noncomputable def Device.Resistance.among (R : Device.Resistance device)
    (cells : ι → Obstruction device) : Device.Resistance device :=
  { R with
    op := R.op + bare.comp ((∑ i, (cells i).resistance).comp pace)
    least_le := fun U U_mem => by
      have value : ⟪(R.op + bare.comp ((∑ i, (cells i).resistance).comp pace)) U, U⟫ =
          ⟪R.op U, U⟫ + ∑ i, ⟪(cells i).resistance U.fst, U.fst⟫ := by
        rw [add_apply, inner_add_left]
        refine congrArg (⟪R.op U, U⟫ + ·) ((inner_bare _ U).trans ?_)
        change ⟪(∑ i, (cells i).resistance) U.fst, U.fst⟫ = _
        rw [sum_apply, sum_inner]
      rw [value]
      exact (R.least_le U U_mem).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ => (cells i).inner_resistance_nonneg U.fst)) }

/-- **The fluid has one motion among any cells**, for the force `f` of the pressures and of the
cells, and for a motion `v` that carries what the ports state. `K` holds the motions that are left
free: all that carry nothing through a port that states a speed. -/
theorem existsUnique_among (R : Device.Resistance device) (cells : ι → Obstruction device)
    {K : Submodule ℝ device.VelocityField} [CompleteSpace K] (free : K ≤ R.free)
    (v f : device.VelocityField) : ∃! U, Resisted (R.among cells).op K v f U :=
  existsUnique_resisted (R.among cells).least_pos
    (fun W W_mem => (R.among cells).least_le W (free W_mem)) v f

/-! ### How fast it flows -/

namespace Obstruction

variable (cell : Obstruction device)

/-- A cell spreads a vector by at most its greatest weight. -/
theorem norm_spread_le :
    ‖cell.spread‖ ≤ ‖cell.w‖ * ‖Lp.constL (E := ℝ³) 2 device.volume ℝ‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_weigh_le _) (norm_nonneg _))

/-- **How much a cell resists** is at most a multiple of its drag and of what it resists of the
velocity that it feels. -/
theorem norm_resistance_le {N : ℝ} (w_le : ‖cell.w‖ ≤ N) (spread_le : ‖cell.spread‖ ≤ N) :
    ‖cell.resistance‖ ≤ (N + N ^ 2) * (cell.ζ + ‖cell.R‖) := by
  have N_nonneg : 0 ≤ N := (norm_nonneg _).trans w_le
  have feel_le : ‖cell.feel‖ ≤ N := by
    rw [feel, LinearIsometryEquiv.norm_map]
    exact spread_le
  have mean : ‖cell.spread.comp cell.feel‖ ≤ N ^ 2 := by
    rw [pow_two]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul spread_le feel_le (norm_nonneg _) N_nonneg)
  have rest : ‖cell.spread.comp (cell.R.comp cell.feel)‖ ≤ N ^ 2 * ‖cell.R‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul spread_le
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left feel_le (norm_nonneg _))) (norm_nonneg _) N_nonneg).trans_eq ?_)
    ring
  have drag : ‖cell.ζ • (weigh cell.w - cell.spread.comp cell.feel)‖ ≤
      cell.ζ * (N + N ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg cell.ζ_nonneg]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_of_le ((norm_weigh_le _).trans w_le) mean)
      cell.ζ_nonneg
  refine (norm_add_le_of_le drag rest).trans ?_
  nlinarith [mul_nonneg N_nonneg (norm_nonneg cell.R)]

end Obstruction

omit [IsFiniteMeasure device.volume] in
/-- What resists the velocity alone resists the motion no more. -/
private theorem norm_bare_comp_pace_le
    (T : Lp ℝ³ 2 device.volume →L[ℝ] Lp ℝ³ 2 device.volume) : ‖bare.comp (T.comp pace)‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun U =>
    (norm_bare _).trans_le ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_pace_le U) (norm_nonneg _)))

/-- **The fluid among cells is no faster than a multiple of what the cells do to it.** The weights
of the cells, the motion `v` that the ports state, and the force `f` of the pressures are at most
`V`. Each cell pushes by its `push` besides. -/
theorem exists_norm_among_le (R : Device.Resistance device) (V : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type*} [Fintype ι] (cells : ι → Obstruction device) (push : ι → ℝ³)
      {K : Submodule ℝ device.VelocityField} {v U : device.VelocityField}
      {f : Lp ℝ³ 2 device.volume}, K ≤ R.free →
      (∀ i, ‖(cells i).w‖ ≤ V) → ‖v‖ ≤ V → ‖f‖ ≤ V →
        Resisted (R.among cells).op K v (bare (f - ∑ i, (cells i).spread (push i))) U →
          ‖U‖ ≤ C * (1 + ∑ i, ((cells i).ζ + ‖(cells i).R‖ + ‖push i‖)) := by
  set A := ‖Lp.constL (E := ℝ³) 2 device.volume ℝ‖
  set N := |V| * (1 + A) with N_eq
  have A_nonneg : 0 ≤ A := norm_nonneg _
  have N_nonneg : 0 ≤ N := by positivity
  have least_pos := R.least_pos
  refine ⟨(|V| + N + (‖R.op‖ + (N + N ^ 2)) * |V|) / R.least + |V|, by positivity,
    fun {ι} _ cells push {K v U f} free w_le v_le f_le flows => ?_⟩
  replace v_le := v_le.trans (le_abs_self V)
  replace f_le := f_le.trans (le_abs_self V)
  have weight_le i : ‖(cells i).w‖ ≤ N := by
    have := (w_le i).trans (le_abs_self V)
    nlinarith [mul_nonneg (abs_nonneg V) A_nonneg]
  have spread_le i : ‖(cells i).spread‖ ≤ N := by
    refine (cells i).norm_spread_le.trans ?_
    have := mul_le_mul_of_nonneg_right ((w_le i).trans (le_abs_self V)) A_nonneg
    nlinarith [abs_nonneg V]
  set S := ∑ i, ((cells i).ζ + ‖(cells i).R‖ + ‖push i‖)
  have each_nonneg i : 0 ≤ (cells i).ζ + ‖(cells i).R‖ := by
    have := (cells i).ζ_nonneg
    positivity
  have S_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => by
    have := each_nonneg i
    positivity
  have resists : ‖(R.among cells).op‖ ≤ ‖R.op‖ + (N + N ^ 2) * S := by
    refine norm_add_le_of_le le_rfl ((norm_bare_comp_pace_le _).trans ((norm_sum_le _ _).trans ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ((cells i).norm_resistance_le (weight_le i)
      (spread_le i)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_add_of_nonneg_right (norm_nonneg _)
  have pushes : ‖f - ∑ i, (cells i).spread (push i)‖ ≤ |V| + N * S := by
    refine norm_sub_le_of_le f_le ((norm_sum_le _ _).trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ((cells i).spread.le_opNorm _).trans ?_
    exact mul_le_mul (spread_le i) (le_add_of_nonneg_left (each_nonneg i)) (norm_nonneg _) N_nonneg
  have flow := flows.norm_le (R.among cells).least_pos
    fun W W_mem => (R.among cells).least_le W (free W_mem)
  rw [norm_bare] at flow
  refine flow.trans ?_
  have most : ‖f - ∑ i, (cells i).spread (push i)‖ + ‖(R.among cells).op‖ * ‖v‖ ≤
      (|V| + N + (‖R.op‖ + (N + N ^ 2)) * |V|) * (1 + S) := by
    have second : ‖(R.among cells).op‖ * ‖v‖ ≤ (‖R.op‖ + (N + N ^ 2) * S) * |V| :=
      mul_le_mul resists v_le (norm_nonneg _) (by positivity)
    have : 0 ≤ |V| * S := by positivity
    have : 0 ≤ ‖R.op‖ * |V| * S := by positivity
    have : 0 ≤ (N + N ^ 2) * |V| := by positivity
    nlinarith
  calc _ ≤ (|V| + N + (‖R.op‖ + (N + N ^ 2)) * |V|) * (1 + S) / R.least + |V| * (1 + S) :=
        add_le_add (div_le_div_of_nonneg_right most least_pos.le)
          (v_le.trans (le_mul_of_one_le_right (abs_nonneg V) (by linarith)))
    _ = _ := by ring

/-! ### The flow follows the cells -/

section Follows

variable {X : Type*}

omit [IsFiniteMeasure device.volume] in
/-- Weighing follows the weights. -/
theorem _root_.MicroSimulator.Device.lipschitzWith_weigh :
    LipschitzWith 1 (weigh : Lp ℝ ∞ device.volume → _) :=
  .of_dist_le_mul fun w w' => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← weigh_sub]
    exact norm_weigh_le _

namespace Obstruction

variable [PseudoEMetricSpace X] {cell : X → Obstruction device}
  (w_near : LocallyLipschitz fun x => (cell x).w)
include w_near

/-- How a cell spreads a vector follows its weights. -/
theorem locallyLipschitz_spread : LocallyLipschitz fun x => (cell x).spread :=
  (lipschitzWith_weigh.locallyLipschitz.comp w_near).clm_comp (.const _)

/-- So does what it feels. -/
theorem locallyLipschitz_feel : LocallyLipschitz fun x => (cell x).feel :=
  LinearIsometryEquiv.lipschitzWith (ContinuousLinearMap.adjoint (𝕜 := ℝ)) |>.locallyLipschitz.comp
    (locallyLipschitz_spread w_near)

/-- **What a cell does to the fluid follows the cell.** Where its weight, its drag, and what it
resists of the velocity that it feels follow something, how it resists the fluid does. -/
theorem locallyLipschitz_resistance (ζ_near : LocallyLipschitz fun x => (cell x).ζ)
    (R_near : LocallyLipschitz fun x => (cell x).R) :
    LocallyLipschitz fun x => (cell x).resistance := by
  have spreads := locallyLipschitz_spread w_near
  have feels := locallyLipschitz_feel w_near
  exact (ζ_near.smul_vector ((lipschitzWith_weigh.locallyLipschitz.comp w_near).sub
    (spreads.clm_comp feels))).add (spreads.clm_comp (R_near.clm_comp feels))

end Obstruction

/-- **The flow among cells follows the cells.** Where every cell, the force on the fluid, and the
motion that the ports state change little, the motion does. The device holds it back at least as
much whatever the cells do. -/
theorem locallyLipschitz_among [PseudoMetricSpace X] (R : Device.Resistance device)
    {cells : X → ι → Obstruction device}
    {K : Submodule ℝ device.VelocityField} (free : K ≤ R.free)
    {v U : X → device.VelocityField} {f : X → Lp ℝ³ 2 device.volume}
    (flows : ∀ x, Resisted (R.among (cells x)).op K (v x) (bare (f x)) (U x))
    (w_near : ∀ i, LocallyLipschitz fun x => (cells x i).w)
    (ζ_near : ∀ i, LocallyLipschitz fun x => (cells x i).ζ)
    (R_near : ∀ i, LocallyLipschitz fun x => (cells x i).R)
    (v_near : LocallyLipschitz v) (f_near : LocallyLipschitz f) : LocallyLipschitz U :=
  Resisted.locallyLipschitz R.least_pos
    (fun x W W_mem => (R.among (cells x)).least_le W (free W_mem)) flows
    ((LocallyLipschitz.const R.op).add ((LocallyLipschitz.const bare).clm_comp
      ((LocallyLipschitz.finset_sum _ fun i _ => Obstruction.locallyLipschitz_resistance
        (w_near i) (ζ_near i) (R_near i)).clm_comp (.const pace))))
    v_near (bare.lipschitzWith.locallyLipschitz.comp f_near)

end Follows

end MicroSimulator
