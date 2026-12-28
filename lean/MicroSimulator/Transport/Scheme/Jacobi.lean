module

public import MicroSimulator.Transport.Scheme.TimeStep /- IsBackwardEuler, gain, loss -/
public import Mathlib.Analysis.SpecificLimits.Basic /- a power of a factor below one vanishes -/
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas /- an injective square map is onto -/
public import Mathlib.LinearAlgebra.Matrix.ToLin /- Matrix.mulVecLin -/

/-!
# The sweep that solves an implicit step

`TimeStep` shows that a backward Euler step keeps a concentration from going negative. This
module shows that a simple iteration converges to that step, and how fast.

A backward Euler step is a field `c'` with `(1 + Δt · loss_i) c'_i - Δt Σ_j gain_ij c'_j = r_i` at
every site, for the right side `r = c + Δt · s`. It can be solved by *sweeps*: from an iterate `c`,
a sweep sets each site to the value that balances it against its neighbors as they stand,

  `sweep(c)_i = (r_i + Δt Σ_j gain_ij c_j) / (1 + Δt · loss_i)`.

A field is left where it is by a sweep exactly when it is the backward Euler step.

Measure a field by the *weighted size*

  `‖c‖ = Σ_i (1 + Δt · loss_i) |c_i|`.

A sweep brings two iterates closer in that size. What the other sites receive of site `j` is what
site `j` loses to them, `Σ_i gain_ij = loss_j - λ_j`, so

  `‖sweep(c) - sweep(c')‖ ≤ Δt Σ_j (loss_j - λ_j) |c_j - c'_j| ≤ ρ ‖c - c'‖`,

with `ρ = Δt L / (1 + Δt L) < 1` for any `L` that bounds the loss of every site.

The step exists and there is only one, `existsUnique_isBackwardEuler`: the step matrix of
`TimeStep` keeps signs, so a field it sends to zero is neither positive nor negative anywhere, and
a square matrix that sends no other field to zero can be solved for every right side. It is the
field a sweep leaves alone, so after `n` sweeps from any start the error is at most `ρⁿ` times
what it was, `weightedSize_iterate_sweep_sub_le`, and the sweeps converge to the step,
`tendsto_iterate_sweep`.

The factor says when the iteration is slow: `ρ` nears one as `Δt L` grows, which is a step that
carries the fastest fluid across many sites. The contraction rests on conservation, like the
positivity of the step, and it does not need the velocity field to have no divergence.

The engine sweeps the change of the concentration over the step and not the concentration, because
the rounding of a sweep is then in proportion to the change. It begins from no change, with what the
step does to the old concentration as the right side. The iterates are the same but for the old
concentration that is added to them at the end, `iterate_sweep_add`, so all of the above holds of
them too.

This is the iteration of the first-order scheme. The rate of the limited scheme is not linear, and
nothing here says that sweeps with it converge.
-/

@[expose] public section

open Filter Matrix Topology

namespace MicroSimulator

namespace TransportGrid

variable {ι : Type*} [Fintype ι] (grid : TransportGrid ι) (Δt : ℝ) (rhs c c' : ι → ℝ)

/-- **A sweep** of the implicit solve: each site set to the value that balances it against its
neighbors as they stand. -/
noncomputable def sweep (i : ι) : ℝ :=
  (rhs i + Δt * ∑ j, grid.gain i j * c j) / (1 + Δt * grid.loss i)

/-- **The weighted size** of a field, `Σ_i (1 + Δt · loss_i) |c_i|`. -/
noncomputable def weightedSize : ℝ :=
  ∑ i, (1 + Δt * grid.loss i) * |c i|

variable {grid Δt rhs c c'}

/-- The diagonal of the implicit system is positive. -/
theorem one_add_loss_pos (Δt_nonneg : 0 ≤ Δt) (i : ι) : 0 < 1 + Δt * grid.loss i := by
  have lost := mul_nonneg Δt_nonneg (grid.loss_nonneg i)
  linarith

/-- **A sweep rests exactly at the step.** A field is left where it is by a sweep exactly when it
satisfies the implicit equation at every site. -/
theorem sweep_eq_self_iff (Δt_nonneg : 0 ≤ Δt) :
    grid.sweep Δt rhs c = c ↔ ∀ i, c i - Δt * grid.rate c 0 i = rhs i := by
  constructor
  · intro rests i
    have diagonal_pos := grid.one_add_loss_pos Δt_nonneg i
    have at_site := congrFun rests i
    unfold sweep at at_site
    rw [div_eq_iff diagonal_pos.ne'] at at_site
    rw [grid.rate_eq]
    simp only [Pi.zero_apply, add_zero]
    linarith
  · intro solves
    funext i
    have diagonal_pos := grid.one_add_loss_pos Δt_nonneg i
    have at_site := solves i
    rw [grid.rate_eq] at at_site
    simp only [Pi.zero_apply, add_zero] at at_site
    unfold sweep
    rw [div_eq_iff diagonal_pos.ne']
    linarith

/-- **Sweeping the change of a field is sweeping the field.** The right side for the change is what
the step leaves of the field that it starts from. -/
theorem sweep_add (Δt_nonneg : 0 ≤ Δt) (δ : ι → ℝ) :
    grid.sweep Δt rhs (c + δ) =
      c + grid.sweep Δt (fun i => rhs i - (c i - Δt * grid.rate c 0 i)) δ := by
  funext i
  have diagonal_pos := grid.one_add_loss_pos Δt_nonneg i
  simp only [sweep, Pi.add_apply, grid.rate_eq, Pi.zero_apply, add_zero, mul_add,
    Finset.sum_add_distrib]
  rw [div_eq_iff diagonal_pos.ne', add_mul, div_mul_cancel₀ _ diagonal_pos.ne']
  ring

/-- **So it is after any number of sweeps.** From no change, the sweeps of the change stay those of
the field less the field that the step starts from. -/
theorem iterate_sweep_add (Δt_nonneg : 0 ≤ Δt) (n : ℕ) :
    (grid.sweep Δt rhs)^[n] c =
      c + (grid.sweep Δt fun i => rhs i - (c i - Δt * grid.rate c 0 i))^[n] 0 := by
  induction n with
  | zero => simp
  | succ n same => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', same,
      sweep_add Δt_nonneg]

/-- **A sweep brings two iterates closer.** The weighted size of the difference of two sweeps is
at most `Δt Σ_j (loss_j - λ_j) |c_j - c'_j|`. -/
theorem weightedSize_sweep_sub_le (Δt_nonneg : 0 ≤ Δt) :
    grid.weightedSize Δt (fun i => grid.sweep Δt rhs c i - grid.sweep Δt rhs c' i) ≤
      Δt * ∑ j, (grid.loss j - grid.lam j) * |c j - c' j| := by
  have difference : ∀ i, (1 + Δt * grid.loss i) *
      |grid.sweep Δt rhs c i - grid.sweep Δt rhs c' i| =
      Δt * |∑ j, grid.gain i j * (c j - c' j)| := by
    intro i
    have diagonal_pos := grid.one_add_loss_pos Δt_nonneg i
    have subtracted : grid.sweep Δt rhs c i - grid.sweep Δt rhs c' i =
        Δt * (∑ j, grid.gain i j * (c j - c' j)) / (1 + Δt * grid.loss i) := by
      unfold sweep
      rw [← sub_div]
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [subtracted, abs_div, abs_of_pos diagonal_pos, mul_div_cancel₀ _ diagonal_pos.ne', abs_mul,
      abs_of_nonneg Δt_nonneg]
  have row_bound : ∀ i, |∑ j, grid.gain i j * (c j - c' j)| ≤
      ∑ j, grid.gain i j * |c j - c' j| := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (grid.gain_nonneg i j)]
  unfold weightedSize
  simp only [difference]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ Δt_nonneg
  calc ∑ i, |∑ j, grid.gain i j * (c j - c' j)|
      ≤ ∑ i, ∑ j, grid.gain i j * |c j - c' j| := Finset.sum_le_sum fun i _ => row_bound i
    _ = ∑ j, ∑ i, grid.gain i j * |c j - c' j| := Finset.sum_comm
    _ = ∑ j, (grid.loss j - grid.lam j) * |c j - c' j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, grid.sum_gain]

/-- **Sweeps contract.** For any `L` that bounds the loss of every site, a sweep brings two
iterates closer by the factor `ρ = Δt L / (1 + Δt L)` in the weighted size. -/
theorem weightedSize_sweep_sub_le_mul (Δt_nonneg : 0 ≤ Δt) {L : ℝ}
    (bounded : ∀ i, grid.loss i ≤ L) :
    grid.weightedSize Δt (fun i => grid.sweep Δt rhs c i - grid.sweep Δt rhs c' i) ≤
      Δt * L / (1 + Δt * L) * grid.weightedSize Δt (fun i => c i - c' i) := by
  refine (weightedSize_sweep_sub_le Δt_nonneg).trans ?_
  unfold weightedSize
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have loss_nonneg := grid.loss_nonneg j
  have lam_nonneg := grid.lam_nonneg j
  have L_nonneg : 0 ≤ L := loss_nonneg.trans (bounded j)
  have denominator_pos : 0 < 1 + Δt * L := by
    have scaled := mul_nonneg Δt_nonneg L_nonneg
    linarith
  have factor : Δt * (grid.loss j - grid.lam j) ≤
      Δt * L / (1 + Δt * L) * (1 + Δt * grid.loss j) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ denominator_pos]
    have scaled_loss := mul_le_mul_of_nonneg_left (bounded j) Δt_nonneg
    have scaled_lam := mul_nonneg Δt_nonneg lam_nonneg
    nlinarith [mul_nonneg Δt_nonneg loss_nonneg, mul_nonneg Δt_nonneg L_nonneg]
  have size_nonneg := abs_nonneg (c j - c' j)
  calc Δt * ((grid.loss j - grid.lam j) * |c j - c' j|)
      = Δt * (grid.loss j - grid.lam j) * |c j - c' j| := by ring
    _ ≤ Δt * L / (1 + Δt * L) * (1 + Δt * grid.loss j) * |c j - c' j| :=
        mul_le_mul_of_nonneg_right factor size_nonneg
    _ = Δt * L / (1 + Δt * L) * ((1 + Δt * grid.loss j) * |c j - c' j|) := by ring

/-- **The factor of contraction is less than one.** -/
theorem contraction_lt_one (Δt_nonneg : 0 ≤ Δt) {L : ℝ} (L_nonneg : 0 ≤ L) :
    Δt * L / (1 + Δt * L) < 1 := by
  have scaled := mul_nonneg Δt_nonneg L_nonneg
  rw [div_lt_one (by linarith)]
  linarith

/-- **There is exactly one backward Euler step**, at any step length and any loss rate. -/
theorem existsUnique_isBackwardEuler (Δt_nonneg : 0 ≤ Δt) (c s : ι → ℝ) :
    ∃! c', grid.IsBackwardEuler Δt c s c' := by
  classical
  -- a field the step matrix sends to zero is zero, because the matrix keeps signs
  have keeps : ∀ v : ι → ℝ, grid.stepMatrix Δt *ᵥ v = 0 → ∀ i, 0 ≤ v i := fun v sent =>
    nonneg_of_mulVec_nonneg (fun i j i_ne_j => stepMatrix_off_diagonal Δt_nonneg i j i_ne_j)
      (fun j => by
        rw [sum_stepMatrix]
        have lost := mul_nonneg Δt_nonneg (grid.lam_nonneg j)
        linarith)
      fun i => (congrFun sent i).ge
  have injective : Function.Injective (grid.stepMatrix Δt).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v sent
    have sent : grid.stepMatrix Δt *ᵥ v = 0 := sent
    have sent_neg : grid.stepMatrix Δt *ᵥ (-v) = 0 := by rw [mulVec_neg, sent, neg_zero]
    funext i
    have above := keeps v sent i
    have below := keeps (-v) sent_neg i
    exact le_antisymm (neg_nonneg.mp below) above
  have step_iff : ∀ v, grid.IsBackwardEuler Δt c s v ↔
      (grid.stepMatrix Δt).mulVecLin v = fun i => c i + Δt * s i := by
    intro v
    rw [funext_iff]
    exact forall_congr' fun i => by rw [mulVecLin_apply, stepMatrix_mulVec]
  obtain ⟨c', solves⟩ := LinearMap.injective_iff_surjective.mp injective fun i => c i + Δt * s i
  exact ⟨c', (step_iff c').mpr solves, fun v v_steps =>
    injective (((step_iff v).mp v_steps).trans solves.symm)⟩

/-- **The error after `n` sweeps** is at most `ρⁿ` times the error of the start, in the weighted
size. -/
theorem weightedSize_iterate_sweep_sub_le (Δt_nonneg : 0 ≤ Δt) {L : ℝ} (L_nonneg : 0 ≤ L)
    (bounded : ∀ i, grid.loss i ≤ L) (rests : grid.sweep Δt rhs c' = c') (n : ℕ) :
    grid.weightedSize Δt (fun i => (grid.sweep Δt rhs)^[n] c i - c' i) ≤
      (Δt * L / (1 + Δt * L)) ^ n * grid.weightedSize Δt (fun i => c i - c' i) := by
  induction n with
  | zero => simp
  | succ n so_far =>
    have factor_nonneg : 0 ≤ Δt * L / (1 + Δt * L) := by positivity
    have step := weightedSize_sweep_sub_le_mul (rhs := rhs) (c := (grid.sweep Δt rhs)^[n] c)
      (c' := c') Δt_nonneg bounded
    rw [rests] at step
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact step.trans (mul_le_mul_of_nonneg_left so_far factor_nonneg)

/-- **The sweeps converge to the backward Euler step** from any start. -/
theorem tendsto_iterate_sweep (Δt_nonneg : 0 ≤ Δt) {c₀ s start : ι → ℝ}
    (step : grid.IsBackwardEuler Δt c₀ s c') :
    Tendsto (fun n => (grid.sweep Δt fun i => c₀ i + Δt * s i)^[n] start) atTop (𝓝 c') := by
  have rests : grid.sweep Δt (fun i => c₀ i + Δt * s i) c' = c' :=
    (sweep_eq_self_iff Δt_nonneg).mpr step
  -- the sum of the losses bounds each of them
  set L := ∑ i, grid.loss i
  have L_nonneg : 0 ≤ L := Finset.sum_nonneg fun i _ => grid.loss_nonneg i
  have bounded : ∀ i, grid.loss i ≤ L := fun i =>
    Finset.single_le_sum (fun j _ => grid.loss_nonneg j) (Finset.mem_univ i)
  set ρ := Δt * L / (1 + Δt * L)
  have ρ_nonneg : 0 ≤ ρ := by positivity
  have vanishes : Tendsto
      (fun n => ρ ^ n * grid.weightedSize Δt fun i => start i - c' i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ρ_nonneg
      (contraction_lt_one Δt_nonneg L_nonneg)).mul_const
        (grid.weightedSize Δt fun i => start i - c' i)
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) vanishes
  refine le_trans ?_ (weightedSize_iterate_sweep_sub_le Δt_nonneg L_nonneg bounded rests n)
  -- the error at one site is at most its weighted size, as each weight is at least one
  have weight : ∀ j, 1 ≤ 1 + Δt * grid.loss j := fun j => by
    have lost := mul_nonneg Δt_nonneg (grid.loss_nonneg j)
    linarith
  rw [Real.dist_eq]
  refine le_trans (le_mul_of_one_le_left (abs_nonneg _) (weight i)) ?_
  exact Finset.single_le_sum (f := fun j => (1 + Δt * grid.loss j) *
      |(grid.sweep Δt fun i => c₀ i + Δt * s i)^[n] start j - c' j|)
    (fun j _ => mul_nonneg (zero_le_one.trans (weight j)) (abs_nonneg _)) (Finset.mem_univ i)

end TransportGrid

end MicroSimulator
