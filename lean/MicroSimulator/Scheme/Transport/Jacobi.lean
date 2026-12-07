module

public import MicroSimulator.Scheme.Transport.TimeStep /- IsBackwardEuler, gain, loss -/

/-!
# The sweep that solves an implicit step

`TimeStep` shows that a backward Euler step keeps a concentration from going negative. This
module shows that the iteration the engine uses to find that step converges to it, and how fast.

A backward Euler step is a field `c'` with `(1 + Δt · loss_i) c'_i - Δt Σ_j gain_ij c'_j = r_i`
at every site, for the right side `r = c + Δt · s`. The engine solves it by *sweeps*: from an
iterate `c` it sets each site to the value that balances it against its neighbors as they stand,

  `sweep(c)_i = (r_i + Δt Σ_j gain_ij c_j) / (1 + Δt · loss_i)`.

A field is left where it is by a sweep exactly when it is the backward Euler step.

Measure a field by the *weighted size*

  `‖c‖ = Σ_i (1 + Δt · loss_i) |c_i|`.

A sweep brings two iterates closer in that size. What the other sites receive of site `j` is what
site `j` loses to them, `Σ_i gain_ij = loss_j - λ_j`, so

  `‖sweep(c) - sweep(c')‖ ≤ Δt Σ_j (loss_j - λ_j) |c_j - c'_j| ≤ ρ ‖c - c'‖`,

with `ρ = Δt L / (1 + Δt L) < 1` for any `L` that bounds the loss of every site. So the sweeps
converge to the step from any start, the error falling by the factor `ρ` each sweep.

The factor says when the iteration is slow: `ρ` nears one as `Δt L` grows, which is a step that
carries the fastest fluid across many sites. The contraction rests on conservation, like the
positivity of the step, and it does not need the velocity field to have no divergence.

This is the iteration of the first-order scheme. For the limited scheme the engine sweeps with
the limited rate of the current iterate and takes half of each change, a map that is not linear,
and nothing here says that it converges.

The engine sweeps in `signal_crank_nicolson_jacobi`, in `cpp/cuda/kernels/signals.cu`, in
`crank_nicolson_jacobi`, in `cpp/metal/kernels/signals.metal`, and in
`signal_grid_crank_nicolson_candidate`, in `cpp/core/signals.cpp`.
-/

@[expose] public section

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

end TransportGrid

end MicroSimulator
