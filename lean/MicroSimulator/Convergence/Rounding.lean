module

public import MicroSimulator.Convergence.Record /- Record.residual -/

/-!
# What rounding leaves of a step

A run stores its numbers in binary32, each within a share `u = 2⁻²⁴` of what it stands for. However
long a solve goes on, the numbers that it stores therefore leave a residual. This module says how
large that is at most, for the three solves of a step.

A step of the signals over the time `Δt` leaves at most `u (1 + 2 Δt Λ) A`, by amount, where `A` is
the amount of the signal and `Λ` the greatest share of a site's content that leaves it in a unit of
time, `TransportGrid.sum_abs_round_le`. The theorem on runs allows a residual of `Δt d` for an error
`d`, so it holds of a run that is rounded where

  `u (1 / Δt + 2 Λ) A ≤ d`,

`Model.Record.sum_abs_residual_round_le`. The number `Λ` contains `2 D / h²` for each axis. So
neither the step nor the spacing may be too small, for a given `u`. The theorem asks that both be
small, and for any error that one may ask for there is a `u` that leaves room between the two
bounds, `exists_precision`. For the `u` of binary32 there need not be.

The step of the cells leaves at most `u` times the size of their numbers, `norm_round_sub_le`, which
has to be at most `Δt d` as well. The balance of the forces on the fluid is not divided by a step.
Its residual at a face is at most `u` times the sum of the sizes of the terms of its row,
`abs_mulVec_round_le`, and these grow as `1 / h²`.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)
open scoped Matrix

namespace MicroSimulator

/-- **Numbers rounded** to within the share `u` of their size. -/
def IsRounded {ι : Type*} (u : ℝ) (c c' : ι → ℝ) : Prop :=
  ∀ i, |c' i - c i| ≤ u * |c i|

section Rows

variable {ι κ : Type*} [Fintype ι] {u : ℝ} {c c' : ι → ℝ}

/-- **What rounding changes in a row** of a system of equations. -/
theorem abs_mulVec_round_le (A : Matrix κ ι ℝ) (rounded : IsRounded u c c') (i : κ) :
    |(A *ᵥ c') i - (A *ᵥ c) i| ≤ u * ∑ j, |A i j| * |c j| := by
  rw [← Pi.sub_apply, ← Matrix.mulVec_sub, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, Pi.sub_apply, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (rounded j) (abs_nonneg _)

/-- What it changes in the greatest of the numbers. -/
theorem norm_round_sub_le (u_nonneg : 0 ≤ u) (rounded : IsRounded u c c') :
    ‖c' - c‖ ≤ u * ‖c‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (rounded i).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm c i) u_nonneg)

end Rows

namespace TransportGrid

variable {ι : Type*} [Fintype ι] (grid : TransportGrid ι)

/-- What leaves a site for the others is a part of what it loses. -/
theorem sum_gain_le_loss (j : ι) : ∑ i, grid.gain i j ≤ grid.loss j := by
  unfold gain loss
  refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (le_add_of_nonneg_right (grid.lam_nonneg j))
  rw [grid.k_symm i j]

/-- **What rounding leaves of a step of the signals**, by amount, where no site loses more than the
share `Λ` of its content in a unit of time. -/
theorem sum_abs_round_le {u Δt Λ : ℝ} (Δt_nonneg : 0 ≤ Δt) (u_nonneg : 0 ≤ u)
    (loss_le : ∀ i, grid.loss i ≤ Λ) {c c' : ι → ℝ} (rounded : IsRounded u c c') (s : ι → ℝ) :
    ∑ i, |c' i - Δt * grid.rate c' s i - (c i - Δt * grid.rate c s i)| ≤
      u * (1 + 2 * Δt * Λ) * ∑ i, |c i| := by
  have each (i : ι) : |c' i - Δt * grid.rate c' s i - (c i - Δt * grid.rate c s i)| ≤
      u * ((1 + Δt * grid.loss i) * |c i| + Δt * ∑ j, grid.gain i j * |c j|) := by
    have split : c' i - Δt * grid.rate c' s i - (c i - Δt * grid.rate c s i) =
        (1 + Δt * grid.loss i) * (c' i - c i) - Δt * ∑ j, grid.gain i j * (c' j - c j) := by
      rw [grid.rate_eq, grid.rate_eq]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have own : 0 ≤ 1 + Δt * grid.loss i := by
      have := mul_nonneg Δt_nonneg (grid.loss_nonneg i)
      linarith
    rw [split]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg own, abs_mul, abs_of_nonneg Δt_nonneg]
    have first := mul_le_mul_of_nonneg_left (rounded i) own
    have second : |∑ j, grid.gain i j * (c' j - c j)| ≤ u * ∑ j, grid.gain i j * |c j| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg (grid.gain_nonneg i j), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (rounded j) (grid.gain_nonneg i j)
    have := mul_le_mul_of_nonneg_left second Δt_nonneg
    linarith
  refine (Finset.sum_le_sum fun i _ => each i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ u_nonneg
  have lost : ∑ i, (1 + Δt * grid.loss i) * |c i| ≤ (1 + Δt * Λ) * ∑ i, |c i| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left (loss_le i) Δt_nonneg) 1) (abs_nonneg _)
  have gained : ∑ i, ∑ j, grid.gain i j * |c j| ≤ Λ * ∑ i, |c i| := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ((grid.sum_gain_le_loss j).trans (loss_le j)) (abs_nonneg _)
  have := mul_le_mul_of_nonneg_left gained Δt_nonneg
  linarith

end TransportGrid

/-- **Numbers that are precise enough leave room** for a grid and a step as fine as one likes. For
every bound `d` on their sizes and on the error, and all constants of the model, there is a
precision `u` and some step and spacing below `d` at which rounding costs no more than `d`. -/
theorem exists_precision {d : ℝ} (d_pos : 0 < d) (D A : ℝ) : ∃ u > 0, ∃ Δt > 0, ∃ h > 0,
    Δt ≤ d ∧ h ≤ d ∧ u * (1 / Δt + 2 * (D / h ^ 2)) * A ≤ d := by
  let K : ℝ := |(1 / d + 2 * (D / d ^ 2)) * A| + 1
  have K_pos : 0 < K := by positivity
  refine ⟨d / K, by positivity, d, d_pos, d, d_pos, le_rfl, le_rfl, ?_⟩
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ K_pos]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    d_pos.le

namespace Model.Record

variable {model : Model} {start : model.State} {g : FluidGrid ℝ}

/-- **A run that rounds its concentrations** satisfies the condition on the steps of a run, `IsRun`,
at the sites, where `u (1 / Δt + 2 Λ) A` is a part of the error `d` and the solve before rounding
leaves the rest. The concentrations `c'` are those before the step `n + 1` is rounded. -/
theorem sum_abs_residual_round_le (record : Record start g)
    {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {Δt u Λ A d d' : ℝ}
    (h_pos : ∀ a, 0 < g.h a) (Δt_pos : 0 < Δt) (u_nonneg : 0 ≤ u) {n : ℕ}
    {k : Fin model.names.signals}
    (upwind : ∀ i j, record.φ n k i j = record.c (n + 1) k i)
    (loss_le : ∀ i, (record.grid n k).loss i ≤ Λ) {c' : g.FluidSite → ℝ}
    (rounded : IsRounded u c' (record.c (n + 1) k))
    (amount : (∏ a, g.h a) * ∑ i, |c' i| ≤ A) (Λ_nonneg : 0 ≤ Λ)
    (solved : (∏ a, g.h a) * ∑ i, |c' i - Δt * (record.grid n k).rate c' 0 i -
      (record.c n k i + Δt * (record.made n k i + ∑ s, sideFeed (record.D n k i) g.h
        (g.sideVelocity (record.U n) i) (portLevel model.device.reservoirs.behind (record.ℓ n k)
          (record.b n k)) (behind i) s))| ≤ Δt * d')
    (room : d' + u * (1 / Δt + 2 * Λ) * A ≤ d) :
    (∏ a, g.h a) * ∑ i, |record.residual behind Δt n k i| ≤ Δt * d := by
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have scheme (i : g.FluidSite) : (record.grid n k).limitedRate (record.φ n k)
      (record.c (n + 1) k) 0 i = (record.grid n k).rate (record.c (n + 1) k) 0 i := by
    unfold TransportGrid.limitedRate TransportGrid.limitedFlux
    simp only [upwind]
    rfl
  have off := mul_le_mul_of_nonneg_left
    ((record.grid n k).sum_abs_round_le Δt_pos.le u_nonneg loss_le rounded 0) V_pos.le
  have share : 0 ≤ u * (1 + 2 * Δt * Λ) := by positivity
  have small : (∏ a, g.h a) * (u * (1 + 2 * Δt * Λ) * ∑ i, |c' i|) ≤
      Δt * (u * (1 / Δt + 2 * Λ) * A) := by
    refine (mul_left_comm _ _ _).trans_le ((mul_le_mul_of_nonneg_left amount share).trans_eq ?_)
    field_simp
  refine le_trans ?_ ((add_le_add solved (off.trans small)).trans ?_)
  · rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) V_pos.le
    unfold residual
    rw [scheme]
    refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
    ring
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left room Δt_pos.le

end Model.Record

end MicroSimulator
