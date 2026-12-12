module

public import Mathlib.Algebra.BigOperators.Intervals /- Finset.sum_range_succ -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic /- ℝ as an ordered field -/

/-!
# Flow between two plates, on the grid

`PlanePoiseuille` gives the flow between two plates a distance `H` apart exactly. This module
gives the exact solution of the resolved solver's equations for it, and so how far the two are
apart.

Across the gap the grid has `N` sites of spacing `h`, with `H = N h`, and the velocity along the
channel is held at their centers, `y_j = (j + ½) h`. The momentum balance of a site is the
centered second difference,

  `μ (u_{j+1} - 2 u_j + u_{j-1}) / h² = -G`,

and a plate stands on the face beyond the first and the last site, where the no-slip condition
is held by a reflected ghost value: the value beyond the plate is the negative of the value
beside it, so that their mean, at the plate, is zero.

The second difference is exact on a parabola, so the solution is the exact profile plus a
constant, and the reflected ghost values fix the constant:

  `u_j = q(y_j) + G h² / (8μ)`,   where `q(y) = (G / 2μ) y (H - y)`.

Three consequences are the claims the engine makes for this case.

* The solver's field is the exact profile shifted by `G h² / (8μ)`: its error is the same at
  every site and falls as the square of the spacing.
* The stress the plate exerts on the fluid, from the velocity of the first site falling to zero
  over half a spacing, is `μ u_0 / (h/2) = G H / 2` exactly. The wall stresses of the discrete
  field balance its pressure forces with no error at all.
* The mean velocity is `G H² / (12μ) · (1 + 2 h² / H²)`. The conductance of the channel on the
  grid exceeds the exact one by the relative amount `2 h² / H²`, which is second-order
  convergence, and it is the same amount by which the stress `6 μ ū / H` inferred from the mean
  exceeds the wall stress.
-/

@[expose] public section

namespace MicroSimulator

/-- **The discrete profile between two plates**, `u_j = q(y_j) + G h² / (8μ)` at the site
centers `y_j = (j + ½) h` of a gap `N h`, for the exact profile `q(y) = (G / 2μ) y (N h - y)`. -/
noncomputable def discretePoiseuille (G μ h : ℝ) (N j : ℕ) : ℝ :=
  G / (2 * μ) * (((j : ℝ) + 1 / 2) * h * (N * h - ((j : ℝ) + 1 / 2) * h)) + G * h ^ 2 / (8 * μ)

/-- **The value below a site**: the site below it, or the reflected ghost value beyond the lower
plate. -/
noncomputable def discretePoiseuilleBelow (G μ h : ℝ) (N j : ℕ) : ℝ :=
  if j = 0 then -discretePoiseuille G μ h N 0 else discretePoiseuille G μ h N (j - 1)

/-- **The value above a site**: the site above it, or the reflected ghost value beyond the upper
plate. -/
noncomputable def discretePoiseuilleAbove (G μ h : ℝ) (N j : ℕ) : ℝ :=
  if j + 1 = N then -discretePoiseuille G μ h N j else discretePoiseuille G μ h N (j + 1)

variable {G μ h : ℝ} {N j : ℕ}

/-- **The discrete profile solves the discrete momentum balance** at every site, with the
reflected ghost values at the two plates. -/
theorem discretePoiseuille_momentum (μ_ne_zero : μ ≠ 0) (h_ne_zero : h ≠ 0) :
    μ * (discretePoiseuilleAbove G μ h N j - 2 * discretePoiseuille G μ h N j
      + discretePoiseuilleBelow G μ h N j) / h ^ 2 = -G := by
  unfold discretePoiseuilleAbove discretePoiseuilleBelow
  split_ifs with at_upper at_lower at_lower
  · have N_eq : (N : ℝ) = 1 := by
      rw [← at_upper, at_lower]
      norm_num
    unfold discretePoiseuille
    rw [N_eq, at_lower]
    simp only [Nat.cast_zero]
    field_simp
    ring
  · have j_pos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr at_lower
    have below : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub j_pos, Nat.cast_one]
    have N_eq : (N : ℝ) = (j : ℝ) + 1 := by
      rw [← at_upper]
      push_cast
      ring
    unfold discretePoiseuille
    rw [below, N_eq]
    field_simp
    ring
  · unfold discretePoiseuille
    rw [at_lower]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one]
    field_simp
    ring
  · have j_pos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr at_lower
    have below : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub j_pos, Nat.cast_one]
    unfold discretePoiseuille
    rw [below]
    push_cast
    field_simp
    ring

/-- **The wall stress balances the pressure exactly.** The velocity of the first site, falling to
zero over half a spacing, gives the stress `G H / 2` of the exact profile, with `H = N h`. -/
theorem discretePoiseuille_wallShear (μ_ne_zero : μ ≠ 0) (h_ne_zero : h ≠ 0) :
    μ * discretePoiseuille G μ h N 0 / (h / 2) = G * (N * h) / 2 := by
  unfold discretePoiseuille
  simp only [Nat.cast_zero]
  field_simp
  ring

/-- The sum of the exact profile's shape over the site centers. -/
private theorem sum_centers (M : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1 / 2) * (M - ((j : ℝ) + 1 / 2)) =
      M * (N : ℝ) ^ 2 / 2 - (N : ℝ) ^ 3 / 3 + (N : ℝ) / 12 := by
  induction N with
  | zero => simp
  | succ N sum =>
    rw [Finset.sum_range_succ, sum]
    push_cast
    ring

/-- **The mean velocity exceeds the exact one by the relative amount `2 h² / H²`**:
`ū = G H² / (12μ) · (1 + 2 h² / H²)` with `H = N h`. The conductance of the channel on the grid
converges at second order. -/
theorem discretePoiseuille_mean (μ_ne_zero : μ ≠ 0) (h_ne_zero : h ≠ 0) (N_pos : 0 < N) :
    (∑ j ∈ Finset.range N, discretePoiseuille G μ h N j) / N =
      G * (N * h) ^ 2 / (12 * μ) * (1 + 2 * h ^ 2 / (N * h) ^ 2) := by
  have N_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N_pos.ne'
  have shape : ∀ j : ℕ, discretePoiseuille G μ h N j =
      G * h ^ 2 / (2 * μ) * (((j : ℝ) + 1 / 2) * ((N : ℝ) - ((j : ℝ) + 1 / 2)))
        + G * h ^ 2 / (8 * μ) := by
    intro j
    unfold discretePoiseuille
    ring
  simp only [shape]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_centers, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  field_simp
  ring

/-- **The error of the discrete profile is the same at every site**, `G h² / (8μ)`. -/
theorem discretePoiseuille_sub_exact :
    discretePoiseuille G μ h N j
      - G / (2 * μ) * (((j : ℝ) + 1 / 2) * h * (N * h - ((j : ℝ) + 1 / 2) * h)) =
      G * h ^ 2 / (8 * μ) := by
  unfold discretePoiseuille
  ring

end MicroSimulator
