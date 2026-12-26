module

public import MicroSimulator.Transport.Scheme.TimeStep /- IsBackwardEuler -/
public import Mathlib.Analysis.Complex.Exponential /- Real.add_one_le_exp -/
public import Mathlib.Data.Fintype.Prod /- pairs of a signal and a site -/
public import Mathlib.Data.Finset.Max /- the largest error -/

/-!
# Errors do not grow with the grid

A run of the scheme makes a small error in every step. How large the error is in the end depends on
what the later steps do to it. This module proves that they do next to nothing, by a bound in which
neither the number of sites nor the spacing appears.

Let `e` be a field with `e - Δt · rate(e) = b`, and look at the site where `|e|` is largest. What
the site receives of the others is at most what they would send if they all held as much as it
does. Of its own it keeps the rest, so

  `(1 + Δt (Σ_j u_ij + λ_i)) |e_i| ≤ |b_i|`.

The sum `Σ_j u_ij` is what the flow carries out of the site on balance, the *outflow*. It is zero
where the flow conserves volume, and a flow that a solver found conserves it up to a small `δ`. The
largest error therefore grows by a factor of at most `1 / (1 - Δt δ)` in a step, however fine the
grid is: `abs_le_of_step`.

A run evaluates what cells release and take up from the concentrations before the step. If that
answers a change of the concentrations by at most `L` times the change, a step adds at most `Δt L`
times the error it was given. A step is also solved only up to a residual. Over a run these
amount to

  `|c_n - C_n| ≤ exp((L + 2 δ) n Δt) · (E + n Δt · τ)`,

`abs_sub_le_of_steps`, where `C` is any other course, `E` is how far the two are apart at the start,
and `τ` is by how much `C` and `c` together fail the equations of a step, per unit of time. With the
values of an exact solution at the sites for `C`, this turns a bound on how well the exact solution
satisfies the scheme into a bound on the error of the run (Lax and Richtmyer 1956).

What is made may also follow something that is not a signal, such as the places of the cells, which
the signals move in turn. The theorem carries the error `a` of such a *companion* along with that of
the signals. It has to grow no faster than they do, and it may do so only as long as both errors are
at most `r`, since cells answer their places at a bounded rate near a course and not everywhere.

There may be any number of signals, each on a grid of its own over the same sites, and what is made
of one may depend on all of them. The grids may change from step to step, as they do when the flow
is solved again.
-/

@[expose] public section

namespace MicroSimulator

namespace TransportGrid

variable {ι : Type*} [Fintype ι] (grid : TransportGrid ι)

/-- **The outflow of a site**, `Σ_j u_ij`: what the flow carries out of it on balance. -/
def outflow (i : ι) : ℝ := ∑ j, grid.u i j

/-- What a site loses less what it receives of others that hold as much is its outflow and its
loss rate. -/
theorem loss_sub_sum_gain (i : ι) :
    grid.loss i - ∑ j, grid.gain i j = grid.outflow i + grid.lam i := by
  unfold loss gain outflow
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [grid.u_antisymm j i]
  rcases le_total (grid.u i j) 0 with negative | positive
  · rw [max_eq_right negative, max_eq_left (neg_nonneg.mpr negative)]
    ring
  · rw [max_eq_left positive, max_eq_right (neg_nonpos.mpr positive)]
    ring

variable {grid} {Δt δ M : ℝ} {e b : ι → ℝ}

/-- **The largest value of a step** is at most that of what the step was given, over
`1 - Δt δ`, where no site takes in more than `δ` on balance. -/
theorem abs_le_of_step (Δt_nonneg : 0 ≤ Δt) (small : Δt * δ < 1)
    (conserves : ∀ i, -δ ≤ grid.outflow i + grid.lam i)
    (step : ∀ i, e i - Δt * grid.rate e 0 i = b i) (b_le : ∀ i, |b i| ≤ M) (i : ι) :
    |e i| ≤ M / (1 - Δt * δ) := by
  obtain ⟨m, -, largest⟩ :=
    Finset.exists_max_image Finset.univ (fun i => |e i|) ⟨i, Finset.mem_univ i⟩
  replace largest (j : ι) : |e j| ≤ |e m| := largest j (Finset.mem_univ j)
  refine (largest i).trans ((le_div_iff₀ (by linarith)).mpr ?_)
  have received : |∑ j, grid.gain m j * e j| ≤ (∑ j, grid.gain m j) * |e m| := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (grid.gain_nonneg m j)]
    exact mul_le_mul_of_nonneg_left (largest j) (grid.gain_nonneg m j)
  have kept : (1 + Δt * grid.loss m) * e m = b m + Δt * ∑ j, grid.gain m j * e j := by
    have := step m
    rw [grid.rate_eq, Pi.zero_apply] at this
    linarith
  have kept_le : (1 + Δt * grid.loss m) * |e m| ≤ M + Δt * ((∑ j, grid.gain m j) * |e m|) := by
    have factor : 0 ≤ 1 + Δt * grid.loss m :=
      add_nonneg zero_le_one (mul_nonneg Δt_nonneg (grid.loss_nonneg m))
    rw [← abs_of_nonneg factor, ← abs_mul, kept]
    refine (abs_add_le _ _).trans (add_le_add (b_le m) ?_)
    rw [abs_mul, abs_of_nonneg Δt_nonneg]
    exact mul_le_mul_of_nonneg_left received Δt_nonneg
  have balance := grid.loss_sub_sum_gain m
  have conserved := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (conserves m) Δt_nonneg) (abs_nonneg (e m))
  rw [← balance] at conserved
  linarith

/-! ### A run -/

variable {κ : Type*} {grids : ℕ → κ → TransportGrid ι} {L E τ r : ℝ} {a : ℕ → ℝ}
  {c C ρ : ℕ → κ → ι → ℝ}

/-- **The error of a run.** Two courses `c` and `C` start within `E` of each other, and so does a
companion with the error `a`. In each step the equations hold for `c` and for `C` but for `ρ`, the
difference of what is made and of what they fail by. It answers the errors before the step by at
most `L` times as much, and `τ` besides, and so does the companion. The errors are then never larger
than `exp((L + 2 δ) n Δt) (E + n Δt τ)` after `n` steps. -/
theorem abs_sub_le_of_steps (Δt_nonneg : 0 ≤ Δt) (L_nonneg : 0 ≤ L) (δ_nonneg : 0 ≤ δ)
    (small : Δt * δ ≤ 1 / 2) {N : ℕ}
    (conserves : ∀ n < N, ∀ k i, -δ ≤ (grids n k).outflow i + (grids n k).lam i)
    (answers : ∀ n < N, ∀ B ≤ r, a n ≤ B → (∀ k i, |c n k i - C n k i| ≤ B) →
      a (n + 1) ≤ B + Δt * (L * B + τ) ∧ ∀ k i, |ρ n k i| ≤ L * B + τ)
    (steps : ∀ n < N, ∀ k i,
      (c (n + 1) k i - C (n + 1) k i) -
          Δt * (grids n k).rate (fun i => c (n + 1) k i - C (n + 1) k i) 0 i =
        (c n k i - C n k i) + Δt * ρ n k i)
    (τ_nonneg : 0 ≤ τ) (E_nonneg : 0 ≤ E) (begins : a 0 ≤ E)
    (start : ∀ k i, |c 0 k i - C 0 k i| ≤ E)
    (stays : Real.exp ((L + 2 * δ) * (N * Δt)) * (E + N * Δt * τ) ≤ r) :
    ∀ n ≤ N, a n ≤ Real.exp ((L + 2 * δ) * (n * Δt)) * (E + n * Δt * τ) ∧
      ∀ k i, |c n k i - C n k i| ≤
        Real.exp ((L + 2 * δ) * (n * Δt)) * (E + n * Δt * τ) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨by simpa using begins, by simpa using start⟩
  | succ n before =>
    intro n_le
    have n_lt : n < N := n_le
    set B := Real.exp ((L + 2 * δ) * (n * Δt)) * (E + n * Δt * τ) with B_def
    obtain ⟨beside, earlier⟩ := before n_lt.le
    have B_nonneg : 0 ≤ B := by positivity
    have B_le : B ≤ r := by
      refine le_trans ?_ stays
      have : (n : ℝ) ≤ N := Nat.cast_le.mpr n_lt.le
      rw [B_def]
      gcongr
    obtain ⟨followed, made⟩ := answers n n_lt B B_le beside earlier
    have given (k : κ) (i : ι) :
        |(c n k i - C n k i) + Δt * ρ n k i| ≤
          (1 + Δt * L) * B + Δt * τ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg Δt_nonneg]
      have := mul_le_mul_of_nonneg_left (made k i) Δt_nonneg
      linarith [earlier k i]
    have inverse : 1 / (1 - Δt * δ) ≤ 1 + 2 * (Δt * δ) := by
      have δ_small : 0 ≤ Δt * δ := by positivity
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have growth : (1 + 2 * (Δt * δ)) * (1 + Δt * L) ≤ Real.exp ((L + 2 * δ) * Δt) := by
      have split : (L + 2 * δ) * Δt = 2 * δ * Δt + L * Δt := by ring
      rw [split, Real.exp_add]
      refine mul_le_mul ?_ ?_ (by positivity) (Real.exp_nonneg _)
      · linarith [Real.add_one_le_exp (2 * δ * Δt)]
      · linarith [Real.add_one_le_exp (L * Δt)]
    have growth' : 1 + 2 * (Δt * δ) ≤ Real.exp ((L + 2 * δ) * Δt) :=
      (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (by positivity))).trans growth
    have one_le : 1 ≤ Real.exp ((L + 2 * δ) * (n * Δt)) := Real.one_le_exp (by positivity)
    have M_nonneg : 0 ≤ (1 + Δt * L) * B + Δt * τ := by positivity
    suffices most : ((1 + Δt * L) * B + Δt * τ) / (1 - Δt * δ) ≤
        Real.exp ((L + 2 * δ) * ((n + 1 : ℕ) * Δt)) * (E + (n + 1 : ℕ) * Δt * τ) by
      refine ⟨le_trans ?_ most, fun k i => (abs_le_of_step Δt_nonneg (by linarith)
        (conserves n n_lt k) (steps n n_lt k) (given k) i).trans most⟩
      refine (followed.trans_eq (by ring)).trans (le_div_self M_nonneg (by linarith) ?_)
      linarith [mul_nonneg Δt_nonneg δ_nonneg]
    calc ((1 + Δt * L) * B + Δt * τ) / (1 - Δt * δ)
        = 1 / (1 - Δt * δ) * ((1 + Δt * L) * B + Δt * τ) := by ring
      _ ≤ (1 + 2 * (Δt * δ)) * ((1 + Δt * L) * B + Δt * τ) :=
          mul_le_mul_of_nonneg_right inverse (by positivity)
      _ = (1 + 2 * (Δt * δ)) * (1 + Δt * L) * B + (1 + 2 * (Δt * δ)) * (Δt * τ) := by ring
      _ ≤ Real.exp ((L + 2 * δ) * Δt) * B + Real.exp ((L + 2 * δ) * Δt) *
            (Real.exp ((L + 2 * δ) * (n * Δt)) * (Δt * τ)) := by
          refine add_le_add (mul_le_mul_of_nonneg_right growth B_nonneg)
            (mul_le_mul growth' ?_ (by positivity) (Real.exp_nonneg _))
          exact le_mul_of_one_le_left (by positivity) one_le
      _ = Real.exp ((L + 2 * δ) * ((n + 1 : ℕ) * Δt)) * (E + (n + 1 : ℕ) * Δt * τ) := by
          have split : (L + 2 * δ) * ((n + 1 : ℕ) * Δt) =
              (L + 2 * δ) * Δt + (L + 2 * δ) * (n * Δt) := by
            push_cast
            ring
          rw [B_def, split, Real.exp_add]
          push_cast
          ring

end TransportGrid

end MicroSimulator
