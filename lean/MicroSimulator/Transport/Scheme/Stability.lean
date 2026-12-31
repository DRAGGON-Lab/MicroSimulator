module

public import MicroSimulator.Transport.Scheme.TimeStep /- IsBackwardEuler -/
public import Mathlib.Analysis.Complex.Exponential /- Real.add_one_le_exp -/
public import Mathlib.Analysis.InnerProductSpace.PiL2 /- EuclideanSpace -/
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

The same factor bounds the sum of the squares of the errors, `sum_sq_le_of_step`. Multiply the
equation of each site by `e_i` and add them. Two sites that exchange an amount in proportion to
their concentrations lose more squares by it than they gain, since `2 e_i e_j ≤ e_i² + e_j²`.

What they lose is at least `k_ij (e_i - e_j)²` for the conductance `k_ij` between them, and this is
worth keeping. A course that is compared with a run may miss the flux between two sites by some
`a_ij`. Divided by the spacing, such a defect has no bound as the grid becomes fine. But what it
adds to the squares is `a_ij (e_i - e_j)`, and diffusion spends all of that except `a_ij² / k_ij`.
Errors of the fluxes that are small in the mean square are therefore small in the end:
`sum_sq_le_of_defect`.

The total amount of an error, the sum of its sizes, grows in no flow at all, `sum_abs_le_of_step`,
because what a site sends to another it loses.

A flow that a solver finds is near the exact one in the mean square and not at every place, so the
theorems below hold for either way to measure an error. A `SiteNorm` is a norm on the fields of the
sites that respects size and in which a step grows by no more than that factor. `SiteNorm.largest`
is the largest value, and `SiteNorm.meanSquare` the root of the sum of the squares times the volume
of a site.

A run evaluates what cells release and take up from the concentrations before the step. If that
answers a change of the concentrations by at most `L` times the change, a step adds at most `Δt L`
times the error it was given. A step is also solved only up to a residual. Over a run these
amount to

  `|c_n - C_n| ≤ exp((L + 2 δ) n Δt) · (E + n Δt · τ)`,

`SiteNorm.sub_le_of_steps`, where `C` is any other course, `E` is how far the two are apart at the
start, and `τ` is by how much `C` and `c` together fail the equations of a step, per unit of time.
With the values of an exact solution at the sites for `C`, this turns a bound on how well the exact
solution satisfies the scheme into a bound on the error of the run (Lax and Richtmyer 1956).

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

/-- **What transport makes of the squares**: they lose what runs out of each site, what diffuses
between the sites, and what is lost. -/
theorem sum_mul_rate_le (e : ι → ℝ) :
    2 * ∑ i, e i * grid.rate e 0 i ≤ -∑ i, (grid.outflow i + 2 * grid.lam i) * e i ^ 2 -
      ∑ i, ∑ j, grid.k i j * (e i - e j) ^ 2 := by
  -- two sites that exchange an amount lose more squares by it than they gain
  have exchanged : ∑ i, e i * ∑ j, grid.gain i j * e j ≤
      1 / 2 * ∑ i, (∑ j, grid.gain i j + ∑ j, grid.gain j i) * e i ^ 2 -
        1 / 2 * ∑ i, ∑ j, grid.k i j * (e i - e j) ^ 2 := by
    have halves : ∑ i, (∑ j, grid.gain i j + ∑ j, grid.gain j i) * e i ^ 2 =
        ∑ i, ∑ j, grid.gain i j * (e i ^ 2 + e j ^ 2) := by
      simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib, mul_add]
      rw [add_right_inj, Finset.sum_comm]
    rw [halves, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have more : grid.k i j ≤ grid.gain i j := le_add_of_nonneg_right (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_right more (sq_nonneg (e i - e j))]
  have received (i : ι) : ∑ j, grid.gain j i = grid.loss i - grid.lam i := by
    simp [TransportGrid.gain, TransportGrid.loss, grid.k_symm]
  have parts : ∑ i, e i * grid.rate e 0 i =
      ∑ i, e i * ∑ j, grid.gain i j * e j - ∑ i, grid.loss i * e i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [grid.rate_eq, Pi.zero_apply]
    ring
  have kept : ∑ i, (∑ j, grid.gain i j + ∑ j, grid.gain j i) * e i ^ 2 -
      2 * ∑ i, grid.loss i * e i ^ 2 = -∑ i, (grid.outflow i + 2 * grid.lam i) * e i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [received]
    linear_combination -e i ^ 2 * grid.loss_sub_sum_gain i
  rw [parts]
  linarith

/-- What a conductance spends of a product. -/
private theorem two_mul_mul_le {x y k q : ℝ} (k_nonneg : 0 ≤ k) (q_nonneg : 0 ≤ q)
    (le : x ^ 2 ≤ k * q) : 2 * (y * x) ≤ k * y ^ 2 + q := by
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (k * y ^ 2 - q), mul_le_mul_of_nonneg_right le (sq_nonneg y)]

/-- **The squares of a step** that is also given the defect `a` of what each two sites exchange, and
`p` at each site. Diffusion between the sites spends what the defects bring, so they enter by their
squares over the conductance, `A`, and not by what they gather at a site. -/
theorem sum_sq_le_of_defect (Δt_nonneg : 0 ≤ Δt) {a A : ι → ι → ℝ} {p : ι → ℝ}
    (a_antisymm : ∀ i j, a i j = -a j i) (A_nonneg : ∀ i j, 0 ≤ A i j)
    (a_le : ∀ i j, a i j ^ 2 ≤ grid.k i j * A i j)
    (step : ∀ i, e i - Δt * grid.rate e 0 i = b i + Δt * (∑ j, a i j + p i)) :
    ∑ i, e i ^ 2 ≤ ∑ i, b i ^ 2 + Δt * (∑ i, ∑ j, A i j +
      ∑ i, (2 * (e i * p i) - (grid.outflow i + 2 * grid.lam i) * e i ^ 2)) := by
  have moved : ∑ i, e i * ∑ j, a i j = 1 / 2 * ∑ i, ∑ j, a i j * (e i - e j) := by
    have turned : ∑ i, ∑ j, a i j * e j = -∑ i, ∑ j, a i j * e i := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [a_antisymm j i]; ring
    have own : ∑ i, e i * ∑ j, a i j = ∑ i, ∑ j, a i j * e i :=
      Finset.sum_congr rfl fun i _ => by rw [mul_comm, Finset.sum_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, turned, own]
    ring
  have exchanged : ∑ i, ∑ j, a i j * (e i - e j) ≤
      ∑ i, ∑ j, grid.k i j * (e i - e j) ^ 2 + ∑ i, ∑ j, A i j := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := two_mul_mul_le (y := e i - e j) (grid.k_nonneg i j) (A_nonneg i j) (a_le i j)
    have := mul_nonneg (grid.k_nonneg i j) (sq_nonneg (e i - e j))
    linarith [A_nonneg i j]
  have given : 2 * ∑ i, e i * b i ≤ ∑ i, e i ^ 2 + ∑ i, b i ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (e i - b i)]
  have whole : ∑ i, e i ^ 2 = ∑ i, e i * b i +
      Δt * (∑ i, e i * grid.rate e 0 i + ∑ i, e i * ∑ j, a i j + ∑ i, e i * p i) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum (a := Δt)]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination e i * step i
  have energy := sum_mul_rate_le (grid := grid) e
  have total : 2 * (∑ i, e i * grid.rate e 0 i + ∑ i, e i * ∑ j, a i j + ∑ i, e i * p i) ≤
      ∑ i, ∑ j, A i j +
        ∑ i, (2 * (e i * p i) - (grid.outflow i + 2 * grid.lam i) * e i ^ 2) := by
    rw [moved, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have := mul_le_mul_of_nonneg_left total Δt_nonneg
  linarith

/-- **The squares of a step** where what is lost at a site spends what the defect `p` brings there,
which enters by its square over the loss, `P`. A part `q` of the loss that is not spent stays on the
other side. No site takes in more than `δ` on balance. -/
theorem sum_sq_le_of_losses (Δt_nonneg : 0 ≤ Δt)
    (conserves : ∀ i, -δ ≤ grid.outflow i + grid.lam i) {a A : ι → ι → ℝ} {p P q : ι → ℝ}
    (a_antisymm : ∀ i j, a i j = -a j i) (A_nonneg : ∀ i j, 0 ≤ A i j) (P_nonneg : ∀ i, 0 ≤ P i)
    (q_le : ∀ i, q i ≤ grid.lam i) (a_le : ∀ i j, a i j ^ 2 ≤ grid.k i j * A i j)
    (p_le : ∀ i, p i ^ 2 ≤ (grid.lam i - q i) * P i)
    (step : ∀ i, e i - Δt * grid.rate e 0 i = b i + Δt * (∑ j, a i j + p i)) :
    (1 - Δt * δ) * ∑ i, e i ^ 2 + Δt * ∑ i, q i * e i ^ 2 ≤
      ∑ i, b i ^ 2 + Δt * (∑ i, ∑ j, A i j + ∑ i, P i) := by
  have squares := sum_sq_le_of_defect Δt_nonneg a_antisymm A_nonneg a_le step
  have lost : ∑ i, (2 * (e i * p i) - (grid.outflow i + 2 * grid.lam i) * e i ^ 2) ≤
      ∑ i, P i + δ * ∑ i, e i ^ 2 - ∑ i, q i * e i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (conserves i) (sq_nonneg (e i))
    linarith [two_mul_mul_le (y := e i) (sub_nonneg.mpr (q_le i)) (P_nonneg i) (p_le i)]
  have := mul_le_mul_of_nonneg_left lost Δt_nonneg
  linarith

/-- **The sum of the squares of a step** is at most that of what the step was given, over the square
of `1 - Δt δ`, where no site takes in more than `δ` on balance. -/
theorem sum_sq_le_of_step (Δt_nonneg : 0 ≤ Δt) (δ_nonneg : 0 ≤ δ) (small : Δt * δ < 1)
    (conserves : ∀ i, -δ ≤ grid.outflow i + grid.lam i)
    (step : ∀ i, e i - Δt * grid.rate e 0 i = b i) :
    (1 - Δt * δ) * √(∑ i, e i ^ 2) ≤ √(∑ i, b i ^ 2) := by
  have squares := sum_sq_le_of_losses (a := 0) (A := 0) (p := 0) (P := 0) (q := 0) Δt_nonneg
    conserves (by simp) (by simp) (by simp) grid.lam_nonneg (by simp) (by simp) (b := b)
    (by simpa using step)
  have S_nonneg : 0 ≤ ∑ i, e i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have part : 0 ≤ Δt * δ := by positivity
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt S_nonneg]
  simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, mul_zero, zero_mul] at squares
  refine le_trans (mul_le_mul_of_nonneg_right ?_ S_nonneg) squares
  nlinarith

/-- **The amount of a step**, the sum of its sizes over the sites, is at most that of what the step
was given, less what is lost. What a site sends to another it loses, so this holds in any flow. -/
theorem sum_abs_add_le_of_step (Δt_nonneg : 0 ≤ Δt)
    (step : ∀ i, e i - Δt * grid.rate e 0 i = b i) :
    ∑ i, |e i| + Δt * ∑ i, grid.lam i * |e i| ≤ ∑ i, |b i| := by
  have each (i : ι) : (1 + Δt * grid.loss i) * |e i| ≤
      |b i| + Δt * ∑ j, grid.gain i j * |e j| := by
    have kept : (1 + Δt * grid.loss i) * e i = b i + Δt * ∑ j, grid.gain i j * e j := by
      have := step i
      rw [grid.rate_eq, Pi.zero_apply] at this
      linarith
    have factor : 0 ≤ 1 + Δt * grid.loss i :=
      add_nonneg zero_le_one (mul_nonneg Δt_nonneg (grid.loss_nonneg i))
    rw [← abs_of_nonneg factor, ← abs_mul, kept]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul, abs_of_nonneg Δt_nonneg]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) Δt_nonneg
    exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (grid.gain_nonneg i j)]
  have sent (j : ι) : ∑ i, grid.gain i j = grid.loss j - grid.lam j := by
    unfold gain loss
    simp only [grid.k_symm _ j, add_sub_cancel_right]
  have exchanged : ∑ i, ∑ j, grid.gain i j * |e j| =
      ∑ j, grid.loss j * |e j| - ∑ j, grid.lam j * |e j| := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, sent, sub_mul]
  have total := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i
  simp only [add_mul, one_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at total
  rw [exchanged] at total
  linarith

/-- The amount of a step is at most that of what it was given. -/
theorem sum_abs_le_of_step (Δt_nonneg : 0 ≤ Δt)
    (step : ∀ i, e i - Δt * grid.rate e 0 i = b i) : ∑ i, |e i| ≤ ∑ i, |b i| :=
  le_trans (le_add_of_nonneg_right (mul_nonneg Δt_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (grid.lam_nonneg i) (abs_nonneg _)))) (sum_abs_add_le_of_step Δt_nonneg step)

end TransportGrid

/-! ### Two ways to measure an error -/

open TransportGrid

/-- **A norm of the fields on the sites** in which a step of the scheme grows by no more than a flow
that fails to conserve volume makes it. -/
structure SiteNorm (ι : Type*) [Fintype ι] extends Seminorm ℝ (ι → ℝ) where
  /-- a field that is nowhere larger has no larger norm -/
  mono : ∀ {f g : ι → ℝ}, (∀ i, |f i| ≤ |g i|) → toSeminorm f ≤ toSeminorm g
  /-- a step gives at most what it was given, over `1 - Δt δ` -/
  stable : ∀ {grid : TransportGrid ι} {Δt δ : ℝ} {e b : ι → ℝ}, 0 ≤ Δt → 0 ≤ δ → Δt * δ < 1 →
    (∀ i, -δ ≤ grid.outflow i + grid.lam i) → (∀ i, e i - Δt * grid.rate e 0 i = b i) →
      (1 - Δt * δ) * toSeminorm e ≤ toSeminorm b

namespace SiteNorm

variable {ι : Type*} [Fintype ι] (norm : SiteNorm ι)

/-- **The size of a field.** -/
def size (f : ι → ℝ) : ℝ := norm.toSeminorm f

/-- A size is not negative. -/
theorem size_nonneg (f : ι → ℝ) : 0 ≤ norm.size f :=
  apply_nonneg _ _

/-- The size of a sum is at most that of its parts. -/
theorem size_add_le (f g : ι → ℝ) : norm.size (f + g) ≤ norm.size f + norm.size g :=
  map_add_le_add _ _ _

/-- The size of a multiple. -/
theorem size_smul (a : ℝ) (f : ι → ℝ) : norm.size (a • f) = |a| * norm.size f :=
  map_smul_eq_mul _ _ _

/-- The size of a sum of fields is at most that of all of them. -/
theorem size_sum_le {β : Type*} (s : Finset β) (f : β → ι → ℝ) :
    norm.size (∑ k ∈ s, f k) ≤ ∑ k ∈ s, norm.size (f k) :=
  Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) s f

/-- **The size of a field that is bounded by another and a number** at every site. -/
theorem size_le {f g : ι → ℝ} {A B : ℝ} (A_nonneg : 0 ≤ A) (B_nonneg : 0 ≤ B)
    (le : ∀ i, |f i| ≤ A * |g i| + B) :
    norm.size f ≤ A * norm.size g + B * norm.size 1 := by
  have most : norm.size f ≤ norm.size (A • |g| + B • (1 : ι → ℝ)) := norm.mono fun i => by
    refine (le i).trans (le_of_eq ?_)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.abs_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact (abs_of_nonneg (by positivity)).symm
  refine most.trans ((norm.size_add_le _ _).trans ?_)
  rw [size_smul, size_smul, abs_of_nonneg A_nonneg, abs_of_nonneg B_nonneg]
  gcongr
  exact norm.mono fun i => by simp

/-- The size of a field that two others and a number bound at every site. -/
theorem size_le_add {f g g' : ι → ℝ} {A A' B : ℝ} (A_nonneg : 0 ≤ A) (A'_nonneg : 0 ≤ A')
    (B_nonneg : 0 ≤ B) (le : ∀ i, |f i| ≤ A * |g i| + A' * |g' i| + B) :
    norm.size f ≤ A * norm.size g + A' * norm.size g' + B * norm.size 1 := by
  have both : norm.size (A • |g| + A' • |g'|) ≤ A * norm.size g + A' * norm.size g' := by
    refine (norm.size_add_le _ _).trans ?_
    rw [size_smul, size_smul, abs_of_nonneg A_nonneg, abs_of_nonneg A'_nonneg]
    gcongr <;> exact norm.mono fun i => by simp
  refine (norm.size_le (g := A • |g| + A' • |g'|) zero_le_one B_nonneg fun i => ?_).trans
    (by linarith)
  refine (le i).trans (add_le_add_left ?_ B)
  rw [one_mul]
  exact le_abs_self _

/-- **The largest value.** -/
noncomputable def largest (ι : Type*) [Fintype ι] : SiteNorm ι where
  toSeminorm := normSeminorm ℝ (ι → ℝ)
  mono {f g} le := (pi_norm_le_iff_of_nonneg (norm_nonneg g)).mpr fun i =>
    (le i).trans (norm_le_pi_norm g i)
  stable {grid Δt δ e b} Δt_nonneg _ small conserves step := by
    have positive : 0 < 1 - Δt * δ := by linarith
    refine (le_div_iff₀' positive).mp ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_)
    exact abs_le_of_step Δt_nonneg small conserves step (fun i => norm_le_pi_norm b i) i

/-- No value is larger. -/
theorem abs_le_size_largest (f : ι → ℝ) (i : ι) : |f i| ≤ (largest ι).size f :=
  norm_le_pi_norm f i

/-- **The mean square**, times the volume that the sites fill, for the volume `v` of each. -/
noncomputable def meanSquare (ι : Type*) [Fintype ι] (v : NNReal) : SiteNorm ι where
  toSeminorm := NNReal.sqrt v • (normSeminorm ℝ (EuclideanSpace ℝ ι)).comp
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap
  mono {f g} le := by
    refine mul_le_mul_of_nonneg_left (?_ : ‖WithLp.toLp 2 f‖ ≤ ‖WithLp.toLp 2 g‖)
      (NNReal.coe_nonneg _)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    gcongr with i
    exact le i
  stable {grid Δt δ e b} Δt_nonneg δ_nonneg small conserves step := by
    have squares := sum_sq_le_of_step Δt_nonneg δ_nonneg small conserves step
    change (1 - Δt * δ) * (_ * ‖WithLp.toLp 2 e‖) ≤ _ * ‖WithLp.toLp 2 b‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, mul_left_comm]
    simp only [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left squares (NNReal.coe_nonneg _)

/-- The mean square written out. -/
theorem size_meanSquare (v : NNReal) (f : ι → ℝ) :
    (meanSquare ι v).size f = √(v * ∑ i, f i ^ 2) := by
  change _ * ‖WithLp.toLp 2 f‖ = _
  rw [EuclideanSpace.norm_eq, Real.sqrt_mul v.coe_nonneg, Real.coe_sqrt]
  simp only [Real.norm_eq_abs, sq_abs]

/-! ### A run -/

variable {norm} {κ : Type*} {grids : ℕ → κ → TransportGrid ι} {L E τ r Δt δ : ℝ} {a : ℕ → ℝ}
  {c C ρ : ℕ → κ → ι → ℝ}

/-- **The error of a run.** Two courses `c` and `C` start within `E` of each other, and so does a
companion with the error `a`. In each step the equations hold for `c` and for `C` but for `ρ`, the
difference of what is made and of what they fail by. It answers the errors before the step by at
most `L` times as much, and `τ` besides, and so does the companion. The errors are then never larger
than `exp((L + 2 δ) n Δt) (E + n Δt τ)` after `n` steps. -/
theorem sub_le_of_steps (Δt_nonneg : 0 ≤ Δt) (L_nonneg : 0 ≤ L) (δ_nonneg : 0 ≤ δ)
    (small : Δt * δ ≤ 1 / 2) {N : ℕ}
    (conserves : ∀ n < N, ∀ k i, -δ ≤ (grids n k).outflow i + (grids n k).lam i)
    (answers : ∀ n < N, ∀ B ≤ r, a n ≤ B → (∀ k, norm.size (c n k - C n k) ≤ B) →
      a (n + 1) ≤ B + Δt * (L * B + τ) ∧ ∀ k, norm.size (ρ n k) ≤ L * B + τ)
    (steps : ∀ n < N, ∀ k i,
      (c (n + 1) k i - C (n + 1) k i) -
          Δt * (grids n k).rate (fun i => c (n + 1) k i - C (n + 1) k i) 0 i =
        (c n k i - C n k i) + Δt * ρ n k i)
    (τ_nonneg : 0 ≤ τ) (E_nonneg : 0 ≤ E) (begins : a 0 ≤ E)
    (start : ∀ k, norm.size (c 0 k - C 0 k) ≤ E)
    (stays : Real.exp ((L + 2 * δ) * (N * Δt)) * (E + N * Δt * τ) ≤ r) :
    ∀ n ≤ N, a n ≤ Real.exp ((L + 2 * δ) * (n * Δt)) * (E + n * Δt * τ) ∧
      ∀ k, norm.size (c n k - C n k) ≤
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
    have given (k : κ) :
        norm.size ((c n k - C n k) + Δt • ρ n k) ≤ (1 + Δt * L) * B + Δt * τ := by
      refine (norm.size_add_le _ _).trans ?_
      rw [size_smul, abs_of_nonneg Δt_nonneg]
      have := mul_le_mul_of_nonneg_left (made k) Δt_nonneg
      linarith [earlier k]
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
      refine ⟨le_trans ?_ most, fun k => le_trans ((le_div_iff₀' (by linarith)).mpr
        ((norm.stable Δt_nonneg δ_nonneg (by linarith) (conserves n n_lt k)
          (steps n n_lt k)).trans (given k))) most⟩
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

end SiteNorm

end MicroSimulator
