module

public import MicroSimulator.Flow.Kernels.Resolved.Solve.Spec /- axisForce, channelVelocity -/
public import MicroSimulator.Flow.Kernels.Resolved.BlockSystem.Bridge /- momentumMatrix,
divergenceMatrix -/
public import MicroSimulator.Flow.Scheme.Resolved.DiscretePoiseuille /- discretePoiseuille -/
public import Mathlib.Analysis.InnerProductSpace.PiL2 /- EuclideanSpace, for ‖x‖ -/

/-!
# The error of a solve, from its residual

The resolved solver stops when the residual it measures is small. This module proves how far the
answer it stops at can then be from the exact one, so that the stopping test bounds the error of
the velocity and the pressure, and states the exact answer of the fixture.

*The system.* The unknowns are a velocity `u` on the faces and a pressure `p` at the sites, the
system `A u + G p = f`, `D u = 0`, with `G = -Dᵀ`, as in `StaggeredGrid`. The *residual* of an
approximation `(u, p)` is the momentum residual `r = f - (A u + G p)` and the divergence `D u`.
Three constants of the operators enter:

* `α`, a lower bound of `A`: `α x · x ≤ x · A x` for every `x`, its least eigenvalue or less;
* `Λ`, an upper bound of `A`: `|A x| ≤ Λ |x|`;
* `β`, a lower bound of the gradient: `β |q| ≤ |Dᵀ q|` for every pressure `q`. It is positive
  only where no pressure is free, so that every site is fluid and every pocket of fluid reaches
  an open face; it is then the least singular value of `D`.

Lengths are Euclidean, `|x| = √(x · x)`, `euclid`.

*The bound.* For the exact flow `(u*, p*)` and any `(u, p)`,

  `|u - u*| ≤ |r| / α + (1 + Λ / α) |D u| / β`,
  `|p - p*| ≤ (|r| + Λ |u - u*|) / β`,

`euclid_sub_le_of_residual` and `euclid_sub_le_pressure`, and for the flows of a staggered grid
`StaggeredGrid.IsFlow.euclid_sub_le_of_residual`. The proof splits the error
`e = u - u*` into a part `w = Dᵀ y` that carries its divergence and a part `e₀ = e - w` with
none. Since `D Dᵀ` is positive definite, `y` solves `D Dᵀ y = D u`, and `|w| ≤ |D u| / β`,
`exists_lift`. The pressure does no work on `e₀`, so `e₀ · A e₀ = -e₀ · r - e₀ · A w`, and
`α |e₀| ≤ |r| + Λ |w|`. The pressure follows from `G (p - p*) = -r - A e`. Where the error has no
divergence the bound is `|r| / α`, the least eigenvalue's.

*The engine's residual.* `solve_refined` measures `r` at every face, zero where a face carries no
flow, and `-c D u` at every site, zero at a solid one, for the scale `c` of the continuity rows:
`Flow.Kernels.blockResidual` with no continuity target, `faceResidual` and `siteResidual`. It stops
when

  `√((|r|² + |c D u|²) / |f|²) ≤ τ`,

`relativeResidual`, and both parts are then at most `τ |f|`. So the answer it stops at has

  `|u - u*| ≤ (1 / α + (1 + Λ / α) / (|c| β)) τ |f|`,

`euclid_velocity_sub_le_of_stops`, with the pressure bounded in turn,
`euclid_pressure_sub_le_of_stops`. These are about the engine's own operators,
`momentumMatrix` and `divergenceMatrix` of `Flow.Kernels.Resolved.BlockSystem.Bridge`, the matrices
of the staggered grid `blockGrid`, with every weight of a face one, as on a grid that states no wall
distances.

*The block matrix.* The whole residual is that of one matrix: with
`M = [[A, -Dᵀ], [c D, 0]]`, `blockMatrix`, the engine's residual is `(f, 0) - M (u, p)`,
`sumElim_residual_eq`. The matrix has a zero column at every solid site, whose pressure no
equation reads, so it is bounded below only on the vectors an error can be: those that vanish on
the faces that carry no flow and at the solid sites, `AmongFluid`. For a lower bound `σ` of `M`
among them, `σ |x| ≤ |M x|`,

  `|(u, p) - (u*, p*)| ≤ τ |f| / σ`,

`euclid_sub_le_of_stops`, which bounds the error of the velocity and of the pressure at once
(`euclid_sub_le_of_lower` for any matrix). It holds with obstacles, where `β` is zero. With `σ`
the greatest such bound it is attained for some residual, where the bounds in `α`, `Λ`, and `β`
are not: on the channels of the fixture without obstacles they exceed it six to eight times for
the velocity and 150 to 570 times for the pressure. The contract uses `σ`.

*The constants.* Where every face's coefficient, its drag and what its walls add, is at least
`α`, so is `A`'s least eigenvalue, `coercive_of_le_coefficient`: the drag of a Brinkman medium
gives a lower bound directly. Without drag the coefficient of a face away from walls is zero, and
the constants are stated for the grid and checked by the oracle.

*The exact answer.* `channelVelocity` is the discrete profile of `DiscretePoiseuille` at unit
viscosity, `channelVelocity_eq_discretePoiseuille`, and an approximation whose residual vanishes
at every face and site is a solution, `isBlockSolution_of_residual_eq_zero`, which is how the
oracle's exact check of the residual of the profile makes it the exact flow of the fixture.
-/

@[expose] public section

namespace MicroSimulator

open Matrix

namespace Flow.Kernels

open Engine

section Euclid

variable {ι : Type*} [Fintype ι]

/-- **The Euclidean length of a vector**, `|x| = √(x · x)`. -/
noncomputable def euclid (x : ι → ℝ) : ℝ :=
  √(x ⬝ᵥ x)

/-- A vector's dot product with itself is not negative. -/
theorem dotProduct_self_nonneg' (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- A length is not negative. -/
theorem euclid_nonneg (x : ι → ℝ) : 0 ≤ euclid x :=
  Real.sqrt_nonneg _

/-- **A length squared is the dot product**, `|x| |x| = x · x`. -/
theorem euclid_mul_self (x : ι → ℝ) : euclid x * euclid x = x ⬝ᵥ x :=
  Real.mul_self_sqrt (dotProduct_self_nonneg' x)

/-- **A length is the norm of the Euclidean space.** -/
theorem euclid_eq_norm (x : ι → ℝ) : euclid x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ := by
  rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_toLp_toLp, star_trivial]
  rfl

/-- **Cauchy and Schwarz**, `|x · y| ≤ |x| |y|`. -/
theorem abs_dotProduct_le (x y : ι → ℝ) : |x ⬝ᵥ y| ≤ euclid x * euclid y := by
  have bound := abs_real_inner_le_norm (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (WithLp.toLp 2 y)
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at bound
  rwa [euclid_eq_norm, euclid_eq_norm]

/-- **The triangle inequality**, `|x + y| ≤ |x| + |y|`. -/
theorem euclid_add_le (x y : ι → ℝ) : euclid (x + y) ≤ euclid x + euclid y := by
  rw [euclid_eq_norm, euclid_eq_norm, euclid_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

/-- **A vector and its negation have one length.** -/
theorem euclid_neg (x : ι → ℝ) : euclid (-x) = euclid x := by
  rw [euclid, euclid, neg_dotProduct, dotProduct_neg, neg_neg]

/-- **A multiple's length**, `|c x| = |c| |x|`. -/
theorem euclid_smul (c : ℝ) (x : ι → ℝ) : euclid (c • x) = |c| * euclid x := by
  rw [euclid, euclid, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **A bound on squares bounds lengths**: from `x · x ≤ c² (y · y)` with `0 ≤ c`,
`|x| ≤ c |y|`. -/
theorem euclid_le_of_dotProduct_le {x : ι → ℝ} {κ : Type*} [Fintype κ] {y : κ → ℝ} {c : ℝ}
    (c_nonneg : 0 ≤ c) (squares : x ⬝ᵥ x ≤ c ^ 2 * (y ⬝ᵥ y)) : euclid x ≤ c * euclid y := by
  rw [euclid, euclid, ← Real.sqrt_sq c_nonneg, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt squares

/-- **A product bounded by its factor**: from `a e² ≤ e b` with `0 ≤ e` and `0 ≤ b`,
`a e ≤ b`. -/
theorem mul_le_of_mul_self_le {a e b : ℝ} (e_nonneg : 0 ≤ e) (b_nonneg : 0 ≤ b)
    (bound : a * (e * e) ≤ e * b) : a * e ≤ b := by
  rcases e_nonneg.eq_or_lt with e_zero | e_pos
  · rw [← e_zero, mul_zero]
    exact b_nonneg
  · have shifted : e * (a * e) ≤ e * b := by linarith [mul_comm a (e * e), mul_assoc e a e]
    exact le_of_mul_le_mul_left shifted e_pos

/-- **The length of two stacked vectors**, `|(x, y)|² = |x|² + |y|²`. -/
theorem euclid_sumElim {κ : Type*} [Fintype κ] (x : ι → ℝ) (y : κ → ℝ) :
    euclid (Sum.elim x y) = √(x ⬝ᵥ x + y ⬝ᵥ y) := by
  rw [euclid, sumElim_dotProduct_sumElim]

/-- **A part is no longer than the whole**, `|x| ≤ |(x, y)|`. -/
theorem euclid_le_euclid_sumElim_left {κ : Type*} [Fintype κ] (x : ι → ℝ) (y : κ → ℝ) :
    euclid x ≤ euclid (Sum.elim x y) := by
  rw [euclid_sumElim]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (dotProduct_self_nonneg' y))

/-- **A part is no longer than the whole**, `|y| ≤ |(x, y)|`. -/
theorem euclid_le_euclid_sumElim_right {κ : Type*} [Fintype κ] (x : ι → ℝ) (y : κ → ℝ) :
    euclid y ≤ euclid (Sum.elim x y) := by
  rw [euclid_sumElim]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (dotProduct_self_nonneg' x))

/-- **The error is at most the residual over a lower bound of the matrix**: where `M x* = b` and
`σ |e| ≤ |M e|` for the error `e = x - x*`, `|x - x*| ≤ |b - M x| / σ`. The bound is asked of the
error alone, so `M` may be singular on vectors no error can be. With `σ` the least singular value
of `M` on the vectors an error can be, the bound is attained. -/
theorem euclid_sub_le_of_lower {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ} {σ : ℝ}
    (σ_pos : 0 < σ) {b x x' : κ → ℝ} (solves : M *ᵥ x' = b)
    (lower : σ ^ 2 * ((x - x') ⬝ᵥ (x - x')) ≤ (M *ᵥ (x - x')) ⬝ᵥ (M *ᵥ (x - x'))) :
    euclid (x - x') ≤ euclid (b - M *ᵥ x) / σ := by
  have residual : b - M *ᵥ x = -(M *ᵥ (x - x')) := by
    rw [mulVec_sub, solves]
    abel
  have squares := lower
  rw [← euclid_mul_self, ← euclid_mul_self] at squares
  have bound : σ * euclid (x - x') ≤ euclid (M *ᵥ (x - x')) :=
    (mul_self_le_mul_self_iff (mul_nonneg σ_pos.le (euclid_nonneg _)) (euclid_nonneg _)).mpr
      (by nlinarith)
  rw [residual, euclid_neg, le_div_iff₀ σ_pos]
  linarith

end Euclid

section Residual

variable {φ ι : Type*} [Fintype φ] [Fintype ι] {A : Matrix φ φ ℝ} {D : Matrix ι φ ℝ}
  {α β Λ : ℝ}

/-- **The energy of `D Dᵀ`** is the squared length of the gradient, `y · D Dᵀ y = |Dᵀ y|²`. -/
theorem dotProduct_mul_transpose (y : ι → ℝ) :
    y ⬝ᵥ (D * Dᵀ) *ᵥ y = (Dᵀ *ᵥ y) ⬝ᵥ (Dᵀ *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- **A divergence is carried by a gradient no longer than it over `β`**: where
`β |q| ≤ |Dᵀ q|` for every `q`, every `d` is `D w` for a `w = Dᵀ y` with `β |w| ≤ |d|`. -/
theorem exists_lift (β_pos : 0 < β)
    (held : ∀ y, β ^ 2 * (y ⬝ᵥ y) ≤ (Dᵀ *ᵥ y) ⬝ᵥ (Dᵀ *ᵥ y)) (d : ι → ℝ) :
    ∃ w, D *ᵥ w = d ∧ β * euclid w ≤ euclid d := by
  classical
  have posDef : (D * Dᵀ).PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos
    · have hermitian := isHermitian_mul_conjTranspose_self D
      rwa [conjTranspose_eq_transpose_of_trivial] at hermitian
    · intro y y_ne_zero
      rw [star_trivial, dotProduct_mul_transpose]
      have positive : 0 < y ⬝ᵥ y :=
        lt_of_le_of_ne (dotProduct_self_nonneg' y)
          (fun zero => y_ne_zero (dotProduct_self_eq_zero.mp zero.symm))
      have lower := held y
      have β_sq_pos : 0 < β ^ 2 := by positivity
      nlinarith
  have unit : IsUnit (D * Dᵀ).det := isUnit_iff_ne_zero.mpr posDef.det_pos.ne'
  set y := (D * Dᵀ)⁻¹ *ᵥ d with y_def
  have solves : (D * Dᵀ) *ᵥ y = d := by
    rw [y_def, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
  refine ⟨Dᵀ *ᵥ y, by rw [mulVec_mulVec, solves], ?_⟩
  set w := Dᵀ *ᵥ y
  have energy : w ⬝ᵥ w = y ⬝ᵥ d := by rw [← solves, dotProduct_mul_transpose]
  have schwarz := le_trans (le_abs_self _) (abs_dotProduct_le y d)
  have lower := held y
  rw [← euclid_mul_self w] at energy lower
  rw [← euclid_mul_self y] at lower
  have y_nonneg := euclid_nonneg y
  have d_nonneg := euclid_nonneg d
  have w_nonneg := euclid_nonneg w
  have y_bound : β ^ 2 * euclid y ≤ euclid d :=
    mul_le_of_mul_self_le y_nonneg d_nonneg (by linarith)
  have squares : (β * euclid w) * (β * euclid w) ≤ euclid d * euclid d := by
    have step : β ^ 2 * (euclid w * euclid w) ≤ β ^ 2 * (euclid y * euclid d) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β)
    nlinarith
  exact (mul_self_le_mul_self_iff (mul_nonneg β_pos.le w_nonneg) d_nonneg).mpr squares

/-- **The pressure does no work on a field with no divergence**, `v · G q = 0` for `D v = 0`. -/
theorem dotProduct_gradient_eq_zero {v : φ → ℝ} (no_divergence : D *ᵥ v = 0) (q : ι → ℝ) :
    v ⬝ᵥ (-Dᵀ) *ᵥ q = 0 := by
  rw [neg_mulVec, dotProduct_neg, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec,
    no_divergence, dotProduct_zero, neg_zero]

/-- **The error of the velocity is bounded by the residual.** For the exact flow `(u*, p*)` of
`A u + G p = f`, `D u = 0`, with `G = -Dᵀ`, and any `(u, p)`,
`|u - u*| ≤ |r| / α + (1 + Λ / α) |D u| / β` for the momentum residual `r = f - (A u + G p)`,
where `α x · x ≤ x · A x`, `|A x| ≤ Λ |x|`, and `β |q| ≤ |Dᵀ q|`. -/
theorem euclid_sub_le_of_residual (α_pos : 0 < α) (β_pos : 0 < β) (Λ_nonneg : 0 ≤ Λ)
    (coercive : ∀ x, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x)
    (bounded : ∀ x, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ Λ ^ 2 * (x ⬝ᵥ x))
    (held : ∀ y, β ^ 2 * (y ⬝ᵥ y) ≤ (Dᵀ *ᵥ y) ⬝ᵥ (Dᵀ *ᵥ y))
    {f u' : φ → ℝ} {p' : ι → ℝ} (momentum : A *ᵥ u' + (-Dᵀ) *ᵥ p' = f)
    (incompressible : D *ᵥ u' = 0) (u : φ → ℝ) (p : ι → ℝ) :
    euclid (u - u') ≤
      euclid (f - (A *ᵥ u + (-Dᵀ) *ᵥ p)) / α + (1 + Λ / α) * (euclid (D *ᵥ u) / β) := by
  set r := f - (A *ᵥ u + (-Dᵀ) *ᵥ p) with r_def
  obtain ⟨w, lifts, w_short⟩ := exists_lift β_pos held (D *ᵥ u)
  set e := u - u' - w with e_def
  have no_divergence : D *ᵥ e = 0 := by
    rw [e_def, mulVec_sub, mulVec_sub, incompressible, lifts]
    abel
  have balance : A *ᵥ e = -r - (-Dᵀ) *ᵥ (p - p') - A *ᵥ w := by
    rw [e_def, r_def, mulVec_sub, mulVec_sub, mulVec_sub, ← momentum]
    abel
  have energy : e ⬝ᵥ A *ᵥ e = -(e ⬝ᵥ r) - e ⬝ᵥ A *ᵥ w := by
    rw [balance, dotProduct_sub, dotProduct_sub, dotProduct_neg,
      dotProduct_gradient_eq_zero no_divergence]
    ring
  have along_r := le_trans (neg_le_abs _) (abs_dotProduct_le e r)
  have along_w := le_trans (neg_le_abs _) (abs_dotProduct_le e (A *ᵥ w))
  have stretched : euclid (A *ᵥ w) ≤ Λ * euclid w := euclid_le_of_dotProduct_le Λ_nonneg (bounded w)
  have lower := coercive e
  rw [← euclid_mul_self e] at lower
  have e_nonneg := euclid_nonneg e
  have e_bound : α * euclid e ≤ euclid r + Λ * euclid w := by
    refine mul_le_of_mul_self_le e_nonneg ?_ ?_
    · exact add_nonneg (euclid_nonneg r) (mul_nonneg Λ_nonneg (euclid_nonneg w))
    · have product := mul_le_mul_of_nonneg_left stretched e_nonneg
      nlinarith
  have split : u - u' = e + w := by rw [e_def]; abel
  have triangle := euclid_add_le e w
  rw [← split] at triangle
  have w_bound : euclid w ≤ euclid (D *ᵥ u) / β := by
    rw [le_div_iff₀ β_pos]
    linarith
  have e_le : euclid e ≤ euclid r / α + Λ / α * euclid w := by
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ α_pos]
    linarith
  have ratio_nonneg : 0 ≤ Λ / α := div_nonneg Λ_nonneg α_pos.le
  have scaled := mul_le_mul_of_nonneg_left w_bound ratio_nonneg
  calc euclid (u - u') ≤ euclid e + euclid w := triangle
    _ ≤ euclid r / α + Λ / α * (euclid (D *ᵥ u) / β) + euclid (D *ᵥ u) / β := by linarith
    _ = euclid r / α + (1 + Λ / α) * (euclid (D *ᵥ u) / β) := by ring

/-- **The error of the pressure is bounded by the residual.** For the exact flow `(u*, p*)` and
any `(u, p)`, `|p - p*| ≤ (|r| + Λ |u - u*|) / β`, where `|A x| ≤ Λ |x|` and
`β |q| ≤ |Dᵀ q|`. -/
theorem euclid_sub_le_pressure (β_pos : 0 < β) (Λ_nonneg : 0 ≤ Λ)
    (bounded : ∀ x, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ Λ ^ 2 * (x ⬝ᵥ x))
    (held : ∀ y, β ^ 2 * (y ⬝ᵥ y) ≤ (Dᵀ *ᵥ y) ⬝ᵥ (Dᵀ *ᵥ y))
    {f u' : φ → ℝ} {p' : ι → ℝ} (momentum : A *ᵥ u' + (-Dᵀ) *ᵥ p' = f) (u : φ → ℝ)
    (p : ι → ℝ) :
    euclid (p - p') ≤ (euclid (f - (A *ᵥ u + (-Dᵀ) *ᵥ p)) + Λ * euclid (u - u')) / β := by
  set r := f - (A *ᵥ u + (-Dᵀ) *ᵥ p) with r_def
  have balance : Dᵀ *ᵥ (p - p') = r + A *ᵥ (u - u') := by
    rw [r_def, mulVec_sub, mulVec_sub, ← momentum, neg_mulVec, neg_mulVec]
    abel
  have lower : β * euclid (p - p') ≤ euclid (Dᵀ *ᵥ (p - p')) := by
    have squares := held (p - p')
    rw [← euclid_mul_self, ← euclid_mul_self] at squares
    exact (mul_self_le_mul_self_iff (mul_nonneg β_pos.le (euclid_nonneg _))
      (euclid_nonneg _)).mpr (by nlinarith)
  have stretched : euclid (A *ᵥ (u - u')) ≤ Λ * euclid (u - u') :=
    euclid_le_of_dotProduct_le Λ_nonneg (bounded _)
  have triangle := euclid_add_le r (A *ᵥ (u - u'))
  rw [← balance] at triangle
  rw [le_div_iff₀ β_pos]
  linarith

/-- **The error of a solve that stops**: where both parts of the residual are at most `ρ`, the
momentum residual `r` and the scaled divergence `c D u` with `c ≠ 0`,
`|u - u*| ≤ (1 / α + (1 + Λ / α) / (|c| β)) ρ`. -/
theorem euclid_sub_le_of_parts (α_pos : 0 < α) (β_pos : 0 < β) (Λ_nonneg : 0 ≤ Λ)
    (coercive : ∀ x, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x)
    (bounded : ∀ x, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ Λ ^ 2 * (x ⬝ᵥ x))
    (held : ∀ y, β ^ 2 * (y ⬝ᵥ y) ≤ (Dᵀ *ᵥ y) ⬝ᵥ (Dᵀ *ᵥ y))
    {f u' : φ → ℝ} {p' : ι → ℝ} (momentum : A *ᵥ u' + (-Dᵀ) *ᵥ p' = f)
    (incompressible : D *ᵥ u' = 0) (u : φ → ℝ) (p : ι → ℝ) {c ρ : ℝ} (c_ne_zero : c ≠ 0)
    (momentum_small : euclid (f - (A *ᵥ u + (-Dᵀ) *ᵥ p)) ≤ ρ)
    (continuity_small : euclid (c • D *ᵥ u) ≤ ρ) :
    euclid (u - u') ≤ (1 / α + (1 + Λ / α) / (|c| * β)) * ρ := by
  have bound := euclid_sub_le_of_residual α_pos β_pos Λ_nonneg coercive bounded held momentum
    incompressible u p
  rw [euclid_smul] at continuity_small
  have c_pos : 0 < |c| := abs_pos.mpr c_ne_zero
  have divergence_small : euclid (D *ᵥ u) / β ≤ ρ / (|c| * β) := by
    rw [div_le_div_iff₀ β_pos (mul_pos c_pos β_pos)]
    nlinarith
  have factor_nonneg : 0 ≤ 1 + Λ / α := by
    have := div_nonneg Λ_nonneg α_pos.le
    linarith
  have first : euclid (f - (A *ᵥ u + (-Dᵀ) *ᵥ p)) / α ≤ ρ / α :=
    div_le_div_of_nonneg_right momentum_small α_pos.le
  have second := mul_le_mul_of_nonneg_left divergence_small factor_nonneg
  calc euclid (u - u') ≤ ρ / α + (1 + Λ / α) * (ρ / (|c| * β)) := by linarith
    _ = (1 / α + (1 + Λ / α) / (|c| * β)) * ρ := by ring

omit [Fintype φ] in
/-- **On a staggered grid, the error of the velocity is bounded by the residual**:
`|u - u*| ≤ |f - (A u + G p)| / α + (1 + Λ / α) |D u| / β` for a flow `(u*, p*)` of the grid. -/
theorem _root_.MicroSimulator.StaggeredGrid.IsFlow.euclid_sub_le_of_residual [Fintype φ]
    {grid : StaggeredGrid φ ι} {f u' : φ → ℝ} {p' : ι → ℝ} (flow : grid.IsFlow f u' p')
    (α_pos : 0 < α) (β_pos : 0 < β) (Λ_nonneg : 0 ≤ Λ)
    (coercive : ∀ x, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ grid.A *ᵥ x)
    (bounded : ∀ x, (grid.A *ᵥ x) ⬝ᵥ (grid.A *ᵥ x) ≤ Λ ^ 2 * (x ⬝ᵥ x))
    (held : ∀ y, β ^ 2 * (y ⬝ᵥ y) ≤ (grid.Dᵀ *ᵥ y) ⬝ᵥ (grid.Dᵀ *ᵥ y)) (u : φ → ℝ) (p : ι → ℝ) :
    euclid (u - u') ≤
      euclid (f - (grid.A *ᵥ u + grid.G *ᵥ p)) / α + (1 + Λ / α) * (euclid (grid.D *ᵥ u) / β) :=
  Flow.Kernels.euclid_sub_le_of_residual α_pos β_pos Λ_nonneg coercive bounded held
    flow.momentum flow.incompressible u p

end Residual

section Engine

open Flow.Kernels Engine

variable {grid : Grid ℝ} {active present : FaceField grid.shape Bool}
  {faceDrag : FaceField grid.shape ℝ} {fluid : SiteField grid.shape Bool} {continuityScale : ℝ}
  {forcing velocity velocity' : FaceField grid.shape ℝ}
  {pressure pressure' : SiteField grid.shape ℝ}

variable (grid active present faceDrag fluid continuityScale forcing velocity pressure) in
/-- **The momentum residual the engine measures**, on the faces of every component:
`f - (A u + G p)` at a face that carries flow, and zero at any other face. -/
noncomputable def faceResidual : AllFaces grid.shape → ℝ :=
  fun x => blockResidual grid velocity pressure active present faceDrag fluid continuityScale
    (fun _ _ => 1) forcing 0 (.inl x)

variable (grid active present faceDrag fluid continuityScale forcing velocity pressure) in
/-- **The continuity residual the engine measures**: `-c D u` at a fluid site, and zero at a
solid site. -/
noncomputable def siteResidual : grid.shape.Sites → ℝ :=
  fun t => blockResidual grid velocity pressure active present faceDrag fluid continuityScale
    (fun _ _ => 1) forcing 0 (.inr t)

variable (grid active present faceDrag fluid continuityScale forcing velocity pressure) in
/-- **The relative residual of the stopping test**,
`√((Σ_faces r² + Σ_sites r²) / Σ_faces f²)`. -/
noncomputable def relativeResidual : ℝ :=
  √((faceResidual grid active present faceDrag fluid continuityScale forcing velocity pressure ⬝ᵥ
        faceResidual grid active present faceDrag fluid continuityScale forcing velocity pressure +
      siteResidual grid active present faceDrag fluid continuityScale forcing velocity pressure ⬝ᵥ
        siteResidual grid active present faceDrag fluid continuityScale forcing velocity pressure) /
    (faceVector forcing ⬝ᵥ faceVector forcing))

variable (valid : IsMomentumInput grid active present faceDrag)

include valid in
/-- **The momentum residual is `f - (A u + G p)`** with the engine's matrices, on a velocity that
vanishes on the faces that carry no flow, for a forcing that does. -/
theorem faceResidual_eq (forcing_idle : ∀ c i, active c i = false → forcing c i = 0)
    (vanishes : ∀ c i, active c i = false → velocity c i = 0) :
    faceResidual grid active present faceDrag fluid continuityScale forcing velocity pressure =
      faceVector forcing - (momentumMatrix valid *ᵥ faceVector velocity +
        (-(divergenceMatrix grid active fluid)ᵀ) *ᵥ pressure) := by
  funext ⟨c, i⟩
  rw [Pi.sub_apply, Pi.add_apply, momentumMatrix_mulVec velocity vanishes,
    neg_transpose_divergenceMatrix_mulVec]
  by_cases carries : active c i = true
  · simp only [faceResidual, blockResidual, carries, ↓reduceIte, blockFace, faceVector]
  · have idle : active c i = false := by simpa using carries
    simp [faceResidual, blockResidual, idle, momentum, gradient, faceVector, forcing_idle c i idle]

/-- **The continuity residual is `-c D u`** with the engine's divergence matrix, on a velocity
that vanishes on the faces that carry no flow. -/
theorem siteResidual_eq (vanishes : ∀ c i, active c i = false → velocity c i = 0) :
    siteResidual grid active present faceDrag fluid continuityScale forcing velocity pressure =
      (-continuityScale) • (divergenceMatrix grid active fluid *ᵥ faceVector velocity) := by
  funext t
  rw [Pi.smul_apply, divergenceMatrix_mulVec_one velocity vanishes t, smul_eq_mul]
  by_cases fluid_t : fluid t = true
  · simp only [siteResidual, blockResidual, fluid_t, ↓reduceIte, blockSite, Pi.zero_apply]
    ring
  · have solid : fluid t = false := by simpa using fluid_t
    simp [siteResidual, blockResidual, divergence, solid]

/-- **An approximation with no residual is a solution**: a velocity that vanishes on the faces
that carry no flow, at which both parts of the residual vanish, with a pressure, solves the
engine's block system, for a forcing that vanishes on the faces that carry no flow. -/
theorem isBlockSolution_of_residual_eq_zero
    (forcing_idle : ∀ c i, active c i = false → forcing c i = 0)
    (vanishes : ∀ c i, active c i = false → velocity c i = 0)
    (no_momentum :
      faceResidual grid active present faceDrag fluid continuityScale forcing velocity pressure =
        0)
    (no_continuity :
      siteResidual grid active present faceDrag fluid continuityScale forcing velocity pressure =
        0) :
    IsBlockSolution grid active present faceDrag fluid continuityScale (fun _ _ => 1) forcing 0
      velocity pressure := by
  refine ⟨vanishes, ?_⟩
  rintro (⟨c, i⟩ | t)
  · change blockFace grid velocity pressure active present faceDrag fluid c i = forcing c i
    have row := congrFun no_momentum ⟨c, i⟩
    by_cases carries : active c i = true
    · simp only [faceResidual, blockResidual, carries, ↓reduceIte, Pi.zero_apply] at row
      linarith
    · have idle : active c i = false := by simpa using carries
      simp [blockFace, momentum, gradient, idle, forcing_idle c i idle]
  · change blockSite grid velocity fluid continuityScale (fun _ _ => 1) t = 0
    have row := congrFun no_continuity t
    by_cases fluid_t : fluid t = true
    · simp only [siteResidual, blockResidual, fluid_t, ↓reduceIte, Pi.zero_apply] at row
      linarith
    · have solid : fluid t = false := by simpa using fluid_t
      simp [blockSite, divergence, solid]

include valid in
/-- **A solution of the engine's system is a flow of its matrices**: `A u + G p = f` and
`D u = 0`, with every weight one and no continuity target, for a scale that is not zero and a
forcing that vanishes on the faces that carry no flow. -/
theorem IsBlockSolution.matrix_flow (scale_ne_zero : continuityScale ≠ 0)
    (forcing_idle : ∀ c i, active c i = false → forcing c i = 0)
    (solution : IsBlockSolution grid active present faceDrag fluid continuityScale (fun _ _ => 1)
      forcing 0 velocity pressure) :
    momentumMatrix valid *ᵥ faceVector velocity +
        (-(divergenceMatrix grid active fluid)ᵀ) *ᵥ pressure = faceVector forcing ∧
      divergenceMatrix grid active fluid *ᵥ faceVector velocity = 0 := by
  have no_momentum :
      faceResidual grid active present faceDrag fluid continuityScale forcing velocity pressure =
        0 := by
    funext ⟨c, i⟩
    have balance := solution.balance c i
    simp [faceResidual, blockResidual, balance]
  have no_continuity :
      siteResidual grid active present faceDrag fluid continuityScale forcing velocity pressure =
        0 := by
    funext t
    have conserves := solution.conserves t
    simp [siteResidual, blockResidual, conserves]
  rw [faceResidual_eq valid forcing_idle solution.idle, sub_eq_zero] at no_momentum
  rw [siteResidual_eq solution.idle, smul_eq_zero] at no_continuity
  exact ⟨no_momentum.symm, no_continuity.resolve_left (neg_ne_zero.mpr scale_ne_zero)⟩

variable {α β Λ τ : ℝ}

/-- **A solve that stops has a small residual**: where the relative residual of the stopping test
is at most `τ`, the whole residual, both parts stacked, is at most `τ |f|` long, for a forcing
that is not zero. -/
theorem euclid_residual_le_of_stops (forcing_ne_zero : faceVector forcing ≠ 0)
    (stops : relativeResidual grid active present faceDrag fluid continuityScale forcing velocity
      pressure ≤ τ) :
    euclid (Sum.elim
        (faceResidual grid active present faceDrag fluid continuityScale forcing velocity pressure)
        (siteResidual grid active present faceDrag fluid continuityScale forcing velocity
          pressure)) ≤
      τ * euclid (faceVector forcing) := by
  have force_pos : 0 < faceVector forcing ⬝ᵥ faceVector forcing :=
    lt_of_le_of_ne (dotProduct_self_nonneg' _)
      (fun zero => forcing_ne_zero (dotProduct_self_eq_zero.mp zero.symm))
  rw [euclid_sumElim, euclid, ← div_le_iff₀ (Real.sqrt_pos.mpr force_pos),
    ← Real.sqrt_div' _ force_pos.le]
  exact stops

include valid in
/-- **A solve that stops has small residuals**: where the relative residual of the stopping test
is at most `τ`, the momentum residual `f - (A u + G p)` and the scaled divergence `c D u` are each
at most `τ |f|` long, for a velocity that vanishes on the faces that carry no flow and a forcing
that does, and is not zero. -/
theorem parts_le_of_stops (forcing_idle : ∀ c i, active c i = false → forcing c i = 0)
    (forcing_ne_zero : faceVector forcing ≠ 0)
    (vanishes : ∀ c i, active c i = false → velocity c i = 0)
    (stops : relativeResidual grid active present faceDrag fluid continuityScale forcing velocity
      pressure ≤ τ) :
    euclid (faceVector forcing - (momentumMatrix valid *ᵥ faceVector velocity +
        (-(divergenceMatrix grid active fluid)ᵀ) *ᵥ pressure)) ≤
          τ * euclid (faceVector forcing) ∧
      euclid (continuityScale • divergenceMatrix grid active fluid *ᵥ faceVector velocity) ≤
        τ * euclid (faceVector forcing) := by
  set r := faceResidual grid active present faceDrag fluid continuityScale forcing velocity pressure
  set s := siteResidual grid active present faceDrag fluid continuityScale forcing velocity pressure
  have whole := euclid_residual_le_of_stops forcing_ne_zero stops
  have r_small : euclid r ≤ τ * euclid (faceVector forcing) :=
    le_trans (euclid_le_euclid_sumElim_left r s) whole
  have s_small : euclid s ≤ τ * euclid (faceVector forcing) :=
    le_trans (euclid_le_euclid_sumElim_right r s) whole
  have r_eq : r = faceVector forcing - (momentumMatrix valid *ᵥ faceVector velocity +
      (-(divergenceMatrix grid active fluid)ᵀ) *ᵥ pressure) :=
    faceResidual_eq valid forcing_idle vanishes
  have s_eq :
      s = (-continuityScale) • (divergenceMatrix grid active fluid *ᵥ faceVector velocity) :=
    siteResidual_eq vanishes
  rw [r_eq] at r_small
  rw [s_eq, neg_smul, euclid_neg] at s_small
  exact ⟨r_small, s_small⟩

include valid in
/-- **The error of the velocity a solve stops at.** For the engine's system with every weight
one and no continuity target, its exact solution `(u*, p*)`, and an approximation `(u, p)` whose
velocity vanishes on the faces that carry no flow: where the relative residual of the stopping
test is at most `τ`, `|u - u*| ≤ (1 / α + (1 + Λ / α) / (|c| β)) τ |f|`, for the constants `α`,
`Λ`, and `β` of the engine's momentum and divergence matrices. -/
theorem euclid_velocity_sub_le_of_stops (scale_ne_zero : continuityScale ≠ 0)
    (forcing_idle : ∀ c i, active c i = false → forcing c i = 0)
    (forcing_ne_zero : faceVector forcing ≠ 0)
    (solution : IsBlockSolution grid active present faceDrag fluid continuityScale (fun _ _ => 1)
      forcing 0 velocity' pressure')
    (vanishes : ∀ c i, active c i = false → velocity c i = 0)
    (α_pos : 0 < α) (β_pos : 0 < β) (Λ_nonneg : 0 ≤ Λ)
    (coercive : ∀ x, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ momentumMatrix valid *ᵥ x)
    (bounded : ∀ x, (momentumMatrix valid *ᵥ x) ⬝ᵥ (momentumMatrix valid *ᵥ x) ≤
      Λ ^ 2 * (x ⬝ᵥ x))
    (held : ∀ y, β ^ 2 * (y ⬝ᵥ y) ≤
      ((divergenceMatrix grid active fluid)ᵀ *ᵥ y) ⬝ᵥ
        ((divergenceMatrix grid active fluid)ᵀ *ᵥ y))
    (stops : relativeResidual grid active present faceDrag fluid continuityScale forcing velocity
      pressure ≤ τ) :
    euclid (faceVector velocity - faceVector velocity') ≤
      (1 / α + (1 + Λ / α) / (|continuityScale| * β)) * (τ * euclid (faceVector forcing)) := by
  obtain ⟨momentum, incompressible⟩ := solution.matrix_flow valid scale_ne_zero forcing_idle
  obtain ⟨r_small, s_small⟩ := parts_le_of_stops valid forcing_idle forcing_ne_zero vanishes stops
  exact euclid_sub_le_of_parts α_pos β_pos Λ_nonneg coercive bounded held momentum
    incompressible (faceVector velocity) pressure scale_ne_zero r_small s_small

include valid in
/-- **The error of the pressure a solve stops at.** Under the conditions of
`euclid_velocity_sub_le_of_stops`, `|p - p*| ≤ (1 + Λ K) τ |f| / β`, for the factor
`K = 1 / α + (1 + Λ / α) / (|c| β)` of the velocity's bound. -/
theorem euclid_pressure_sub_le_of_stops (scale_ne_zero : continuityScale ≠ 0)
    (forcing_idle : ∀ c i, active c i = false → forcing c i = 0)
    (forcing_ne_zero : faceVector forcing ≠ 0)
    (solution : IsBlockSolution grid active present faceDrag fluid continuityScale (fun _ _ => 1)
      forcing 0 velocity' pressure')
    (vanishes : ∀ c i, active c i = false → velocity c i = 0)
    (α_pos : 0 < α) (β_pos : 0 < β) (Λ_nonneg : 0 ≤ Λ)
    (coercive : ∀ x, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ momentumMatrix valid *ᵥ x)
    (bounded : ∀ x, (momentumMatrix valid *ᵥ x) ⬝ᵥ (momentumMatrix valid *ᵥ x) ≤
      Λ ^ 2 * (x ⬝ᵥ x))
    (held : ∀ y, β ^ 2 * (y ⬝ᵥ y) ≤
      ((divergenceMatrix grid active fluid)ᵀ *ᵥ y) ⬝ᵥ
        ((divergenceMatrix grid active fluid)ᵀ *ᵥ y))
    (stops : relativeResidual grid active present faceDrag fluid continuityScale forcing velocity
      pressure ≤ τ) :
    euclid (pressure - pressure') ≤
      (1 + Λ * (1 / α + (1 + Λ / α) / (|continuityScale| * β))) *
        (τ * euclid (faceVector forcing)) / β := by
  obtain ⟨momentum, _⟩ := solution.matrix_flow valid scale_ne_zero forcing_idle
  obtain ⟨r_small, _⟩ := parts_le_of_stops valid forcing_idle forcing_ne_zero vanishes stops
  have velocity_small := euclid_velocity_sub_le_of_stops valid scale_ne_zero forcing_idle
    forcing_ne_zero solution vanishes α_pos β_pos Λ_nonneg coercive bounded held stops
  have bound := euclid_sub_le_pressure β_pos Λ_nonneg bounded held momentum
    (faceVector velocity) pressure
  refine le_trans bound (div_le_div_of_nonneg_right ?_ β_pos.le)
  have scaled := mul_le_mul_of_nonneg_left velocity_small Λ_nonneg
  nlinarith

variable (fluid continuityScale) in
/-- **The block matrix of the engine's system**, `M = [[A, -Dᵀ], [c D, 0]]` on the velocity of
every face stacked on the pressure of every site, with every weight one: `M (u, p)` is
`(A u + G p, c D u)`, what the system asks to be `(f, 0)`. -/
noncomputable def blockMatrix :
    Matrix (AllFaces grid.shape ⊕ grid.shape.Sites) (AllFaces grid.shape ⊕ grid.shape.Sites) ℝ :=
  fromBlocks (momentumMatrix valid) (-(divergenceMatrix grid active fluid)ᵀ)
    (continuityScale • divergenceMatrix grid active fluid) 0

/-- **The block matrix applied**: `M (u, p) = (A u + G p, c D u)`. -/
theorem blockMatrix_mulVec (velocity : AllFaces grid.shape → ℝ)
    (pressure : grid.shape.Sites → ℝ) :
    blockMatrix fluid continuityScale valid *ᵥ Sum.elim velocity pressure =
      Sum.elim (momentumMatrix valid *ᵥ velocity +
          (-(divergenceMatrix grid active fluid)ᵀ) *ᵥ pressure)
        (continuityScale • divergenceMatrix grid active fluid *ᵥ velocity) := by
  rw [blockMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    add_zero, smul_mulVec]

include valid in
/-- **The residual the engine measures is that of the block matrix**: `(f, 0) - M (u, p)` is
the momentum residual stacked on the continuity residual, for a velocity that vanishes on the
faces that carry no flow and a forcing that does. -/
theorem sumElim_residual_eq (forcing_idle : ∀ c i, active c i = false → forcing c i = 0)
    (vanishes : ∀ c i, active c i = false → velocity c i = 0) :
    Sum.elim
        (faceResidual grid active present faceDrag fluid continuityScale forcing velocity pressure)
        (siteResidual grid active present faceDrag fluid continuityScale forcing velocity
          pressure) =
      Sum.elim (faceVector forcing) 0 -
        blockMatrix fluid continuityScale valid *ᵥ Sum.elim (faceVector velocity) pressure := by
  rw [blockMatrix_mulVec, faceResidual_eq valid forcing_idle vanishes, siteResidual_eq vanishes,
    ← Sum.elim_sub_sub, zero_sub, neg_smul]

variable (active fluid) in
/-- **A vector of the unknowns among the fluid**: a velocity on every face stacked on a pressure
at every site that vanishes on the faces that carry no flow and at the solid sites. The block
matrix has a zero column at a solid site, so it can have a lower bound on these vectors alone. -/
def AmongFluid (x : AllFaces grid.shape ⊕ grid.shape.Sites → ℝ) : Prop :=
  (∀ c i, active c i = false → x (.inl ⟨c, i⟩) = 0) ∧ ∀ t, fluid t = false → x (.inr t) = 0

/-- The difference of two answers that vanish on the faces that carry no flow and at the solid
sites is a vector among the fluid. -/
theorem amongFluid_sub (vanishes : ∀ c i, active c i = false → velocity c i = 0)
    (vanishes' : ∀ c i, active c i = false → velocity' c i = 0)
    (solid : ∀ t, fluid t = false → pressure t = 0)
    (solid' : ∀ t, fluid t = false → pressure' t = 0) :
    AmongFluid active fluid
      (Sum.elim (faceVector velocity) pressure - Sum.elim (faceVector velocity') pressure') :=
  ⟨fun c i idle => by simp [faceVector, vanishes c i idle, vanishes' c i idle],
    fun t is_solid => by simp [solid t is_solid, solid' t is_solid]⟩

include valid in
/-- **The error of a solve that stops, from the block matrix.** For the engine's system with
every weight one and no continuity target, its exact solution `(u*, p*)`, and an approximation
`(u, p)`, both with velocities that vanish on the faces that carry no flow and pressures that
vanish at the solid sites: where the relative residual of the stopping test is at most `τ`,
`|(u, p) - (u*, p*)| ≤ τ |f| / σ`, for a lower bound `σ` of the block matrix among the fluid,
`σ |x| ≤ |M x|` for every `x` that vanishes where they do. -/
theorem euclid_sub_le_of_stops (scale_ne_zero : continuityScale ≠ 0)
    (forcing_idle : ∀ c i, active c i = false → forcing c i = 0)
    (forcing_ne_zero : faceVector forcing ≠ 0)
    (solution : IsBlockSolution grid active present faceDrag fluid continuityScale (fun _ _ => 1)
      forcing 0 velocity' pressure')
    (vanishes : ∀ c i, active c i = false → velocity c i = 0)
    (solid : ∀ t, fluid t = false → pressure t = 0)
    (solid' : ∀ t, fluid t = false → pressure' t = 0) {σ : ℝ} (σ_pos : 0 < σ)
    (lower : ∀ x, AmongFluid active fluid x → σ ^ 2 * (x ⬝ᵥ x) ≤
      (blockMatrix fluid continuityScale valid *ᵥ x) ⬝ᵥ
        (blockMatrix fluid continuityScale valid *ᵥ x))
    (stops : relativeResidual grid active present faceDrag fluid continuityScale forcing velocity
      pressure ≤ τ) :
    euclid (Sum.elim (faceVector velocity) pressure - Sum.elim (faceVector velocity') pressure') ≤
      τ * euclid (faceVector forcing) / σ := by
  obtain ⟨momentum, incompressible⟩ := solution.matrix_flow valid scale_ne_zero forcing_idle
  have solves : blockMatrix fluid continuityScale valid *ᵥ
      Sum.elim (faceVector velocity') pressure' = Sum.elim (faceVector forcing) 0 := by
    rw [blockMatrix_mulVec, momentum, incompressible, smul_zero]
  have bound := euclid_sub_le_of_lower σ_pos solves
    (lower _ (amongFluid_sub vanishes solution.idle solid solid'))
  rw [← sumElim_residual_eq valid forcing_idle vanishes] at bound
  exact le_trans bound
    (div_le_div_of_nonneg_right (euclid_residual_le_of_stops forcing_ne_zero stops) σ_pos.le)

include valid in
/-- **A lower bound of the momentum matrix from the coefficients of its faces**: where every
face's coefficient, its drag and what its walls add, is at least `α`, so is the least eigenvalue,
`α x · x ≤ x · A x`. A Brinkman medium's drag bounds it below directly. -/
theorem coercive_of_le_coefficient
    (lower : ∀ c i, α ≤ (faceLattice valid c).e i) (x : AllFaces grid.shape → ℝ) :
    α * (x ⬝ᵥ x) ≤ x ⬝ᵥ momentumMatrix valid *ᵥ x := by
  have by_block : x ⬝ᵥ momentumMatrix valid *ᵥ x = ∑ c, (fun i => x ⟨c, i⟩) ⬝ᵥ
      (faceLattice valid c).pressureGrid.stencil (faceLattice valid c).e *ᵥ
        fun i => x ⟨c, i⟩ := by
    simp only [dotProduct]
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by
      rw [momentumMatrix, blockDiagonal'_mulVec_apply]
  have squares : x ⬝ᵥ x = ∑ c, ∑ i, x ⟨c, i⟩ ^ 2 := by
    simp only [dotProduct, sq]
    rw [Fintype.sum_sigma]
  have each : ∀ c, α * ∑ i, x ⟨c, i⟩ ^ 2 ≤ (fun i => x ⟨c, i⟩) ⬝ᵥ
      (faceLattice valid c).pressureGrid.stencil (faceLattice valid c).e *ᵥ
        fun i => x ⟨c, i⟩ := by
    intro c
    rw [PressureGrid.dotProduct_stencil, Finset.mul_sum]
    have viscous := (faceLattice valid c).pressureGrid.sum_mul_outflow_nonneg
      (p := fun i => x ⟨c, i⟩)
    have held : ∑ i, α * x ⟨c, i⟩ ^ 2 ≤ ∑ i, (faceLattice valid c).e i * x ⟨c, i⟩ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (lower c i) (sq_nonneg _)
    linarith
  rw [by_block, squares, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => each c

/-- **The flow between two plates is the discrete profile** of `DiscretePoiseuille` at unit
viscosity: at a face of `axis` whose sites stand `j` spacings across, `channelVelocity` is
`discretePoiseuille G 1 h N j` for the forcing `G = 1 / ((n + 1) h_axis)` of the axis and the `N`
sites and the spacing `h` across. -/
theorem channelVelocity_eq_discretePoiseuille (grid : Grid ℝ) (axis across : Fin 3)
    (i : grid.shape.Faces axis) :
    channelVelocity grid axis across axis i =
      discretePoiseuille (1 / (((grid.shape.dim axis : ℕ) + 1) * grid.spacing axis)) 1
        (grid.spacing across) (grid.shape.dim across) (Lattice.coordinate i across) := by
  simp only [channelVelocity, ↓reduceIte, discretePoiseuille, Engine.half]
  ring

end Engine

end Flow.Kernels

end MicroSimulator
