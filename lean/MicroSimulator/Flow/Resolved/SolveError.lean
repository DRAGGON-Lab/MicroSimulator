module

public import MicroSimulator.Flow.Resolved.System /- A, D, G, blockMatrix -/
public import Mathlib.Analysis.InnerProductSpace.PiL2 /- EuclideanSpace, for ‖x‖ -/

/-!
# The error of a solve, from its residual

The flow solver improves a guess `(u, p)` until the flow equations hold closely enough. What it can
measure is the *residual*: the momentum residual `r = f - (A u + G p)`, and the divergence `D u`.
What matters is the distance from the exact flow `(u*, p*)`. This module bounds the second by the
first.

Three constants of the operators enter. `α` bounds `A` from below, `α x · x ≤ x · A x`, and `Λ` from
above, `|A x| ≤ Λ |x|`. `β` bounds the gradient from below, `β |q| ≤ |Dᵀ q|` for every pressure `q`,
and is positive only where every pocket of fluid reaches an open face. Then

  `|u - u*| ≤ |r| / α + (1 + Λ / α) |D u| / β`,
  `|p - p*| ≤ (|r| + Λ |u - u*|) / β`.

The error splits into a part with no divergence and a part that carries all of it. The pressure does
no work on the first, so the momentum residual alone bounds it, and the second is the gradient of
some field, no longer than the divergence over `β`. The divergence costs the factor `1 + Λ / α`,
which grows with the contrast between the weakest and the strongest drag, and the first does not.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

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
end Residual

namespace FluidGrid

/-- **The error of the flow solver.** Where `σ` bounds the matrix of the flow equations from below
on the error, the velocity and the pressure together are within the residual over `σ` of the exact
ones. -/
theorem euclid_sub_le_of_residual {g : FluidGrid ℝ} {drag W : g.shape.Face → ℝ} {c σ : ℝ}
    (σ_pos : 0 < σ) {f x x' : g.shape.Face ⊕ g.shape.Sites → ℝ}
    (solves : g.blockMatrix drag W c *ᵥ x' = f)
    (lower : σ ^ 2 * ((x - x') ⬝ᵥ (x - x')) ≤
      (g.blockMatrix drag W c *ᵥ (x - x')) ⬝ᵥ (g.blockMatrix drag W c *ᵥ (x - x'))) :
    euclid (x - x') ≤ euclid (f - g.blockMatrix drag W c *ᵥ x) / σ :=
  euclid_sub_le_of_lower σ_pos solves lower

end FluidGrid

end MicroSimulator
