module

public import MicroSimulator.Model.Flow.Examples.BrinkmanChannel /- brinkmanChannel, its flux -/
public import MicroSimulator.Model.Flow.Shallow /- shallowMobility -/
public import Mathlib.Analysis.Calculus.Deriv.MeanValue /- monotoneOn_of_deriv_nonneg -/

/-!
# The drag closure of the shallow solver against the exact profile

A gap of height `H` holds a uniform bed of cells of drag density `d = k²`. `BrinkmanChannel`
gives the flux through the depth exactly,

  `(G / (μ k²)) (H - 2 sinh(k H / 2) / (k cosh(k H / 2)))`.

The shallow solver does not solve that profile. It lowers the mobility of the open gap by the
drag as two resistances in series, `m = (H² / 12μ) / (1 + H² k² / 12)`, and carries `H m G`.

With `a = k H / 2`, both fluxes are `2G / (μ k³)` times a function of `a`: the exact one is
`a - tanh a`, and the closure is `a³ / (3 + a²)`. The two agree for a thin bed and for a dense
one, and between them the closure is the larger:

  `a - tanh a ≤ a³ / (3 + a²)`,   that is,   `3 a cosh a ≤ (3 + a²) sinh a`.

So the shallow solver never carries less through a uniform bed than the Stokes-Brinkman equations
do. The inequality holds because `(3 + a²) sinh a - 3 a cosh a` vanishes at zero and has the
derivative `a (a cosh a - sinh a)`, which is not negative, since `a cosh a - sinh a` in turn
vanishes at zero and has the derivative `a sinh a`.
-/

@[expose] public section

open Real

namespace MicroSimulator

/-- `sinh a ≤ a cosh a` for `a ≥ 0`. -/
theorem sinh_le_mul_cosh {a : ℝ} (a_nonneg : 0 ≤ a) : sinh a ≤ a * cosh a := by
  have derivative : ∀ x : ℝ, HasDerivAt (fun x => x * cosh x - sinh x) (x * sinh x) x := by
    intro x
    have product := (hasDerivAt_id' x).mul (hasDerivAt_cosh x)
    exact (product.sub (hasDerivAt_sinh x)).congr_deriv (by ring)
  have monotone : MonotoneOn (fun x => x * cosh x - sinh x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (derivative x).continuousAt.continuousWithinAt
    · exact fun x _ => (derivative x).differentiableAt.differentiableWithinAt
    · intro x x_inside
      rw [interior_Ici, Set.mem_Ioi] at x_inside
      rw [(derivative x).deriv]
      exact mul_nonneg x_inside.le (sinh_nonneg_iff.mpr x_inside.le)
  have compared := monotone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr a_nonneg) a_nonneg
  simp only [zero_mul, sinh_zero, sub_zero] at compared
  linarith

/-- `3 a cosh a ≤ (3 + a²) sinh a` for `a ≥ 0`. -/
theorem three_mul_cosh_le {a : ℝ} (a_nonneg : 0 ≤ a) :
    3 * a * cosh a ≤ (3 + a ^ 2) * sinh a := by
  have derivative : ∀ x : ℝ,
      HasDerivAt (fun x => (3 + x ^ 2) * sinh x - 3 * x * cosh x)
        (x * (x * cosh x - sinh x)) x := by
    intro x
    have square : HasDerivAt (fun x : ℝ => 3 + x ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 3
    have first := square.mul (hasDerivAt_sinh x)
    have second := ((hasDerivAt_id' x).const_mul 3).mul (hasDerivAt_cosh x)
    exact (first.sub second).congr_deriv (by ring)
  have monotone :
      MonotoneOn (fun x => (3 + x ^ 2) * sinh x - 3 * x * cosh x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (derivative x).continuousAt.continuousWithinAt
    · exact fun x _ => (derivative x).differentiableAt.differentiableWithinAt
    · intro x x_inside
      rw [interior_Ici, Set.mem_Ioi] at x_inside
      rw [(derivative x).deriv]
      exact mul_nonneg x_inside.le (by linarith [sinh_le_mul_cosh x_inside.le])
  have compared := monotone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr a_nonneg) a_nonneg
  simp only [sinh_zero, mul_zero, zero_mul, sub_zero] at compared
  linarith

variable {G μ k H : ℝ}

/-- **The series closure never carries less than the exact profile.** Through a uniform bed of
drag density `k²`, the flux of the Brinkman profile is at most the flux `H m G` of the shallow
solver's mobility `m`. -/
theorem integral_brinkmanChannel_le_shallow (G_nonneg : 0 ≤ G) (μ_pos : 0 < μ) (k_pos : 0 < k)
    (H_pos : 0 < H) :
    ∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y ≤ H * shallowMobility μ H (k ^ 2) * G := by
  rw [integral_brinkmanChannel k_pos.ne']
  set a := k * H / 2 with a_def
  have a_pos : 0 < a := by positivity
  have H_eq : H = 2 * a / k := by
    rw [a_def]
    field_simp
  have cosh_pos' := cosh_pos a
  have key := three_mul_cosh_le a_pos.le
  have exact_eq : G / (μ * k ^ 2) * (H - 2 * sinh a / (k * cosh a)) =
      2 * G / (μ * k ^ 3) * (a - sinh a / cosh a) := by
    rw [H_eq]
    field_simp
  have closure_eq : H * shallowMobility μ H (k ^ 2) * G =
      2 * G / (μ * k ^ 3) * (a ^ 3 / (3 + a ^ 2)) := by
    unfold shallowMobility
    rw [H_eq]
    field_simp
    ring
  have compared : a - sinh a / cosh a ≤ a ^ 3 / (3 + a ^ 2) := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ cosh_pos']
    have rearranged : (a - a ^ 3 / (3 + a ^ 2)) * cosh a = 3 * a * cosh a / (3 + a ^ 2) := by
      field_simp
      ring
    rw [rearranged, div_le_iff₀ (by positivity)]
    linarith
  rw [exact_eq, closure_eq]
  exact mul_le_mul_of_nonneg_left compared (by positivity)

end MicroSimulator
