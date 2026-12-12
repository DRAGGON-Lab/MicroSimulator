module

public import MicroSimulator.Flow.Model.Examples.BrinkmanChannel /- brinkmanChannel, its flux -/
public import MicroSimulator.Flow.Model.Shallow /- shallowMobility -/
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

The closure is also close. The hyperbolic tangent lies between the first two and the first three
terms of its series, `a - a³/3 ≤ tanh a ≤ a - a³/3 + 2a⁵/15`, and so

  `a³ / (3 + a²) - (a - tanh a) ≤ a⁵ (1 + 2a²) / (15 (3 + a²))`.

To leading order the closure carries `a⁵ / 45` too much, a share `a² / 15 = k² H² / 60` of the
flux: the exact flux falls with the drag as `1 - k² H² / 10` and the closure's as
`1 - k² H² / 12`.
-/

@[expose] public section

open Real

namespace MicroSimulator

open Numerics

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

/-! ## How close the closure is -/

/-- `(a - a³/3) cosh a ≤ sinh a` for `a ≥ 0`. -/
theorem cubic_mul_cosh_le_sinh {a : ℝ} (a_nonneg : 0 ≤ a) :
    (a - a ^ 3 / 3) * cosh a ≤ sinh a := by
  have derivative : ∀ x : ℝ,
      HasDerivAt (fun x => sinh x - (x - x ^ 3 / 3) * cosh x)
        (x * ((x * cosh x - sinh x) + x ^ 2 / 3 * sinh x)) x := by
    intro x
    have cubic : HasDerivAt (fun x : ℝ => x - x ^ 3 / 3) (1 - x ^ 2) x := by
      have raw := (hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)
      convert raw using 1
      push_cast
      ring
    exact ((hasDerivAt_sinh x).sub (cubic.mul (hasDerivAt_cosh x))).congr_deriv (by ring)
  have monotone :
      MonotoneOn (fun x => sinh x - (x - x ^ 3 / 3) * cosh x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (derivative x).continuousAt.continuousWithinAt
    · exact fun x _ => (derivative x).differentiableAt.differentiableWithinAt
    · intro x x_inside
      rw [interior_Ici, Set.mem_Ioi] at x_inside
      rw [(derivative x).deriv]
      have rising := sinh_le_mul_cosh x_inside.le
      have sinh_nonneg : 0 ≤ sinh x := sinh_nonneg_iff.mpr x_inside.le
      have weighted : 0 ≤ x ^ 2 / 3 * sinh x := by positivity
      exact mul_nonneg x_inside.le (by linarith)
  have compared := monotone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr a_nonneg) a_nonneg
  simp only [sinh_zero] at compared
  norm_num at compared
  linarith

/-- `sinh a ≤ (a - a³/3 + 2a⁵/15) cosh a` for `a ≥ 0`: the hyperbolic tangent lies below the
first three terms of its series. -/
theorem sinh_le_quintic_mul_cosh {a : ℝ} (a_nonneg : 0 ≤ a) :
    sinh a ≤ (a - a ^ 3 / 3 + 2 * a ^ 5 / 15) * cosh a := by
  rcases le_total a 2 with small | large
  · have derivative : ∀ x : ℝ,
        HasDerivAt (fun x => (x - x ^ 3 / 3 + 2 * x ^ 5 / 15) * cosh x - sinh x)
          ((-x ^ 2 + 2 * x ^ 4 / 3) * cosh x + (x - x ^ 3 / 3 + 2 * x ^ 5 / 15) * sinh x) x := by
      intro x
      have quintic : HasDerivAt (fun x : ℝ => x - x ^ 3 / 3 + 2 * x ^ 5 / 15)
          (1 - x ^ 2 + 2 * x ^ 4 / 3) x := by
        have raw := ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
          (((hasDerivAt_pow 5 x).const_mul 2).div_const 15)
        convert raw using 1
        push_cast
        ring
      exact ((quintic.mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).congr_deriv (by ring)
    have monotone :
        MonotoneOn (fun x => (x - x ^ 3 / 3 + 2 * x ^ 5 / 15) * cosh x - sinh x)
          (Set.Icc 0 2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
      · exact fun x _ => (derivative x).continuousAt.continuousWithinAt
      · exact fun x _ => (derivative x).differentiableAt.differentiableWithinAt
      · intro x x_inside
        rw [interior_Icc, Set.mem_Ioo] at x_inside
        obtain ⟨x_pos, x_lt_two⟩ := x_inside
        rw [(derivative x).deriv]
        have cosh_pos' := cosh_pos x
        have bracket_nonneg : 0 ≤ 1 - x ^ 2 / 3 + 2 * x ^ 4 / 15 := by
          nlinarith [sq_nonneg (x ^ 2 - 5 / 4)]
        have quintic_nonneg : 0 ≤ x - x ^ 3 / 3 + 2 * x ^ 5 / 15 := by
          have factored : x - x ^ 3 / 3 + 2 * x ^ 5 / 15 =
              x * (1 - x ^ 2 / 3 + 2 * x ^ 4 / 15) := by ring
          rw [factored]
          exact mul_nonneg x_pos.le bracket_nonneg
        have below := mul_le_mul_of_nonneg_left (cubic_mul_cosh_le_sinh x_pos.le) quintic_nonneg
        have remainder : (-x ^ 2 + 2 * x ^ 4 / 3) * cosh x +
            (x - x ^ 3 / 3 + 2 * x ^ 5 / 15) * ((x - x ^ 3 / 3) * cosh x) =
            x ^ 6 * (11 - 2 * x ^ 2) / 45 * cosh x := by ring
        have remainder_nonneg : 0 ≤ x ^ 6 * (11 - 2 * x ^ 2) / 45 * cosh x := by
          have room : 0 ≤ 11 - 2 * x ^ 2 := by nlinarith
          positivity
        linarith
    have compared := monotone (Set.left_mem_Icc.mpr (by norm_num)) ⟨a_nonneg, small⟩ a_nonneg
    simp only [sinh_zero] at compared
    norm_num at compared
    linarith
  · have at_least_one : 1 ≤ a - a ^ 3 / 3 + 2 * a ^ 5 / 15 := by
      have cube_pos : 0 < a ^ 3 := by positivity
      have square_ge : 4 ≤ a ^ 2 := by nlinarith
      have surplus : 0 ≤ a ^ 3 * (2 * a ^ 2 / 15 - 1 / 3) :=
        mul_nonneg cube_pos.le (by linarith)
      nlinarith
    have below := (sinh_lt_cosh a).le
    have cosh_pos' := cosh_pos a
    nlinarith

/-- **The closure exceeds the exact flux by a fifth-order term.** With `a = k H / 2`,
`a³ / (3 + a²) - (a - tanh a) ≤ a⁵ (1 + 2 a²) / (15 (3 + a²))`. To leading order the excess is
`a⁵ / 45`, a share `a² / 15 = k² H² / 60` of the flux. -/
theorem closure_sub_exact_le {a : ℝ} (a_nonneg : 0 ≤ a) :
    a ^ 3 / (3 + a ^ 2) - (a - sinh a / cosh a) ≤
      a ^ 5 * (1 + 2 * a ^ 2) / (15 * (3 + a ^ 2)) := by
  have cosh_pos' := cosh_pos a
  have tangent : sinh a / cosh a ≤ a - a ^ 3 / 3 + 2 * a ^ 5 / 15 := by
    rw [div_le_iff₀ cosh_pos']
    exact sinh_le_quintic_mul_cosh a_nonneg
  have algebra : a ^ 3 / (3 + a ^ 2) - a + (a - a ^ 3 / 3 + 2 * a ^ 5 / 15) =
      a ^ 5 * (1 + 2 * a ^ 2) / (15 * (3 + a ^ 2)) := by
    field_simp
    ring
  linarith

/-- **The shallow solver's flux through a uniform bed is within a fifth-order term of the
exact one.** -/
theorem shallow_sub_integral_brinkmanChannel_le (G_nonneg : 0 ≤ G) (μ_pos : 0 < μ)
    (k_pos : 0 < k) (H_pos : 0 < H) :
    H * shallowMobility μ H (k ^ 2) * G - ∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y ≤
      2 * G / (μ * k ^ 3) *
        ((k * H / 2) ^ 5 * (1 + 2 * (k * H / 2) ^ 2) / (15 * (3 + (k * H / 2) ^ 2))) := by
  rw [integral_brinkmanChannel k_pos.ne']
  set a := k * H / 2 with a_def
  have a_pos : 0 < a := by positivity
  have H_eq : H = 2 * a / k := by
    rw [a_def]
    field_simp
  have cosh_pos' := cosh_pos a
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
  have scale_nonneg : 0 ≤ 2 * G / (μ * k ^ 3) := by positivity
  have scaled := mul_le_mul_of_nonneg_left (closure_sub_exact_le a_pos.le) scale_nonneg
  rw [exact_eq, closure_eq]
  linarith

end MicroSimulator
