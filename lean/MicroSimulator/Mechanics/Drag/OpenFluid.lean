module

public import MicroSimulator.Mechanics.Drag.Spheroid /- span, openAlong -/
public import MicroSimulator.Foundations.Steady /- IsSteady -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic /- π -/

/-!
# The drag of open fluid on a cell of any length

The resistances of `Spheroid` are quotients that vanish above and below at the sphere. Here they are
written without that. With `m = e²`, the span is `2e + 2e³ T(m)` for the *tail*

  `T(m) = 1/3 + m/5 + m²/7 + ⋯`,

and the powers of `e` cancel:

  along the axis    `(4/3) / (1 + (1 + m) T)`,
  across the axis   `(8/3) / (3 + (3m - 1) T)`,
  tumbling          `(2/3) (2 - m) / (1 + (1 + m) T)`.

All three are one at the sphere, `m = 0`, and none of their denominators is below one. So the drag
of a cell has no jump as it grows out of a sphere (`isSteady_along`, `isSteady_across`,
`isSteady_tumble`).

The drag along the axis is never below a multiple of the radius, however long the cell
(`le_dragAlong`). A force therefore moves a cell no faster than a multiple of its size.
-/

@[expose] public section

open Real

namespace MicroSimulator

/-! ## The tail -/

/-- **The tail of the span**, `T(m) = ∑ mᵏ / (2k + 3)`. -/
noncomputable def spanTail (m : ℝ) : ℝ :=
  ∑' k : ℕ, m ^ k / (2 * k + 3)

section Tail

variable {m : ℝ}

/-- The series of the tail has a sum. -/
theorem summable_spanTail (m_nonneg : 0 ≤ m) (m_lt : m < 1) :
    Summable fun k : ℕ => m ^ k / (2 * k + 3) :=
  (summable_geometric_of_lt_one m_nonneg m_lt).of_nonneg_of_le (fun k => by positivity) fun k =>
    div_le_self (pow_nonneg m_nonneg k) (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)

/-- The tail is at least its first term. -/
theorem third_le_spanTail (m_nonneg : 0 ≤ m) (m_lt : m < 1) : 1 / 3 ≤ spanTail m := by
  have := (summable_spanTail m_nonneg m_lt).sum_le_tsum (Finset.range 1) fun k _ => by positivity
  simpa [spanTail] using this

/-- The tail is at least its first two terms. -/
theorem two_terms_le_spanTail (m_nonneg : 0 ≤ m) (m_lt : m < 1) : 1 / 3 + m / 5 ≤ spanTail m := by
  have := (summable_spanTail m_nonneg m_lt).sum_le_tsum (Finset.range 2) fun k _ => by positivity
  norm_num [Finset.sum_range_succ] at this
  unfold spanTail
  linarith

/-- **The tail from above**, by a geometric series. -/
theorem spanTail_le (m_nonneg : 0 ≤ m) (m_lt : m < 1) : spanTail m ≤ 1 / 3 / (1 - m) := by
  rw [div_eq_mul_inv (1 / 3 : ℝ), ← tsum_geometric_of_lt_one m_nonneg m_lt, ← tsum_mul_left]
  refine (summable_spanTail m_nonneg m_lt).tsum_le_tsum (fun k => ?_)
    ((summable_geometric_of_lt_one m_nonneg m_lt).mul_left _)
  rw [div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg m_nonneg k)
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)

/-- **The span is `2e + 2e³ T(e²)`.** -/
theorem span_eq_tail {e : ℝ} (e_pos : 0 < e) (e_lt : e < 1) :
    span e = 2 * e + 2 * e ^ 3 * spanTail (e ^ 2) := by
  have series := hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, e_lt⟩)
  have rest := (hasSum_nat_add_iff' 1).mpr series
  have same : (fun k : ℕ => (2 : ℝ) * (1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) * e ^ (2 * (k + 1) + 1)) =
      fun k : ℕ => 2 * e ^ 3 * ((e ^ 2) ^ k / (2 * k + 3)) := by
    funext k
    rw [show 2 * (k + 1) + 1 = 3 + 2 * k by ring, pow_add, pow_mul]
    push_cast
    have : (2 : ℝ) * k + 3 ≠ 0 := by positivity
    have other : (2 : ℝ) * (k + 1) + 1 = 2 * k + 3 := by ring
    rw [other]
    field_simp
  rw [same] at rest
  have value := rest.tsum_eq
  rw [tsum_mul_left] at value
  rw [span_eq e_pos e_lt]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, pow_one, div_one,
    mul_one] at value
  change 2 * e ^ 3 * spanTail (e ^ 2) = _ at value
  linarith

/-- **The tail varies no faster than a multiple of `m`** below any number less than one. -/
theorem abs_spanTail_sub_le {top m' : ℝ} (top_lt : top < 1) (m_nonneg : 0 ≤ m) (m_le : m ≤ top)
    (m'_nonneg : 0 ≤ m') (m'_le : m' ≤ top) :
    |spanTail m - spanTail m'| ≤ (∑' k : ℕ, k * top ^ (k - 1)) * |m - m'| := by
  have top_nonneg := m_nonneg.trans m_le
  have near : ‖top‖ < 1 := by rwa [Real.norm_of_nonneg top_nonneg]
  have derived : Summable fun k : ℕ => (k : ℝ) * top ^ (k - 1) := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa [add_mul] using (summable_pow_mul_geometric_of_norm_lt_one 1 near).add
      (summable_geometric_of_norm_lt_one near)
  have term (k : ℕ) : ‖m ^ k / (2 * k + 3) - m' ^ k / (2 * k + 3)‖ ≤
      k * top ^ (k - 1) * |m - m'| := by
    rw [← sub_div, norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k + 3)]
    refine (div_le_self (norm_nonneg _)
      (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)).trans ?_
    have := abs_pow_sub_pow_le m m' k
    rw [abs_of_nonneg m_nonneg, abs_of_nonneg m'_nonneg] at this
    refine this.trans ?_
    have power := pow_le_pow_left₀ (le_max_of_le_left m_nonneg) (max_le m_le m'_le) (k - 1)
    calc |m - m'| * k * max m m' ^ (k - 1) ≤ |m - m'| * k * top ^ (k - 1) := by gcongr
      _ = _ := by ring
  unfold spanTail
  rw [← (summable_spanTail m_nonneg (m_le.trans_lt top_lt)).tsum_sub
    (summable_spanTail m'_nonneg (m'_le.trans_lt top_lt)), ← tsum_mul_right]
  exact (tsum_of_norm_bounded (derived.mul_right _).hasSum term)

end Tail

/-! ## The drag of a cell -/

/-- **The square of the eccentricity** of the spheroid of a cell with the centerline `l` and the
radius `r`, `1 - r² / (l/2 + r)²`. -/
noncomputable def eccentricitySq (l r : ℝ) : ℝ :=
  1 - (r / (l / 2 + r)) ^ 2

/-- **The drag along the axis** of a cell in open fluid of viscosity `μ`. -/
noncomputable def dragAlong (μ l r : ℝ) : ℝ :=
  6 * π * μ * (l / 2 + r) *
    (4 / 3 / (1 + (1 + eccentricitySq l r) * spanTail (eccentricitySq l r)))

/-- **The drag across the axis.** -/
noncomputable def dragAcross (μ l r : ℝ) : ℝ :=
  6 * π * μ * (l / 2 + r) *
    (8 / 3 / (3 + (3 * eccentricitySq l r - 1) * spanTail (eccentricitySq l r)))

/-- **The drag on tumbling.** -/
noncomputable def dragTumble (μ l r : ℝ) : ℝ :=
  8 * π * μ * (l / 2 + r) ^ 3 *
    (2 / 3 * (2 - eccentricitySq l r) /
      (1 + (1 + eccentricitySq l r) * spanTail (eccentricitySq l r)))

/-- **The drag on spin about the axis.** -/
noncomputable def dragSpin (μ l r : ℝ) : ℝ :=
  8 * π * μ * (l / 2 + r) ^ 3 *
    (2 / 3 * (1 - eccentricitySq l r) /
      (1 - (1 - eccentricitySq l r) * spanTail (eccentricitySq l r)))

section Formulas

variable {e : ℝ} (e_pos : 0 < e) (e_lt : e < 1)
include e_pos e_lt

/-- Along the axis the two forms agree. -/
theorem openAlong_eq :
    openAlong e = 4 / 3 / (1 + (1 + e ^ 2) * spanTail (e ^ 2)) := by
  have square_lt : e ^ 2 < 1 := by nlinarith
  have tail := third_le_spanTail (sq_nonneg e) square_lt
  have positive : 0 < 1 + (1 + e ^ 2) * spanTail (e ^ 2) := by positivity
  have same : lengthwise e = 2 * e ^ 3 * (1 + (1 + e ^ 2) * spanTail (e ^ 2)) := by
    rw [lengthwise, span_eq_tail e_pos e_lt]
    ring
  rw [openAlong, same]
  field_simp
  ring

/-- Across the axis the two forms agree. -/
theorem openAcross_eq :
    openAcross e = 8 / 3 / (3 + (3 * e ^ 2 - 1) * spanTail (e ^ 2)) := by
  have denominator := across_denominator_pos e_pos e_lt
  have same : 2 * e + (3 * e ^ 2 - 1) * span e =
      2 * e ^ 3 * (3 + (3 * e ^ 2 - 1) * spanTail (e ^ 2)) := by
    rw [span_eq_tail e_pos e_lt]
    ring
  rw [same] at denominator
  have positive := pos_of_mul_pos_right denominator (by positivity)
  rw [openAcross, same]
  field_simp
  ring

/-- On tumbling the two forms agree. -/
theorem openTumble_eq :
    openTumble e = 2 / 3 * (2 - e ^ 2) / (1 + (1 + e ^ 2) * spanTail (e ^ 2)) := by
  have square_lt : e ^ 2 < 1 := by nlinarith
  have tail := third_le_spanTail (sq_nonneg e) square_lt
  have positive : 0 < 1 + (1 + e ^ 2) * spanTail (e ^ 2) := by positivity
  have same : lengthwise e = 2 * e ^ 3 * (1 + (1 + e ^ 2) * spanTail (e ^ 2)) := by
    rw [lengthwise, span_eq_tail e_pos e_lt]
    ring
  rw [openTumble, same]
  field_simp
  ring

/-- On spin the two forms agree. -/
theorem openSpin_eq :
    openSpin e = 2 / 3 * (1 - e ^ 2) / (1 - (1 - e ^ 2) * spanTail (e ^ 2)) := by
  have denominator := spin_denominator_pos e_pos e_lt
  have same : 2 * e - (1 - e ^ 2) * span e =
      2 * e ^ 3 * (1 - (1 - e ^ 2) * spanTail (e ^ 2)) := by
    rw [span_eq_tail e_pos e_lt]
    ring
  rw [same] at denominator
  have positive := pos_of_mul_pos_right denominator (by positivity)
  rw [openSpin, same]
  field_simp
  ring

end Formulas

/-! ## It is positive -/

section Positive

variable {μ l r : ℝ} (μ_pos : 0 < μ) (l_nonneg : 0 ≤ l) (r_pos : 0 < r)

include l_nonneg r_pos in
/-- The square of the eccentricity lies between zero and one. -/
theorem eccentricitySq_mem : 0 ≤ eccentricitySq l r ∧ eccentricitySq l r < 1 := by
  have ratio_pos : 0 < r / (l / 2 + r) := by positivity
  have ratio_le : r / (l / 2 + r) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  unfold eccentricitySq
  constructor <;> nlinarith

/-- The denominator along the axis is at least one. -/
theorem one_le_denominator {m : ℝ} (m_nonneg : 0 ≤ m) (m_lt : m < 1) :
    1 ≤ 1 + (1 + m) * spanTail m := by
  have := third_le_spanTail m_nonneg m_lt
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + m) (by linarith : 0 ≤ spanTail m)]

/-- The denominator across the axis is at least one. -/
theorem one_le_denominator_across {m : ℝ} (m_nonneg : 0 ≤ m) (m_lt : m < 1) :
    1 ≤ 3 + (3 * m - 1) * spanTail m := by
  have least := third_le_spanTail m_nonneg m_lt
  rcases le_total (1 / 3) m with slender | round
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * m - 1) (by linarith : 0 ≤ spanTail m)]
  · have most := spanTail_le m_nonneg m_lt
    have half : 1 / 3 / (1 - m) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    nlinarith

/-- The denominator of the spin is positive. -/
theorem spin_denominator_pos' {m : ℝ} (m_nonneg : 0 ≤ m) (m_lt : m < 1) :
    0 < 1 - (1 - m) * spanTail m := by
  have most := spanTail_le m_nonneg m_lt
  rw [le_div_iff₀ (by linarith)] at most
  linarith

include μ_pos l_nonneg r_pos

/-- The drag along the axis is positive. -/
theorem dragAlong_pos : 0 < dragAlong μ l r := by
  obtain ⟨m_nonneg, m_lt⟩ := eccentricitySq_mem l_nonneg r_pos
  have := one_le_denominator m_nonneg m_lt
  unfold dragAlong
  positivity

/-- The drag across the axis is positive. -/
theorem dragAcross_pos : 0 < dragAcross μ l r := by
  obtain ⟨m_nonneg, m_lt⟩ := eccentricitySq_mem l_nonneg r_pos
  have := one_le_denominator_across m_nonneg m_lt
  unfold dragAcross
  positivity

/-- The drag on tumbling is positive. -/
theorem dragTumble_pos : 0 < dragTumble μ l r := by
  obtain ⟨m_nonneg, m_lt⟩ := eccentricitySq_mem l_nonneg r_pos
  have := one_le_denominator m_nonneg m_lt
  have : 0 < 2 - eccentricitySq l r := by linarith
  unfold dragTumble
  positivity

/-- The drag on spin is positive. -/
theorem dragSpin_pos : 0 < dragSpin μ l r := by
  obtain ⟨m_nonneg, m_lt⟩ := eccentricitySq_mem l_nonneg r_pos
  have := spin_denominator_pos' m_nonneg m_lt
  have : 0 < 1 - eccentricitySq l r := by linarith
  unfold dragSpin
  positivity

/-- **A cell is dragged at least as hard across its axis as along it.** -/
theorem dragAlong_le_dragAcross : dragAlong μ l r ≤ dragAcross μ l r := by
  obtain ⟨m_nonneg, m_lt⟩ := eccentricitySq_mem l_nonneg r_pos
  have along := one_le_denominator m_nonneg m_lt
  have across := one_le_denominator_across m_nonneg m_lt
  have tail := two_terms_le_spanTail m_nonneg m_lt
  unfold dragAlong dragAcross
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have room := mul_le_mul_of_nonneg_left tail (by linarith : 0 ≤ 3 - eccentricitySq l r)
  nlinarith

/-- **The drag along the axis is never below a multiple of the radius**, however long the cell. -/
theorem le_dragAlong : π * μ * r / 5 ≤ dragAlong μ l r := by
  set a := l / 2 + r with a_eq
  have a_pos : 0 < a := by positivity
  have r_le : r ≤ a := by linarith
  obtain ⟨m_nonneg, m_lt⟩ := eccentricitySq_mem l_nonneg r_pos
  set m := eccentricitySq l r with m_eq
  have square : r ^ 2 = (1 - m) * a ^ 2 := by
    rw [m_eq, eccentricitySq, ← a_eq]
    field_simp
    ring
  -- the tail grows no faster than the length
  have tail_le : r * spanTail m ≤ 16 * a := by
    rcases le_total m (1 / 4) with round | slender
    · have most := spanTail_le m_nonneg m_lt
      have small : 1 / 3 / (1 - m) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have tail := third_le_spanTail m_nonneg m_lt
      nlinarith
    · set e := √m with e_eq
      have e_sq : e ^ 2 = m := Real.sq_sqrt m_nonneg
      have e_pos : 0 < e := Real.sqrt_pos.mpr (by linarith)
      have e_ge : 1 / 2 ≤ e := by nlinarith
      have e_lt : e < 1 := by nlinarith
      have value := span_eq_tail e_pos e_lt
      rw [e_sq] at value
      -- the span is twice the logarithm of `(1 + e) a / r`
      have room : 0 < 1 - e := by linarith
      have ratio : (1 + e) / (1 - e) = ((1 + e) * a / r) ^ 2 := by
        have scale : 0 < (1 - e ^ 2) * a ^ 2 := by rw [e_sq, ← square]; positivity
        rw [div_pow, square, ← e_sq, div_eq_div_iff room.ne' scale.ne']
        ring
      have log_le := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + e) * a / r)
      have span_le : span e ≤ 4 * a / r := by
        rw [span, ratio, Real.log_pow]
        have : (1 + e) * a / r ≤ 2 * a / r := by gcongr; linarith
        push_cast
        have same : 4 * a / r = 2 * (2 * a / r) := by ring
        linarith
      rw [le_div_iff₀ r_pos] at span_le
      have cube : 1 / 8 ≤ e ^ 3 := by nlinarith [sq_nonneg (e - 1 / 2)]
      have tail := third_le_spanTail m_nonneg m_lt
      have product : r * spanTail m * (1 / 8) ≤ r * spanTail m * e ^ 3 :=
        mul_le_mul_of_nonneg_left cube (by positivity)
      rw [value] at span_le
      nlinarith [mul_pos e_pos r_pos]
  have denominator := one_le_denominator m_nonneg m_lt
  have tail := third_le_spanTail m_nonneg m_lt
  unfold dragAlong
  rw [← a_eq, ← m_eq, mul_div_assoc', le_div_iff₀ (by linarith)]
  have weighed : r * (1 + (1 + m) * spanTail m) ≤ 33 * a := by nlinarith [mul_pos r_pos r_pos]
  calc π * μ * r / 5 * (1 + (1 + m) * spanTail m) =
        π * μ / 5 * (r * (1 + (1 + m) * spanTail m)) := by ring
    _ ≤ π * μ / 5 * (33 * a) := by gcongr
    _ ≤ 6 * π * μ * a * (4 / 3) := by nlinarith [mul_pos (mul_pos Real.pi_pos μ_pos) a_pos]

/-- **The drag on tumbling is never below a multiple of the cube of the radius.** -/
theorem le_dragTumble : π * μ * r ^ 3 / 8 ≤ dragTumble μ l r := by
  obtain ⟨m_nonneg, m_lt⟩ := eccentricitySq_mem l_nonneg r_pos
  have along := le_dragAlong μ_pos l_nonneg r_pos
  have denominator := one_le_denominator m_nonneg m_lt
  have wide : r ≤ l / 2 + r := by linarith
  have square := pow_le_pow_left₀ r_pos.le wide 2
  have along_pos := dragAlong_pos μ_pos l_nonneg r_pos
  -- tumbling is dragged as motion along the axis, times the square of the half length
  have more : (l / 2 + r) ^ 2 * dragAlong μ l r * (2 / 3) ≤ dragTumble μ l r := by
    have same : dragTumble μ l r =
        (l / 2 + r) ^ 2 * dragAlong μ l r * (2 / 3) * (2 - eccentricitySq l r) := by
      unfold dragTumble dragAlong
      field_simp
      ring
    rw [same]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  refine le_trans ?_ more
  have product := mul_le_mul square along (by positivity) (by positivity)
  nlinarith [mul_pos (mul_pos Real.pi_pos μ_pos) (pow_pos r_pos 3)]

end Positive

/-! ## It has no jump -/

section Steady

variable {X : Type*} [PseudoMetricSpace X] {S : Set X} {l r : X → ℝ} {least : ℝ} (μ : ℝ)
  (least_pos : 0 < least) (steady_l : IsSteady S l) (steady_r : IsSteady S r)
  (l_nonneg : ∀ x ∈ S, 0 ≤ l x) (least_le : ∀ x ∈ S, least ≤ r x)
include least_pos steady_l steady_r l_nonneg least_le

omit least_pos l_nonneg least_le in
/-- The half length is steady. -/
theorem isSteady_halfLength : IsSteady S fun x => l x / 2 + r x := by
  simp only [div_eq_mul_inv]
  exact (steady_l.mul (.const _)).add steady_r

/-- The square of the eccentricity is steady. -/
theorem isSteady_eccentricitySq : IsSteady S fun x => eccentricitySq (l x) (r x) := by
  have ratio : IsSteady S fun x => r x * (l x / 2 + r x)⁻¹ :=
    steady_r.mul ((isSteady_halfLength steady_l steady_r).inv least_pos
      fun x x_mem => by linarith [l_nonneg x x_mem, least_le x x_mem])
  unfold eccentricitySq
  simp only [div_eq_mul_inv _ (l _ / 2 + r _), sq]
  exact (IsSteady.const 1).sub (ratio.mul ratio)

/-- The tail at the eccentricity of a cell is steady. -/
theorem isSteady_spanTail : IsSteady S fun x => spanTail (eccentricitySq (l x) (r x)) := by
  obtain ⟨B, B_le⟩ := (isSteady_halfLength steady_l steady_r).bounded
  have positive : ∀ x ∈ S, 0 < r x := fun x x_mem => least_pos.trans_le (least_le x x_mem)
  have mem := fun x x_mem => eccentricitySq_mem (l_nonneg x x_mem) (positive x x_mem)
  let top := 1 - (least / max B least) ^ 2
  have wide_pos : 0 < max B least := lt_max_of_lt_right least_pos
  have top_lt : top < 1 := sub_lt_self _ (by positivity)
  have le_top : ∀ x ∈ S, eccentricitySq (l x) (r x) ≤ top := by
    intro x x_mem
    have low := l_nonneg x x_mem
    have r_pos := positive x x_mem
    refine sub_le_sub_left (pow_le_pow_left₀ (by positivity) ?_ 2) 1
    exact div_le_div₀ r_pos.le (least_le x x_mem) (by positivity)
      (((le_abs_self _).trans (B_le x x_mem)).trans (le_max_left _ _))
  refine .of_le ⟨1 / 3 / (1 - top), fun x x_mem => ?_⟩
    (isSteady_eccentricitySq least_pos steady_l steady_r l_nonneg least_le)
    (tsum_nonneg fun k => ?_) fun x x_mem y y_mem =>
      abs_spanTail_sub_le top_lt (mem x x_mem).1 (le_top x x_mem) (mem y y_mem).1 (le_top y y_mem)
  · obtain ⟨m_nonneg, m_lt⟩ := mem x x_mem
    have least := third_le_spanTail m_nonneg m_lt
    rw [Real.norm_of_nonneg (by linarith)]
    refine (spanTail_le m_nonneg m_lt).trans ?_
    have := le_top x x_mem
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  · have share : least / max B least ≤ 1 := div_le_one_of_le₀ (le_max_right _ _) wide_pos.le
    have : 0 ≤ top := sub_nonneg.mpr (pow_le_one₀ (by positivity) share)
    positivity

/-- What the drags along the axis and on tumbling divide by is steady, and so is its inverse. -/
private theorem isSteady_inv_denominator : IsSteady S fun x =>
    (1 + (1 + eccentricitySq (l x) (r x)) * spanTail (eccentricitySq (l x) (r x)))⁻¹ := by
  have m := isSteady_eccentricitySq least_pos steady_l steady_r l_nonneg least_le
  have tail := isSteady_spanTail least_pos steady_l steady_r l_nonneg least_le
  refine ((IsSteady.const 1).add (((IsSteady.const 1).add m).mul tail)).inv one_pos
    fun x x_mem => ?_
  obtain ⟨m_nonneg, m_lt⟩ :=
    eccentricitySq_mem (l_nonneg x x_mem) (least_pos.trans_le (least_le x x_mem))
  exact one_le_denominator m_nonneg m_lt

/-- **The drag along the axis has no jump** as the length and the radius of a cell change. -/
theorem isSteady_dragAlong : IsSteady S fun x => dragAlong μ (l x) (r x) := by
  unfold dragAlong
  simp only [div_eq_mul_inv (4 / 3 : ℝ)]
  exact ((IsSteady.const _).mul (isSteady_halfLength steady_l steady_r)).mul ((IsSteady.const _).mul
    (isSteady_inv_denominator least_pos steady_l steady_r l_nonneg least_le))

/-- **The drag across the axis has no jump.** -/
theorem isSteady_dragAcross : IsSteady S fun x => dragAcross μ (l x) (r x) := by
  have m := isSteady_eccentricitySq least_pos steady_l steady_r l_nonneg least_le
  have tail := isSteady_spanTail least_pos steady_l steady_r l_nonneg least_le
  unfold dragAcross
  simp only [div_eq_mul_inv (8 / 3 : ℝ)]
  refine ((IsSteady.const _).mul (isSteady_halfLength steady_l steady_r)).mul
    ((IsSteady.const _).mul (((IsSteady.const 3).add
      ((((IsSteady.const 3).mul m).sub (.const 1)).mul tail)).inv one_pos fun x x_mem => ?_))
  obtain ⟨m_nonneg, m_lt⟩ :=
    eccentricitySq_mem (l_nonneg x x_mem) (least_pos.trans_le (least_le x x_mem))
  exact one_le_denominator_across m_nonneg m_lt

/-- **The drag on tumbling has no jump.** -/
theorem isSteady_dragTumble : IsSteady S fun x => dragTumble μ (l x) (r x) := by
  have m := isSteady_eccentricitySq least_pos steady_l steady_r l_nonneg least_le
  have half := isSteady_halfLength steady_l steady_r
  have cube : IsSteady S fun x => (l x / 2 + r x) ^ 3 := by
    simpa only [pow_succ, pow_zero, one_mul] using (half.mul half).mul half
  unfold dragTumble
  simp only [div_eq_mul_inv _ (1 + (1 + eccentricitySq _ _) * _)]
  exact ((IsSteady.const _).mul cube).mul (((IsSteady.const _).mul ((IsSteady.const 2).sub m)).mul
    (isSteady_inv_denominator least_pos steady_l steady_r l_nonneg least_le))

end Steady

end MicroSimulator
