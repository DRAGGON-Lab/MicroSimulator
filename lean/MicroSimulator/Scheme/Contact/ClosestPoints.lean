module

public import Mathlib.Analysis.InnerProductSpace.Basic /- ⟪x, y⟫, the Cauchy-Schwarz inequality -/

/-!
# The closest points of two segments

Two rods touch where their centerlines come closest, so the narrow phase of contact detection
finds, for each candidate pair, the closest points of two segments. The segments are
`p₁ + s d₁` and `p₂ + t d₂` for parameters `s` and `t` between zero and one, and the squared
distance between two of their points is

  `a s² - 2 b s t + e t² + 2 c s - 2 f t + ‖p₁ - p₂‖²`,

with `a = ⟪d₁, d₁⟫`, `b = ⟪d₁, d₂⟫`, `e = ⟪d₂, d₂⟫`, and `c` and `f` the inner products of the
two directions with the offset `p₁ - p₂`. The task is to minimize this over the unit square.

The engine uses the algorithm of Ericson (*Real-Time Collision Detection*, 2005).

1. Take the first parameter of the closest points of the two *lines*, held to the segment:
   `s = clamp((b f - c e) / (a e - b²))`, or zero where the lines are parallel.
2. Take the second parameter that is closest to it on the second line, `t = (b s + f) / e`.
3. If `t` falls before the segment, set `t = 0` and take the best first parameter for that,
   `s = clamp(-c / a)`. If it falls beyond, set `t = 1` and `s = clamp((b - c) / a)`.

A segment of no length is a point, and then one clamp suffices.

## Why it is right

The objective is a convex quadratic, so a pair of parameters is the minimum over the square as
soon as *neither can be improved alone*: moving `s` toward any value of its segment does not
lower the objective to first order, and the same for `t`. That is `segmentObjective_le`.

Where step 3 does nothing, the pair is the best `t` for its `s` by step 2, and the best `s` given
that `t` follows it, by step 1. Where step 3 acts, say at `t = 0`, the new `s` is the best for
`t = 0` by construction, and what has to be shown is that `t = 0` is still the best `t` for the
*new* `s`, although it was chosen for the old one. Write `g(s) = b s + f`, which is negative at
the old `s`. If it were positive at the new one, the two facts that each `s` is best for its own
problem would give

  `g(s_new) · b (s_new - s_old) ≤ -(a e - b²) (s_new - s_old)² ≤ 0`,

while both factors on the left are positive. So `g(s_new) ≤ 0`, and `t = 0` is the best. The case
`t = 1` is the same with the signs exchanged.

The proof uses the inner products only through the relations of `IsSegmentData`: the
Cauchy-Schwarz inequality, and that parallel directions see the offset alike.

The engine tests against a small tolerance where this module tests against zero, so that it
never divides by a length or a determinant that rounding has made meaningless. The statement here
is for exact arithmetic.
-/

@[expose] public section

namespace MicroSimulator

/-- **A parameter held to its segment**, `clamp(x, 0, 1)`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

/-- A held parameter is at least zero. -/
theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _
/-- A held parameter is at most one. -/
theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- **What holding a parameter leaves undone points away from the segment**:
`(x - clamp x) (y - clamp x) ≤ 0` for every `y` of the segment. -/
theorem clamp01_mul_nonpos (x : ℝ) {y : ℝ} (y_nonneg : 0 ≤ y) (y_le : y ≤ 1) :
    (x - clamp01 x) * (y - clamp01 x) ≤ 0 := by
  unfold clamp01
  rcases le_total x 0 with x_low | x_pos
  · rw [min_eq_right (x_low.trans zero_le_one), max_eq_left x_low]
    nlinarith
  · rcases le_total x 1 with x_in | x_high
    · rw [min_eq_right x_in, max_eq_right x_pos]
      simp
    · rw [min_eq_left x_high, max_eq_right zero_le_one]
      nlinarith

/-- **The objective**: the squared distance between the points of the two segments at the
parameters `s` and `t`, less the squared distance between their starts. -/
def segmentObjective (a b c e f s t : ℝ) : ℝ :=
  a * s ^ 2 - 2 * b * s * t + e * t ^ 2 + 2 * c * s - 2 * f * t

/-- **The first guess**: the first parameter of the closest points of the two lines, held to the
segment, or zero where the lines are parallel. -/
noncomputable def firstGuess (a b c e f : ℝ) : ℝ :=
  if 0 < a * e - b ^ 2 then clamp01 ((b * f - c * e) / (a * e - b ^ 2)) else 0

/-- **The second guess**: the parameter of the point of the second line closest to the first
guess. -/
noncomputable def secondGuess (a b c e f : ℝ) : ℝ :=
  (b * firstGuess a b c e f + f) / e

/-- **The parameters of the closest points of two segments.** The engine computes them in
`capsule_closest_points`, in `cpp/cpu/kernels/cell_contacts.hpp`,
`cpp/cuda/kernels/cell_contacts.cuh`, and `cpp/metal/kernels/cell_contacts.metal`, with a
tolerance in place of each test against zero. -/
noncomputable def closestParameters (a b c e f : ℝ) : ℝ × ℝ :=
  if a ≤ 0 ∧ e ≤ 0 then (0, 0)
  else if a ≤ 0 then (0, clamp01 (f / e))
  else if e ≤ 0 then (clamp01 (-c / a), 0)
  else if secondGuess a b c e f < 0 then (clamp01 (-c / a), 0)
  else if 1 < secondGuess a b c e f then (clamp01 ((b - c) / a), 1)
  else (firstGuess a b c e f, secondGuess a b c e f)

/-- **A pair of parameters that neither can improve alone is the closest.** If moving `s` toward
any value of its segment does not lower the objective to first order, and the same for `t`, then
no pair of the square has a smaller objective. -/
theorem segmentObjective_le {a b c e f s₀ t₀ s t : ℝ} (a_nonneg : 0 ≤ a) (e_nonneg : 0 ≤ e)
    (schwarz : b ^ 2 ≤ a * e)
    (first : 0 ≤ (a * s₀ - b * t₀ + c) * (s - s₀))
    (second : 0 ≤ (e * t₀ - b * s₀ - f) * (t - t₀)) :
    segmentObjective a b c e f s₀ t₀ ≤ segmentObjective a b c e f s t := by
  have form : 0 ≤ a * (s - s₀) ^ 2 - 2 * b * (s - s₀) * (t - t₀) + e * (t - t₀) ^ 2 := by
    rcases a_nonneg.eq_or_lt with a_zero | a_pos
    · have b_zero : b = 0 := by nlinarith [sq_nonneg b]
      rw [← a_zero, b_zero]
      nlinarith [mul_nonneg e_nonneg (sq_nonneg (t - t₀))]
    · have scaled :
          0 ≤ a * (a * (s - s₀) ^ 2 - 2 * b * (s - s₀) * (t - t₀) + e * (t - t₀) ^ 2) := by
        have square := sq_nonneg (a * (s - s₀) - b * (t - t₀))
        have rest := mul_nonneg (sub_nonneg.mpr schwarz) (sq_nonneg (t - t₀))
        nlinarith
      exact nonneg_of_mul_nonneg_right scaled a_pos
  unfold segmentObjective
  nlinarith

/-- **What two segments give the algorithm**: the inner products of their directions with each
other and with the offset between their starts, and the relations those products satisfy. -/
structure IsSegmentData (a b c e f : ℝ) : Prop where
  /-- the squared length of the first segment is not negative -/
  a_nonneg : 0 ≤ a
  /-- the squared length of the second segment is not negative -/
  e_nonneg : 0 ≤ e
  /-- the Cauchy-Schwarz inequality for the two directions -/
  schwarz : b ^ 2 ≤ a * e
  /-- a first segment of no length is a point -/
  first_point : a ≤ 0 → b = 0 ∧ c = 0
  /-- a second segment of no length is a point -/
  second_point : e ≤ 0 → b = 0 ∧ f = 0
  /-- parallel segments see the offset alike -/
  parallel : a * e = b ^ 2 → b * f = c * e

variable {a b c e f : ℝ}

/-- The first guess lies on its segment. -/
theorem firstGuess_mem : 0 ≤ firstGuess a b c e f ∧ firstGuess a b c e f ≤ 1 := by
  unfold firstGuess
  split_ifs
  · exact ⟨clamp01_nonneg _, clamp01_le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- **The first guess cannot be improved** while the second parameter follows it along its
line. -/
theorem firstGuess_optimal (data : IsSegmentData a b c e f) {y : ℝ} (y_nonneg : 0 ≤ y)
    (y_le : y ≤ 1) :
    0 ≤ ((a * e - b ^ 2) * firstGuess a b c e f - (b * f - c * e)) *
      (y - firstGuess a b c e f) := by
  unfold firstGuess
  split_ifs with apart
  · have clamped := clamp01_mul_nonpos ((b * f - c * e) / (a * e - b ^ 2)) y_nonneg y_le
    set x := (b * f - c * e) / (a * e - b ^ 2) with x_def
    have numerator : b * f - c * e = (a * e - b ^ 2) * x := by
      rw [x_def, mul_div_cancel₀ _ apart.ne']
    rw [numerator]
    nlinarith
  · have parallel : a * e = b ^ 2 := by
      have at_most := data.schwarz
      linarith [not_lt.mp apart]
    have consistent := data.parallel parallel
    rw [mul_zero, consistent]
    simp

/-- **The algorithm minimizes the objective** over the two segments. -/
theorem closestParameters_isMin (data : IsSegmentData a b c e f) {s t : ℝ}
    (s_nonneg : 0 ≤ s) (s_le : s ≤ 1) (t_nonneg : 0 ≤ t) (t_le : t ≤ 1) :
    segmentObjective a b c e f (closestParameters a b c e f).1 (closestParameters a b c e f).2 ≤
      segmentObjective a b c e f s t := by
  have a_nonneg := data.a_nonneg
  have e_nonneg := data.e_nonneg
  unfold closestParameters
  by_cases a_zero : a ≤ 0
  · obtain ⟨b_zero, c_zero⟩ := data.first_point a_zero
    by_cases e_zero : e ≤ 0
    · obtain ⟨-, f_zero⟩ := data.second_point e_zero
      simp only [a_zero, e_zero, and_self, ↓reduceIte]
      apply segmentObjective_le a_nonneg e_nonneg data.schwarz
      · rw [b_zero, c_zero]; simp [le_antisymm a_zero a_nonneg]
      · rw [b_zero, f_zero]; simp [le_antisymm e_zero e_nonneg]
    · have e_pos : 0 < e := not_le.mp e_zero
      simp only [a_zero, e_zero, and_false, ↓reduceIte]
      apply segmentObjective_le a_nonneg e_nonneg data.schwarz
      · rw [b_zero, c_zero]; simp [le_antisymm a_zero a_nonneg]
      · have clamped := clamp01_mul_nonpos (f / e) t_nonneg t_le
        set t₀ := clamp01 (f / e)
        have scaled : 0 ≤ e * (-((f / e - t₀) * (t - t₀))) :=
          mul_nonneg e_pos.le (neg_nonneg.mpr clamped)
        have expanded : e * (-((f / e - t₀) * (t - t₀))) = (e * t₀ - b * 0 - f) * (t - t₀) := by
          rw [b_zero]
          field_simp
          ring
        rw [← expanded]
        exact scaled
  · have a_pos : 0 < a := not_le.mp a_zero
    by_cases e_zero : e ≤ 0
    · obtain ⟨b_zero, f_zero⟩ := data.second_point e_zero
      simp only [a_zero, e_zero, false_and, ↓reduceIte]
      apply segmentObjective_le a_nonneg e_nonneg data.schwarz
      · have clamped := clamp01_mul_nonpos (-c / a) s_nonneg s_le
        set s₀ := clamp01 (-c / a)
        have scaled : 0 ≤ a * (-((-c / a - s₀) * (s - s₀))) :=
          mul_nonneg a_pos.le (neg_nonneg.mpr clamped)
        have expanded : a * (-((-c / a - s₀) * (s - s₀))) = (a * s₀ - b * 0 + c) * (s - s₀) := by
          rw [b_zero]
          field_simp
          ring
        rw [← expanded]
        exact scaled
      · rw [b_zero, f_zero]; simp [le_antisymm e_zero e_nonneg]
    · have e_pos : 0 < e := not_le.mp e_zero
      simp only [a_zero, e_zero, false_and, ↓reduceIte]
      obtain ⟨first_nonneg, first_le⟩ := firstGuess_mem (a := a) (b := b) (c := c) (e := e) (f := f)
      set s₁ := firstGuess a b c e f with s₁_def
      have second_eq : secondGuess a b c e f = (b * s₁ + f) / e := rfl
      set t₁ := secondGuess a b c e f with t₁_def
      have g₁_eq : b * s₁ + f = e * t₁ := by
        rw [second_eq]
        field_simp
      have denominator_nonneg : 0 ≤ a * e - b ^ 2 := sub_nonneg.mpr data.schwarz
      by_cases below : t₁ < 0
      · simp only [below, ↓reduceIte]
        set s₀ := clamp01 (-c / a) with s₀_def
        have s₀_nonneg : 0 ≤ s₀ := clamp01_nonneg _
        have s₀_le : s₀ ≤ 1 := clamp01_le_one _
        have clamped : ∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ (a * s₀ + c) * (y - s₀) := by
          intro y y_nonneg y_le
          have vi := clamp01_mul_nonpos (-c / a) y_nonneg y_le
          have c_eq : -c = a * (-c / a) := by field_simp
          rw [← s₀_def] at vi
          nlinarith
        have at_most : b * s₀ + f ≤ 0 := by
          by_contra positive
          have positive : 0 < b * s₀ + f := not_le.mp positive
          have guess := firstGuess_optimal data s₀_nonneg s₀_le
          rw [← s₁_def] at guess
          have here := clamped s₁ first_nonneg first_le
          have g₁_neg : b * s₁ + f < 0 := by
            rw [g₁_eq]
            exact mul_neg_of_pos_of_neg e_pos below
          have moved : 0 < b * (s₀ - s₁) := by linarith
          have product : (b * s₀ + f) * (b * (s₀ - s₁)) ≤ 0 := by
            nlinarith [sq_nonneg (s₀ - s₁), mul_nonneg denominator_nonneg (sq_nonneg (s₀ - s₁))]
          nlinarith [mul_pos positive moved]
        apply segmentObjective_le a_nonneg e_nonneg data.schwarz
        · have := clamped s s_nonneg s_le
          simpa using this
        · nlinarith
      · by_cases above : 1 < t₁
        · simp only [below, above, ↓reduceIte]
          set s₀ := clamp01 ((b - c) / a) with s₀_def
          have s₀_nonneg : 0 ≤ s₀ := clamp01_nonneg _
          have s₀_le : s₀ ≤ 1 := clamp01_le_one _
          have clamped : ∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ (a * s₀ - b + c) * (y - s₀) := by
            intro y y_nonneg y_le
            have vi := clamp01_mul_nonpos ((b - c) / a) y_nonneg y_le
            have c_eq : b - c = a * ((b - c) / a) := by field_simp
            rw [← s₀_def] at vi
            nlinarith
          have at_least : e ≤ b * s₀ + f := by
            by_contra short
            have short : b * s₀ + f < e := not_le.mp short
            have guess := firstGuess_optimal data s₀_nonneg s₀_le
            rw [← s₁_def] at guess
            have here := clamped s₁ first_nonneg first_le
            have g₁_gt : e < b * s₁ + f := by
              rw [g₁_eq]
              nlinarith
            have moved : b * (s₀ - s₁) < 0 := by linarith
            have product : (e - (b * s₀ + f)) * (-(b * (s₀ - s₁))) ≤ 0 := by
              nlinarith [sq_nonneg (s₀ - s₁),
                mul_nonneg denominator_nonneg (sq_nonneg (s₀ - s₁))]
            nlinarith [mul_pos (sub_pos.mpr short) (neg_pos.mpr moved)]
          apply segmentObjective_le a_nonneg e_nonneg data.schwarz
          · have := clamped s s_nonneg s_le
            simpa [mul_one] using this
          · nlinarith
        · simp only [below, above, ↓reduceIte]
          apply segmentObjective_le a_nonneg e_nonneg data.schwarz
          · have guess := firstGuess_optimal data s_nonneg s_le
            rw [← s₁_def] at guess
            have expanded : (a * e - b ^ 2) * s₁ - (b * f - c * e) =
                e * (a * s₁ - b * t₁ + c) := by
              have : b * t₁ * e = b * (b * s₁ + f) := by rw [g₁_eq]; ring
              nlinarith
            rw [expanded] at guess
            have scaled : 0 ≤ e * ((a * s₁ - b * t₁ + c) * (s - s₁)) := by nlinarith
            exact nonneg_of_mul_nonneg_right scaled e_pos
          · have balanced : e * t₁ - b * s₁ - f = 0 := by linarith
            rw [balanced, zero_mul]

/-- The parameters the algorithm returns lie on their segments. -/
theorem closestParameters_mem :
    (0 ≤ (closestParameters a b c e f).1 ∧ (closestParameters a b c e f).1 ≤ 1) ∧
      (0 ≤ (closestParameters a b c e f).2 ∧ (closestParameters a b c e f).2 ≤ 1) := by
  have guess := firstGuess_mem (a := a) (b := b) (c := c) (e := e) (f := f)
  unfold closestParameters
  split_ifs with both first second below above
  · exact ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  · exact ⟨⟨le_rfl, zero_le_one⟩, clamp01_nonneg _, clamp01_le_one _⟩
  · exact ⟨⟨clamp01_nonneg _, clamp01_le_one _⟩, le_rfl, zero_le_one⟩
  · exact ⟨⟨clamp01_nonneg _, clamp01_le_one _⟩, le_rfl, zero_le_one⟩
  · exact ⟨⟨clamp01_nonneg _, clamp01_le_one _⟩, zero_le_one, le_rfl⟩
  · exact ⟨guess, not_lt.mp below, not_lt.mp above⟩

section Segments

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d₁ d₂ r : E)

/-- The inner products of two directions and an offset are the data of two segments. -/
theorem isSegmentData_inner :
    IsSegmentData ⟪d₁, d₁⟫ ⟪d₁, d₂⟫ ⟪d₁, r⟫ ⟪d₂, d₂⟫ ⟪d₂, r⟫ where
  a_nonneg := real_inner_self_nonneg
  e_nonneg := real_inner_self_nonneg
  schwarz := by
    have bound := real_inner_mul_inner_self_le d₁ d₂
    nlinarith
  first_point degenerate := by
    have zero : d₁ = 0 := inner_self_eq_zero.mp (le_antisymm degenerate real_inner_self_nonneg)
    simp [zero]
  second_point degenerate := by
    have zero : d₂ = 0 := inner_self_eq_zero.mp (le_antisymm degenerate real_inner_self_nonneg)
    simp [zero]
  parallel aligned := by
    by_cases point : ⟪d₂, d₂⟫ = 0
    · have zero : d₂ = 0 := inner_self_eq_zero.mp point
      simp [zero]
    · set k := ⟪d₁, d₂⟫ / ⟪d₂, d₂⟫ with k_def
      have no_rest : ⟪d₁ - k • d₂, d₁ - k • d₂⟫ = 0 := by
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          real_inner_comm d₁ d₂, RCLike.conj_to_real]
        rw [k_def]
        field_simp
        nlinarith
      have multiple : d₁ = k • d₂ := sub_eq_zero.mp (inner_self_eq_zero.mp no_rest)
      have projected : ⟪d₁, r⟫ = k * ⟪d₂, r⟫ := by
        nth_rewrite 1 [multiple]
        rw [inner_smul_left, RCLike.conj_to_real]
      rw [projected, k_def]
      field_simp

/-- The squared distance between two points of two segments is the objective plus the squared
distance between their starts. -/
theorem norm_sub_sq_eq_segmentObjective (p₁ p₂ : E) (s t : ℝ) :
    ‖(p₁ + s • d₁) - (p₂ + t • d₂)‖ ^ 2 =
      segmentObjective ⟪d₁, d₁⟫ ⟪d₁, d₂⟫ ⟪d₁, p₁ - p₂⟫ ⟪d₂, d₂⟫ ⟪d₂, p₁ - p₂⟫ s t
        + ‖p₁ - p₂‖ ^ 2 := by
  have rearranged : (p₁ + s • d₁) - (p₂ + t • d₂) = (p₁ - p₂) + (s • d₁ - t • d₂) := by abel
  rw [rearranged, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  unfold segmentObjective
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, real_inner_comm d₁ d₂, real_inner_comm d₁ (p₁ - p₂),
    real_inner_comm d₂ (p₁ - p₂)]
  ring

/-- **The algorithm returns the closest points.** No two points of the segments from `p₁` along
`d₁` and from `p₂` along `d₂` are closer than the two it finds. -/
theorem closestParameters_closest (p₁ p₂ : E) {s t : ℝ} (s_nonneg : 0 ≤ s) (s_le : s ≤ 1)
    (t_nonneg : 0 ≤ t) (t_le : t ≤ 1) :
    let found := closestParameters ⟪d₁, d₁⟫ ⟪d₁, d₂⟫ ⟪d₁, p₁ - p₂⟫ ⟪d₂, d₂⟫ ⟪d₂, p₁ - p₂⟫
    ‖(p₁ + found.1 • d₁) - (p₂ + found.2 • d₂)‖ ≤ ‖(p₁ + s • d₁) - (p₂ + t • d₂)‖ := by
  intro found
  have least := closestParameters_isMin (isSegmentData_inner d₁ d₂ (p₁ - p₂)) s_nonneg s_le
    t_nonneg t_le
  have squared : ‖(p₁ + found.1 • d₁) - (p₂ + found.2 • d₂)‖ ^ 2 ≤
      ‖(p₁ + s • d₁) - (p₂ + t • d₂)‖ ^ 2 := by
    rw [norm_sub_sq_eq_segmentObjective, norm_sub_sq_eq_segmentObjective]
    linarith
  exact le_of_sq_le_sq squared (norm_nonneg _)

end Segments

end MicroSimulator
