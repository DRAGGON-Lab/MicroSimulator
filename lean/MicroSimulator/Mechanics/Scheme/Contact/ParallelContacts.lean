module

public import MicroSimulator.Mechanics.Scheme.Contact.SurfaceDistance /- sq_sub_held_le -/

/-!
# The two contacts of rods that lie side by side

Two rods that cross touch at one point, and `ClosestPoints` finds it. Two rods that lie side by
side touch along a stretch, and one contact point there would let them pivot about it. So for a
nearly parallel pair the narrow phase places *two* contacts, at the two ends of the stretch where
the rods overlap, and gives each the weight `1/√2`.

Write the first rod as `c₁ + t a`, `|t| ≤ h₁`, and the second as `c₂ + r b`, `|r| ≤ h₂`, with unit
axes. The second rod's center has coordinate `m = ⟪c₂ - c₁, a⟫` along the first, and its
projection covers `[m - h₂ |⟪a, b⟫|, m + h₂ |⟪a, b⟫|]`. The *overlap* is the part of that interval
inside `[-h₁, h₁]`. For each end `t` of the overlap the kernel takes the point `x = c₁ + t a` of
the first rod and the point of the second rod nearest to it, at `r = clamp(⟪x - c₂, b⟫)`.

* The clamped projection is the nearest point of a segment to a point, for any two rods.
* For rods that are exactly parallel, `b = ±a`, every point of the overlap projects inside the
  second rod, and the two points are then as close as any two points of the two *lines*. So each
  of the two contacts is a closest pair of the two rods, and the gap the solver sees at each is
  the gap between the rods.
* The two weights have squares that sum to one, so the pair presses with the weight of one
  contact.

The kernel applies this to rods within a tolerance of parallel; the statements here are for
exactly parallel rods.

The engine computes this in `capsule_contact_points`, in `cpp/cpu/kernels/cell_contacts.hpp`,
`cpp/cuda/kernels/cell_contacts.cuh`, and `cpp/metal/kernels/cell_contacts.metal`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

open Numerics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c a x c₁ c₂ b : E}
  {h h₁ h₂ m t σ : ℝ}

/-- **The parameter of the point of a segment nearest to `x`**: the projection of `x` on the
segment's line, held to the segment. -/
noncomputable def segmentNearest (c a : E) (h : ℝ) (x : E) : ℝ :=
  max (-h) (min h ⟪x - c, a⟫)

/-- The squared distance from `x` to a point of a line with unit direction. -/
theorem norm_sub_line_sq (unit_a : ‖a‖ = 1) (t : ℝ) :
    ‖x - (c + t • a)‖ ^ 2 = ‖x - c‖ ^ 2 - ⟪x - c, a⟫ ^ 2 + (⟪x - c, a⟫ - t) ^ 2 := by
  have split : x - (c + t • a) = (x - c) - t • a := by abel
  rw [split, norm_sub_sq_real, inner_smul_right, norm_smul, unit_a, mul_one, Real.norm_eq_abs,
    sq_abs]
  ring

/-- **The clamped projection is the nearest point of a segment.** No point `c + t a` of the
segment, `|t| ≤ h`, is nearer to `x`. -/
theorem norm_sub_segmentNearest_le (unit_a : ‖a‖ = 1) (on_segment : |t| ≤ h) :
    ‖x - (c + segmentNearest c a h x • a)‖ ≤ ‖x - (c + t • a)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_line_sq unit_a, norm_sub_line_sq unit_a]
  have held := sq_sub_held_le (d := ⟪x - c, a⟫) on_segment
  unfold segmentNearest
  linarith

/-- **The start of the overlap**, in the first rod's coordinate, for rods whose axes have the
inner product `d`. -/
noncomputable def overlapBegin (h₁ h₂ m d : ℝ) : ℝ :=
  max (-h₁) (m - h₂ * |d|)

/-- **The end of the overlap**, in the first rod's coordinate, for rods whose axes have the
inner product `d`. -/
noncomputable def overlapEnd (h₁ h₂ m d : ℝ) : ℝ :=
  min (m + h₂ * |d|) h₁

/-- **A point of the overlap is on the first rod and within the second's projection.** -/
theorem abs_le_of_mem_overlap {d : ℝ} (after : overlapBegin h₁ h₂ m d ≤ t)
    (before : t ≤ overlapEnd h₁ h₂ m d) : |t| ≤ h₁ ∧ |t - m| ≤ h₂ * |d| := by
  have begin_first := (le_max_left (-h₁) (m - h₂ * |d|)).trans after
  have begin_second := (le_max_right (-h₁) (m - h₂ * |d|)).trans after
  have end_first := before.trans (min_le_right (m + h₂ * |d|) h₁)
  have end_second := before.trans (min_le_left (m + h₂ * |d|) h₁)
  exact ⟨abs_le.mpr ⟨begin_first, end_first⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **A point of the overlap is within the second rod's half length of its center's
coordinate**, since the inner product of two unit axes is at most one in size. -/
theorem abs_sub_le_of_mem_overlap {d : ℝ} (h₂_nonneg : 0 ≤ h₂) (d_le_one : |d| ≤ 1)
    (after : overlapBegin h₁ h₂ m d ≤ t) (before : t ≤ overlapEnd h₁ h₂ m d) : |t - m| ≤ h₂ :=
  (abs_le_of_mem_overlap after before).2.trans (mul_le_of_le_one_right h₂_nonneg d_le_one)

/-- **Each contact of two parallel rods is a closest pair of their lines.** For unit `a`,
`b = σ a` with `σ² = 1`, and a point `x = c₁ + t a` of the overlap, the point of the second rod
nearest to `x` is as near as any two points of the two lines are to each other. -/
theorem norm_parallel_contact_le (unit_a : ‖a‖ = 1) (parallel : b = σ • a) (sign : σ ^ 2 = 1)
    (in_overlap : |t - ⟪c₂ - c₁, a⟫| ≤ h₂) (u r : ℝ) :
    ‖(c₁ + t • a) - (c₂ + segmentNearest c₂ b h₂ (c₁ + t • a) • b)‖ ≤
      ‖(c₁ + u • a) - (c₂ + r • b)‖ := by
  have normal_square : ⟪a, a⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, unit_a, one_pow]
  have unit_b : ‖b‖ = 1 := by
    have abs_sign : |σ| = 1 := by
      have squared : |σ| ^ 2 = 1 := by rw [sq_abs, sign]
      nlinarith [abs_nonneg σ]
    rw [parallel, norm_smul, Real.norm_eq_abs, abs_sign, unit_a, mul_one]
  have reversed : ⟪c₂ - c₁, a⟫ = -⟪c₁ - c₂, a⟫ := by
    rw [← neg_sub c₁ c₂, inner_neg_left]
  -- the projection of the first rod's point on the second rod
  have projection : ⟪c₁ + t • a - c₂, b⟫ = σ * (⟪c₁ - c₂, a⟫ + t) := by
    have split : c₁ + t • a - c₂ = (c₁ - c₂) + t • a := by abel
    rw [split, parallel, inner_smul_right, inner_add_left, inner_smul_left, normal_square]
    simp
  have inside : |⟪c₁ + t • a - c₂, b⟫| ≤ h₂ := by
    have abs_sign : |σ| = 1 := by
      have squared : |σ| ^ 2 = 1 := by rw [sq_abs, sign]
      nlinarith [abs_nonneg σ]
    rw [projection, abs_mul, abs_sign, one_mul]
    rw [reversed] at in_overlap
    have same : t - -⟪c₁ - c₂, a⟫ = ⟪c₁ - c₂, a⟫ + t := by ring
    rwa [same] at in_overlap
  have unclamped : segmentNearest c₂ b h₂ (c₁ + t • a) = ⟪c₁ + t • a - c₂, b⟫ := by
    obtain ⟨lower, upper⟩ := abs_le.mp inside
    unfold segmentNearest
    rw [min_eq_right upper, max_eq_right lower]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  -- the contact is the perpendicular between the lines
  have contact : ‖(c₁ + t • a) - (c₂ + segmentNearest c₂ b h₂ (c₁ + t • a) • b)‖ ^ 2 =
      ‖c₁ - c₂‖ ^ 2 - ⟪c₁ - c₂, a⟫ ^ 2 := by
    rw [norm_sub_line_sq unit_b, unclamped, sub_self]
    have split : c₁ + t • a - c₂ = (c₁ - c₂) + t • a := by abel
    rw [projection, split, norm_add_sq_real, inner_smul_right, norm_smul, unit_a, mul_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sign]
  have any : ‖(c₁ + u • a) - (c₂ + r • b)‖ ^ 2 =
      ‖c₁ - c₂‖ ^ 2 - ⟪c₁ - c₂, a⟫ ^ 2 + (⟪c₁ - c₂, a⟫ + (u - r * σ)) ^ 2 := by
    have split : (c₁ + u • a) - (c₂ + r • b) = (c₁ - c₂) + (u - r * σ) • a := by
      rw [parallel, smul_smul]
      module
    rw [split, norm_add_sq_real, inner_smul_right, norm_smul, unit_a, mul_one, Real.norm_eq_abs,
      sq_abs]
    ring
  rw [contact, any]
  nlinarith [sq_nonneg (⟪c₁ - c₂, a⟫ + (u - r * σ))]

/-- **The two contacts press with the weight of one**: `(1/√2)² + (1/√2)² = 1`. -/
theorem two_contact_weights : (1 / √2) ^ 2 + (1 / √2) ^ 2 = (1 : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

end MicroSimulator
