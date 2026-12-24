module

public import Mathlib.Analysis.InnerProductSpace.Basic /- inner product -/
public import Mathlib.Topology.Algebra.Order.Group /- continuity of the larger of two numbers -/
public import Mathlib.Topology.Instances.Real.Lemmas /- continuity of arithmetic -/
public import Mathlib.Topology.Order.IntermediateValue /- fixed points on an interval -/

/-!
# The closest points of two rods

Write the centerline of one rod as `c₁ + s a`, `|s| ≤ h₁`, and of another as `c₂ + t b`, `|t| ≤ h₂`,
with unit axes. For a point of one, the nearest point of the other is the projection held to the
segment. So the closest points of the two are places `s` and `t` that each project to the other,

  `s = clamp_h₁ (⟪a, b⟫ t - d)`,   `t = clamp_h₂ (⟪a, b⟫ s + e)`,

for `d = ⟪a, c₁ - c₂⟫` and `e = ⟪b, c₁ - c₂⟫` (`AreClosest`).

Going from one rod to the other shortens a change by the factor `|⟪a, b⟫|`. So the places are unique
unless the rods are parallel, and they move at most `2 / σ²` times as fast as
`⟪a, b⟫ t`, `d`, `e`, and the half-lengths do, for the sine `σ` of the angle between the rods
(`AreClosest.dist_le`). Where the rods come close to parallel the places can move without bound,
which is why a law of contact uses them with a factor that falls as `σ²`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **A number held to the interval** from `-h` to `h`. -/
def held (h x : ℝ) : ℝ :=
  max (-h) (min h x)

/-- A number held to an interval lies in it. -/
theorem abs_held_le {h : ℝ} (h_nonneg : 0 ≤ h) (x : ℝ) : |held h x| ≤ h :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- **Holding moves no two numbers apart**, and moves by at most as much as its interval does. -/
theorem abs_held_sub_le (h h' x y : ℝ) : |held h x - held h' y| ≤ max |h - h'| |x - y| := by
  unfold held
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (abs_min_sub_min_le_max _ _ _ _))
  rw [neg_sub_neg, abs_sub_comm]
  exact le_max_left _ _

/-- **The places of the closest points** of two rods with half-lengths `h₁` and `h₂`, whose axes
have the inner product `μ`. -/
structure AreClosest (h₁ h₂ μ d e s t : ℝ) : Prop where
  /-- the first place is where the second projects to -/
  first : s = held h₁ (μ * t - d)
  /-- the second place is where the first projects to -/
  second : t = held h₂ (μ * s + e)

variable {h₁ h₂ μ d e s t h₁' h₂' μ' d' e' s' t' : ℝ}

/-- **Closest points move no faster than rods that are not parallel do**, up to a factor. -/
theorem AreClosest.dist_le (closest : AreClosest h₁ h₂ μ d e s t)
    (closest' : AreClosest h₁' h₂' μ' d' e' s' t') {ε H : ℝ} (first_le : |s'| ≤ H)
    (second_le : |t'| ≤ H) (first_length : |h₁ - h₁'| ≤ ε) (second_length : |h₂ - h₂'| ≤ ε)
    (first_near : |d - d'| ≤ ε) (second_near : |e - e'| ≤ ε) (turned : |μ - μ'| ≤ ε)
    (μ_le : |μ| ≤ 1) :
    (1 - μ ^ 2) * max |s - s'| |t - t'| ≤ 2 * (1 + H) * ε := by
  have ε_nonneg : 0 ≤ ε := (abs_nonneg _).trans turned
  have H_nonneg : 0 ≤ H := (abs_nonneg _).trans first_le
  set m := max |s - s'| |t - t'| with m_eq
  have m_nonneg : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
  -- What the inner product of the axes does to a place that has moved.
  have product {x x' : ℝ} (near : |x - x'| ≤ m) (x'_le : |x'| ≤ H) :
      |μ * x - μ' * x'| ≤ |μ| * m + H * ε := by
    calc |μ * x - μ' * x'| = |μ * (x - x') + (μ - μ') * x'| := by ring_nf
      _ ≤ |μ| * |x - x'| + |μ - μ'| * |x'| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
      _ ≤ |μ| * m + ε * H := by gcongr
      _ = |μ| * m + H * ε := by ring
  have step : m ≤ |μ| * m + (1 + H) * ε := by
    have wide : ε ≤ |μ| * m + (1 + H) * ε := by
      nlinarith [mul_nonneg (abs_nonneg μ) m_nonneg, mul_nonneg H_nonneg ε_nonneg]
    refine max_le ?_ ?_
    · rw [closest.first, closest'.first]
      refine (abs_held_sub_le _ _ _ _).trans (max_le (first_length.trans wide) ?_)
      calc |μ * t - d - (μ' * t' - d')| = |(μ * t - μ' * t') - (d - d')| := by ring_nf
        _ ≤ |μ * t - μ' * t'| + |d - d'| := abs_sub _ _
        _ ≤ (|μ| * m + H * ε) + ε := add_le_add (product (le_max_right _ _) second_le) first_near
        _ = |μ| * m + (1 + H) * ε := by ring
    · rw [closest.second, closest'.second]
      refine (abs_held_sub_le _ _ _ _).trans (max_le (second_length.trans wide) ?_)
      calc |μ * s + e - (μ' * s' + e')| = |(μ * s - μ' * s') + (e - e')| := by ring_nf
        _ ≤ |μ * s - μ' * s'| + |e - e'| := abs_add_le _ _
        _ ≤ (|μ| * m + H * ε) + ε := add_le_add (product (le_max_left _ _) first_le) second_near
        _ = |μ| * m + (1 + H) * ε := by ring
  have factor : 1 - μ ^ 2 = (1 + |μ|) * (1 - |μ|) := by rw [← sq_abs]; ring
  have remainder : (1 - |μ|) * m ≤ (1 + H) * ε := by linarith
  have right_nonneg : 0 ≤ (1 + H) * ε := by positivity
  calc (1 - μ ^ 2) * m = (1 + |μ|) * ((1 - |μ|) * m) := by rw [factor]; ring
    _ ≤ (1 + |μ|) * ((1 + H) * ε) := by gcongr
    _ ≤ 2 * ((1 + H) * ε) := by gcongr; linarith
    _ = 2 * (1 + H) * ε := by ring

/-- **Two rods have closest points.** -/
theorem exists_areClosest (h₁_nonneg : 0 ≤ h₁) :
    ∃ s t, AreClosest h₁ h₂ μ d e s t := by
  -- The place on the first rod that goes to the second and back to itself.
  set back : ℝ → ℝ := fun s => held h₁ (μ * held h₂ (μ * s + e) - d) with back_eq
  have continuous : Continuous back := by unfold back held; fun_prop
  obtain ⟨s, -, fixed⟩ := exists_mem_Icc_isFixedPt_of_mapsTo (f := back) (a := -h₁) (b := h₁)
    continuous.continuousOn (by linarith)
    fun s _ => abs_le.mp (abs_held_le h₁_nonneg _)
  exact ⟨s, held h₂ (μ * s + e), fixed.symm, rfl⟩

/-- A number held to an interval is the nearest one there. -/
theorem held_sub_mul_nonneg {h : ℝ} (x : ℝ) {y : ℝ} (y_le : |y| ≤ h) :
    0 ≤ (held h x - x) * (y - held h x) := by
  obtain ⟨y_above, y_below⟩ := abs_le.mp y_le
  unfold held
  rcases le_total h x with above | below
  · rw [min_eq_left above, max_eq_right (by linarith)]
    nlinarith
  · rw [min_eq_right below]
    rcases le_total (-h) x with inside | outside
    · rw [max_eq_right inside]
      simp
    · rw [max_eq_left outside]
      nlinarith

/-- **Closest points are closest.** No two points of the centerlines are nearer to each other. -/
theorem AreClosest.norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c₁ c₂ a b : E} (unit_a : ‖a‖ = 1) (unit_b : ‖b‖ = 1)
    (closest : AreClosest h₁ h₂ ⟪a, b⟫ ⟪a, c₁ - c₂⟫ ⟪b, c₁ - c₂⟫ s t) (s'_le : |s'| ≤ h₁)
    (t'_le : |t'| ≤ h₂) : ‖c₁ + s • a - (c₂ + t • b)‖ ≤ ‖c₁ + s' • a - (c₂ + t' • b)‖ := by
  have first := held_sub_mul_nonneg (⟪a, b⟫ * t - ⟪a, c₁ - c₂⟫) s'_le
  have second := held_sub_mul_nonneg (⟪a, b⟫ * s + ⟪b, c₁ - c₂⟫) t'_le
  rw [← closest.first] at first
  rw [← closest.second] at second
  have aa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, unit_a, one_pow]
  have bb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, unit_b, one_pow]
  -- The squared distance is a quadratic whose slope at the closest points leads out of the rods.
  have square : ‖c₁ + s' • a - (c₂ + t' • b)‖ ^ 2 = ‖c₁ + s • a - (c₂ + t • b)‖ ^ 2 +
      2 * ((s - (⟪a, b⟫ * t - ⟪a, c₁ - c₂⟫)) * (s' - s)) +
      2 * ((t - (⟪a, b⟫ * s + ⟪b, c₁ - c₂⟫)) * (t' - t)) + ‖(s' - s) • a - (t' - t) • b‖ ^ 2 := by
    have expand (u v : ℝ) : ‖c₁ + u • a - (c₂ + v • b)‖ ^ 2 = ⟪c₁ - c₂, c₁ - c₂⟫ + u ^ 2 + v ^ 2 +
        2 * u * ⟪a, c₁ - c₂⟫ - 2 * v * ⟪b, c₁ - c₂⟫ - 2 * u * v * ⟪a, b⟫ := by
      rw [show c₁ + u • a - (c₂ + v • b) = (c₁ - c₂) + u • a - v • b by abel,
        ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_sub_left (E := E) (_ + _),
        inner_sub_right (E := E) _ (_ + _), real_inner_smul_left, real_inner_smul_right, aa, bb,
        real_inner_comm a (c₁ - c₂), real_inner_comm b (c₁ - c₂), real_inner_comm a b]
      ring
    rw [expand, expand, ← real_inner_self_eq_norm_sq ((s' - s) • a - (t' - t) • b)]
    simp only [inner_sub_left (E := E) (_ • _), inner_sub_right (E := E) _ (_ • _),
      real_inner_smul_left, real_inner_smul_right, aa, bb, real_inner_comm a b]
    ring
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [square]
  nlinarith [sq_nonneg ‖(s' - s) • a - (t' - t) • b‖]

end MicroSimulator
