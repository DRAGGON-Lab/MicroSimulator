module

public import MicroSimulator.Mechanics.Contact.ClosestPoints /- AreClosest -/
public import MicroSimulator.Steady /- IsSteady -/
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions /- distance in a product -/

/-!
# The force between two rods

Two rods side by side touch along a stretch and need two contacts to resist turning. Two rods that
cross touch at one point, and two whose centerlines meet have no direction to push in. The force
here passes between these cases without a jump.

A pair has two contacts. Let `σ` be the sine of the angle between the axes. The first
rod's centerline is covered by the projection of the second from the place `lo` to the place `hi`. A
contact starts from one of those places on the first rod and the nearest point of the second, and
goes the fraction `turned = min 1 (σ / σ₀)²` of the way to the closest points of the two
centerlines. Its share of a full contact is `(1 + beside) / 2`, for

  `beside = (1 - turned) min 1 ((hi - lo) / (r₁ + r₂))`,

so the shares add to two for rods well alongside each other, and to one for rods that cross or that
have slid past each other's ends, where the two contacts are at one place.

Let `v` be the vector between the points of a contact. It pushes along `v` with the force of a
spring of stiffness `k` on the overlap `r₁ + r₂ - ‖v‖`, times `min 1 (‖v‖ / δ)`, which takes the
force to zero as the centerlines meet. Together that is `k (r₁ + r₂ - ‖v‖)⁺ / max ‖v‖ δ` times `v`
(`push_eq`).

**The force and its moments are steady** (`isSteady_force`, `isSteady_moment`): among rods within a
bounded region they are bounded, and they change by at most a multiple of how far the rods move.
The closest points are the one part that is not steady by itself, since they move as fast as
`1 / σ²` when rods come close to parallel. They enter only through `turned`, which falls as `σ²`
(`isSteady_turned_mul`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The place of a rod: its center, its axis, and the length of its centerline. -/
abbrev RodPlace (E : Type*) := E × E × ℝ

/-- **What a law of contact between cells states**: the stiffness, the sum of the two radii, the
distance between centerlines below which the force fades, and the sine from which rods touch at one
place. -/
structure PairLaw where
  /-- `k`, the force per unit of overlap -/
  k : ℝ
  /-- `r₁ + r₂`, the distance of the centerlines of rods that just touch -/
  width : ℝ
  /-- `δ`, the distance of the centerlines below which the force fades -/
  δ : ℝ
  /-- `σ₀`, the sine of the angle from which rods touch at one place -/
  σ₀ : ℝ
  /-- rods have a width -/
  width_pos : 0 < width
  /-- the force fades over some distance -/
  δ_pos : 0 < δ
  /-- rods turn through some angle to touch at one place -/
  σ₀_pos : 0 < σ₀

/-- **Pairs of rods within a region** of size `R`. -/
def pairsWithin (E : Type*) [NormedAddCommGroup E] (R : ℝ) : Set (RodPlace E × RodPlace E) :=
  {q | ‖q.1.1‖ ≤ R ∧ ‖q.2.1‖ ≤ R ∧ ‖q.1.2.1‖ = 1 ∧ ‖q.2.2.1‖ = 1 ∧
    0 ≤ q.1.2.2 ∧ q.1.2.2 ≤ R ∧ 0 ≤ q.2.2.2 ∧ q.2.2.2 ≤ R}

namespace PairLaw

variable (law : PairLaw) (q : RodPlace E × RodPlace E)

/-- `μ`, the inner product of the axes -/
def cosine : ℝ := ⟪q.1.2.1, q.2.2.1⟫

/-- **How far two rods have turned** from side by side, zero, to touching at one place, one. -/
noncomputable def turned : ℝ := min 1 ((1 - cosine q ^ 2) / law.σ₀ ^ 2)

/-- **The closest points** of the centerlines, as places on the first rod and on the second. -/
noncomputable def closest : ℝ × ℝ :=
  open Classical in
  if long : 0 ≤ q.1.2.2 / 2 then
    let found := exists_areClosest (h₂ := q.2.2.2 / 2) (μ := cosine q)
      (d := ⟪q.1.2.1, q.1.1 - q.2.1⟫) (e := ⟪q.2.2.1, q.1.1 - q.2.1⟫) long
    (found.choose, found.choose_spec.choose)
  else 0

/-- **An end of the stretch** of the first rod that the projection of the second covers, on the side
`side`, which is one or minus one. -/
noncomputable def coverEnd (side : ℝ) : ℝ :=
  held (q.1.2.2 / 2) (⟪q.2.1 - q.1.1, q.1.2.1⟫ + side * (q.2.2.2 / 2 * |cosine q|))

/-- The place of the second rod nearest to an end of the covered stretch. -/
noncomputable def coverFoot (side : ℝ) : ℝ :=
  held (q.2.2.2 / 2) ⟪q.1.1 + coverEnd q side • q.1.2.1 - q.2.1, q.2.2.1⟫

/-- **The place of a contact on the first rod.** -/
noncomputable def firstPlace (side : ℝ) : ℝ :=
  (1 - law.turned q) * coverEnd q side + law.turned q * (closest q).1

/-- **The place of a contact on the second rod.** -/
noncomputable def secondPlace (side : ℝ) : ℝ :=
  (1 - law.turned q) * coverFoot q side + law.turned q * (closest q).2

/-- **The share of a full contact** that each of the two contacts has. -/
noncomputable def share : ℝ :=
  (1 + (1 - law.turned q) * min 1 ((coverEnd q 1 - coverEnd q (-1)) / law.width)) / 2

/-- `v`, the vector from the first point of a contact to the second. -/
noncomputable def between (side : ℝ) : E :=
  q.2.1 + law.secondPlace q side • q.2.2.1 - (q.1.1 + law.firstPlace q side • q.1.2.1)

/-- **The push of a contact** on the second rod, for the vector `v` between its points. -/
noncomputable def push (v : E) : E :=
  (law.k * max 0 (law.width - ‖v‖) * (max ‖v‖ law.δ)⁻¹) • v

/-- **The force of a contact** on the second rod. The force on the first is the opposite. -/
noncomputable def contactForce (side : ℝ) : E :=
  law.share q • law.push (law.between q side)

/-- **The force** of the first rod on the second. -/
noncomputable def force : E :=
  law.contactForce q (-1) + law.contactForce q 1

/-- **The moment** of the force on the first rod: the force of each contact times its place. -/
noncomputable def firstMoment : E :=
  law.firstPlace q (-1) • -law.contactForce q (-1) + law.firstPlace q 1 • -law.contactForce q 1

/-- **The moment** of the force on the second rod. -/
noncomputable def secondMoment : E :=
  law.secondPlace q (-1) • law.contactForce q (-1) + law.secondPlace q 1 • law.contactForce q 1

variable {q} {R : ℝ}

/-- **The push of a contact is that of a spring** along the unit vector between its points, times a
weight that falls to zero as the points meet. -/
theorem push_eq (v : E) : law.push v =
    (min 1 (‖v‖ / law.δ) * (law.k * max 0 (law.width - ‖v‖))) • ‖v‖⁻¹ • v := by
  rcases eq_or_ne v 0 with rfl | apart
  · simp [push]
  have length_pos : 0 < ‖v‖ := norm_pos_iff.mpr apart
  have δ_pos := law.δ_pos
  unfold push
  rw [smul_smul]
  congr 1
  rcases le_total ‖v‖ law.δ with near | far
  · rw [max_eq_right near, min_eq_right ((div_le_one δ_pos).mpr near)]
    field_simp
  · rw [max_eq_left far, min_eq_left ((one_le_div δ_pos).mpr far)]
    ring

/-- Rods whose centerlines meet at a contact do not push there. -/
theorem push_zero : law.push (0 : E) = 0 :=
  smul_zero _

/-- The closest points of a pair within a region are closest. -/
theorem areClosest (within : q ∈ pairsWithin E R) :
    AreClosest (q.1.2.2 / 2) (q.2.2.2 / 2) (cosine q) ⟪q.1.2.1, q.1.1 - q.2.1⟫
      ⟪q.2.2.1, q.1.1 - q.2.1⟫ (closest q).1 (closest q).2 := by
  have long : 0 ≤ q.1.2.2 / 2 := by linarith [within.2.2.2.2.1]
  unfold closest
  rw [dite_eq_left long]
  exact (exists_areClosest long).choose_spec.choose_spec

/-! ## What the force is built from is steady -/

section Steady

variable (E R)

omit [InnerProductSpace ℝ E] in
/-- A coordinate of a pair of rods is steady where it is bounded. -/
theorem isSteady_coordinate {F : Type*} [NormedAddCommGroup F] {f : RodPlace E × RodPlace E → F}
    {B : ℝ} (bounded : ∀ q ∈ pairsWithin E R, ‖f q‖ ≤ B) (le : ∀ q q', ‖f q - f q'‖ ≤ dist q q') :
    IsSteady (pairsWithin E R) f :=
  ⟨⟨B, bounded⟩, 1, fun q _ q' _ => (one_mul (dist q q')).symm ▸ le q q'⟩

omit [InnerProductSpace ℝ E] in
/-- The center of the first rod is steady. -/
theorem isSteady_firstCenter : IsSteady (pairsWithin E R) fun q => q.1.1 :=
  isSteady_coordinate E R (fun _ within => within.1) fun q q' => by
    rw [← dist_eq_norm]
    exact (le_max_left _ _).trans (le_max_left _ _)

omit [InnerProductSpace ℝ E] in
/-- The center of the second rod is steady. -/
theorem isSteady_secondCenter : IsSteady (pairsWithin E R) fun q => q.2.1 :=
  isSteady_coordinate E R (fun _ within => within.2.1) fun q q' => by
    rw [← dist_eq_norm]
    exact (le_max_left _ _).trans (le_max_right _ _)

omit [InnerProductSpace ℝ E] in
/-- The axis of the first rod is steady. -/
theorem isSteady_firstAxis : IsSteady (pairsWithin E R) fun q => q.1.2.1 :=
  isSteady_coordinate E R (fun _ within => within.2.2.1.le) fun q q' => by
    rw [← dist_eq_norm]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

omit [InnerProductSpace ℝ E] in
/-- The axis of the second rod is steady. -/
theorem isSteady_secondAxis : IsSteady (pairsWithin E R) fun q => q.2.2.1 :=
  isSteady_coordinate E R (fun _ within => within.2.2.2.1.le) fun q q' => by
    rw [← dist_eq_norm]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

omit [InnerProductSpace ℝ E] in
/-- The half-length of the first rod is steady. -/
theorem isSteady_firstHalf : IsSteady (pairsWithin E R) fun q => q.1.2.2 / 2 := by
  simp only [div_eq_mul_inv]
  refine IsSteady.mul (isSteady_coordinate E R (B := R) (fun q within => ?_) fun q q' => ?_)
    (.const _)
  · rw [Real.norm_of_nonneg within.2.2.2.2.1]
    exact within.2.2.2.2.2.1
  · rw [← dist_eq_norm]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

omit [InnerProductSpace ℝ E] in
/-- The half-length of the second rod is steady. -/
theorem isSteady_secondHalf : IsSteady (pairsWithin E R) fun q => q.2.2.2 / 2 := by
  simp only [div_eq_mul_inv]
  refine IsSteady.mul (isSteady_coordinate E R (B := R) (fun q within => ?_) fun q q' => ?_)
    (.const _)
  · rw [Real.norm_of_nonneg within.2.2.2.2.2.2.1]
    exact within.2.2.2.2.2.2.2
  · rw [← dist_eq_norm]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The inner product of the axes is steady. -/
theorem isSteady_cosine : IsSteady (pairsWithin E R) fun q => cosine q :=
  (isSteady_firstAxis E R).inner (isSteady_secondAxis E R)

end Steady

end PairLaw

/-- A steady number held to a steady interval is steady. -/
theorem IsSteady.held {X : Type*} [PseudoMetricSpace X] {S : Set X} {h x : X → ℝ}
    (steady_h : IsSteady S h) (steady_x : IsSteady S x) :
    IsSteady S fun q => MicroSimulator.held (h q) (x q) :=
  steady_h.neg.max (steady_h.min steady_x)

namespace PairLaw

variable (law : PairLaw) (E) (R : ℝ)

/-- How far two rods have turned is steady. -/
theorem isSteady_turned : IsSteady (pairsWithin E R) fun q => law.turned q := by
  unfold turned
  simp only [div_eq_mul_inv, sq (cosine _)]
  exact (IsSteady.const _).min (((IsSteady.const _).sub
    ((isSteady_cosine E R).mul (isSteady_cosine E R))).mul (.const _))

/-- **What moves the closest points is steady**, by one multiple of the distance between pairs. -/
theorem exists_moves_le : ∃ K, 0 ≤ K ∧ ∀ q ∈ pairsWithin E R, ∀ q' ∈ pairsWithin E R,
    |q.1.2.2 / 2 - q'.1.2.2 / 2| ≤ K * dist q q' ∧ |q.2.2.2 / 2 - q'.2.2.2 / 2| ≤ K * dist q q' ∧
    |⟪q.1.2.1, q.1.1 - q.2.1⟫ - ⟪q'.1.2.1, q'.1.1 - q'.2.1⟫| ≤ K * dist q q' ∧
    |⟪q.2.2.1, q.1.1 - q.2.1⟫ - ⟪q'.2.2.1, q'.1.1 - q'.2.1⟫| ≤ K * dist q q' ∧
    |cosine q - cosine q'| ≤ K * dist q q' := by
  have apart := (isSteady_firstCenter E R).sub (isSteady_secondCenter E R)
  obtain ⟨K₁, le₁⟩ := (isSteady_firstHalf E R).lipschitz
  obtain ⟨K₂, le₂⟩ := (isSteady_secondHalf E R).lipschitz
  obtain ⟨K₃, le₃⟩ := ((isSteady_firstAxis E R).inner apart).lipschitz
  obtain ⟨K₄, le₄⟩ := ((isSteady_secondAxis E R).inner apart).lipschitz
  obtain ⟨K₅, le₅⟩ := (isSteady_cosine E R).lipschitz
  have nonneg := fun K : ℝ => abs_nonneg K
  have least := fun K : ℝ => le_abs_self K
  refine ⟨|K₁| + |K₂| + |K₃| + |K₄| + |K₅|, by positivity, fun q within q' within' => ?_⟩
  have larger {K : ℝ} (le : K ≤ |K₁| + |K₂| + |K₃| + |K₄| + |K₅|) :
      K * dist q q' ≤ (|K₁| + |K₂| + |K₃| + |K₄| + |K₅|) * dist q q' :=
    mul_le_mul_of_nonneg_right le dist_nonneg
  refine ⟨(le₁ q within q' within').trans (larger ?_), (le₂ q within q' within').trans (larger ?_),
    (le₃ q within q' within').trans (larger ?_), (le₄ q within q' within').trans (larger ?_),
    (le₅ q within q' within').trans (larger ?_)⟩ <;>
  linarith [nonneg K₁, nonneg K₂, nonneg K₃, nonneg K₄, nonneg K₅, least K₁, least K₂, least K₃,
    least K₄, least K₅]

variable {E R} in
/-- The axes of rods have an inner product of at most one. -/
theorem abs_cosine_le {q : RodPlace E × RodPlace E} (within : q ∈ pairsWithin E R) :
    |cosine q| ≤ 1 := by
  refine (abs_real_inner_le_norm q.1.2.1 q.2.2.1).trans_eq ?_
  rw [within.2.2.1, within.2.2.2.1, one_mul]

variable {E R} in
/-- How far rods have turned lies between zero and one. -/
theorem turned_mem {q : RodPlace E × RodPlace E} (within : q ∈ pairsWithin E R) :
    0 ≤ law.turned q ∧ law.turned q ≤ 1 := by
  have square := (sq_le_one_iff_abs_le_one _).mpr (abs_cosine_le within)
  exact ⟨le_min zero_le_one (div_nonneg (by linarith) (sq_nonneg _)), min_le_left _ _⟩

variable {E R} in
/-- The closest points lie on the rods. -/
theorem abs_closest_le {q : RodPlace E × RodPlace E} (within : q ∈ pairsWithin E R) :
    |(closest q).1| ≤ R ∧ |(closest q).2| ≤ R := by
  obtain ⟨-, -, -, -, first_nonneg, first_le, second_nonneg, second_le⟩ := id within
  have closest := areClosest within
  constructor
  · rw [closest.first]
    exact (abs_held_le (by linarith) _).trans (by linarith)
  · rw [closest.second]
    exact (abs_held_le (by linarith) _).trans (by linarith)

/-- **The closest points are steady times how far the rods have turned.** They move without bound as
rods come close to parallel, and the factor falls as fast. -/
theorem isSteady_turned_mul :
    IsSteady (pairsWithin E R) (fun q => law.turned q * (closest q).1) ∧
      IsSteady (pairsWithin E R) (fun q => law.turned q * (closest q).2) := by
  obtain ⟨K, K_nonneg, moves⟩ := exists_moves_le E R
  obtain ⟨L, L_le⟩ := (law.isSteady_turned E R).lipschitz
  have σ₀_pos := law.σ₀_pos
  -- One place, of which the closest points give two.
  have place (s : RodPlace E × RodPlace E → ℝ) (on_rod : ∀ q ∈ pairsWithin E R, |s q| ≤ R)
      (le : ∀ q q', |s q - s q'| ≤
        max |(closest q).1 - (closest q').1| |(closest q).2 - (closest q').2|) :
      IsSteady (pairsWithin E R) fun q => law.turned q * s q := by
    refine ⟨⟨R, fun q within => ?_⟩, 2 * (1 + R) * K / law.σ₀ ^ 2 + L * R,
      fun q within q' within' => ?_⟩
    · have ⟨turned_nonneg, turned_le⟩ := law.turned_mem within
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg turned_nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) turned_le).trans (on_rod q within)
    · obtain ⟨first_length, second_length, first_near, second_near, near⟩ :=
        moves q within q' within'
      have moved := (areClosest within).dist_le (areClosest within') (abs_closest_le within').1
        (abs_closest_le within').2 first_length second_length first_near second_near near
        (abs_cosine_le within)
      have ⟨turned_nonneg, _⟩ := law.turned_mem within
      have turned_le : law.turned q ≤ (1 - cosine q ^ 2) / law.σ₀ ^ 2 := min_le_right _ _
      have first : |law.turned q * (s q - s q')| ≤ 2 * (1 + R) * (K * dist q q') / law.σ₀ ^ 2 := by
        rw [abs_mul, abs_of_nonneg turned_nonneg]
        calc law.turned q * |s q - s q'| ≤ (1 - cosine q ^ 2) / law.σ₀ ^ 2 *
              max |(closest q).1 - (closest q').1| |(closest q).2 - (closest q').2| :=
            mul_le_mul turned_le (le q q') (abs_nonneg _) (turned_nonneg.trans turned_le)
          _ = (1 - cosine q ^ 2) *
              max |(closest q).1 - (closest q').1| |(closest q).2 - (closest q').2| /
                law.σ₀ ^ 2 := by ring
          _ ≤ _ := by gcongr
      have second : |(law.turned q - law.turned q') * s q'| ≤ L * dist q q' * R := by
        rw [abs_mul]
        exact mul_le_mul (L_le q within q' within') (on_rod q' within') (abs_nonneg _)
          ((abs_nonneg _).trans (L_le q within q' within'))
      calc ‖law.turned q * s q - law.turned q' * s q'‖ =
            |law.turned q * (s q - s q') + (law.turned q - law.turned q') * s q'| := by
              rw [Real.norm_eq_abs]
              ring_nf
        _ ≤ 2 * (1 + R) * (K * dist q q') / law.σ₀ ^ 2 + L * dist q q' * R :=
          (abs_add_le _ _).trans (add_le_add first second)
        _ = _ := by ring
  exact ⟨place _ (fun q within => (abs_closest_le within).1) fun q q' => le_max_left _ _,
    place _ (fun q within => (abs_closest_le within).2) fun q q' => le_max_right _ _⟩

/-! ## The force is steady -/

/-- An end of the covered stretch is steady. -/
theorem isSteady_coverEnd (side : ℝ) :
    IsSteady (pairsWithin E R) fun q => coverEnd q side :=
  (isSteady_firstHalf E R).held
    ((((isSteady_secondCenter E R).sub (isSteady_firstCenter E R)).inner
      (isSteady_firstAxis E R)).add ((IsSteady.const side).mul
        ((isSteady_secondHalf E R).mul (isSteady_cosine E R).norm)))

/-- The place of the second rod nearest to such an end is steady. -/
theorem isSteady_coverFoot (side : ℝ) :
    IsSteady (pairsWithin E R) fun q => coverFoot q side :=
  (isSteady_secondHalf E R).held
    ((((isSteady_firstCenter E R).add ((isSteady_coverEnd E R side).smul
      (isSteady_firstAxis E R))).sub (isSteady_secondCenter E R)).inner (isSteady_secondAxis E R))

/-- The place of a contact on the first rod is steady. -/
theorem isSteady_firstPlace (side : ℝ) :
    IsSteady (pairsWithin E R) fun q => law.firstPlace q side :=
  (((IsSteady.const 1).sub (law.isSteady_turned E R)).mul (isSteady_coverEnd E R side)).add
    (law.isSteady_turned_mul E R).1

/-- The place of a contact on the second rod is steady. -/
theorem isSteady_secondPlace (side : ℝ) :
    IsSteady (pairsWithin E R) fun q => law.secondPlace q side :=
  (((IsSteady.const 1).sub (law.isSteady_turned E R)).mul (isSteady_coverFoot E R side)).add
    (law.isSteady_turned_mul E R).2

/-- The share of a contact is steady. -/
theorem isSteady_share : IsSteady (pairsWithin E R) fun q => law.share q := by
  unfold share
  simp only [div_eq_mul_inv]
  exact ((IsSteady.const _).add (((IsSteady.const _).sub (law.isSteady_turned E R)).mul
    ((IsSteady.const _).min (((isSteady_coverEnd E R 1).sub (isSteady_coverEnd E R (-1))).mul
      (.const _))))).mul (.const _)

/-- **The force of a contact is steady.** -/
theorem isSteady_contactForce (side : ℝ) :
    IsSteady (pairsWithin E R) fun q => law.contactForce q side := by
  have between : IsSteady (pairsWithin E R) fun q => law.between q side :=
    ((isSteady_secondCenter E R).add ((law.isSteady_secondPlace E R side).smul
      (isSteady_secondAxis E R))).sub ((isSteady_firstCenter E R).add
        ((law.isSteady_firstPlace E R side).smul (isSteady_firstAxis E R)))
  exact (law.isSteady_share E R).smul ((((IsSteady.const _).mul ((IsSteady.const _).max
    ((IsSteady.const _).sub between.norm))).mul ((between.norm.max (.const _)).inv law.δ_pos
      fun _ _ => le_max_right _ _)).smul between)

/-- **The force between two rods has no jump**: it is bounded, and it changes by at most a multiple
of how far the rods move, whether they cross, turn parallel, or slide past each other's ends. -/
theorem isSteady_force : IsSteady (pairsWithin E R) fun q => law.force q :=
  (law.isSteady_contactForce E R (-1)).add (law.isSteady_contactForce E R 1)

/-- **The moments of the force between two rods have no jump.** -/
theorem isSteady_moment : IsSteady (pairsWithin E R) (fun q => law.firstMoment q) ∧
    IsSteady (pairsWithin E R) fun q => law.secondMoment q :=
  ⟨((law.isSteady_firstPlace E R _).smul (law.isSteady_contactForce E R _).neg).add
      ((law.isSteady_firstPlace E R _).smul (law.isSteady_contactForce E R _).neg),
    ((law.isSteady_secondPlace E R _).smul (law.isSteady_contactForce E R _)).add
      ((law.isSteady_secondPlace E R _).smul (law.isSteady_contactForce E R _))⟩

end PairLaw

end MicroSimulator
