module

public import MicroSimulator.Mechanics.Contact.Geometry.ClosestPoints /- AreClosest -/
public import MicroSimulator.Mechanics.Contact.Geometry.RodPlace /- RodPlace, pairsWithin -/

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

Two cells may *hold on* to each other with a force `H`. The same spring then pulls where a gap `φ`
opens between their surfaces, with `k φ` until that reaches `H`, at the gap `H / k`. From there the
pull falls in a straight line to nothing at the gap `d`,

  `pull φ = min (k φ) (H min 1 ((d - φ) / (d - H / k)))`,

and beyond `d` there is none (`pull_eq_zero`). A pull that ended at once at `d` would leave two
cells that start just within it together and two just outside of it apart.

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

/-- **What a law of contact between cells states**: the stiffness, and the sine from which rods
touch at one place. -/
structure PairLaw where
  /-- `k`, the force per unit of overlap -/
  k : ℝ
  /-- `σ₀`, the sine of the angle from which rods touch at one place -/
  σ₀ : ℝ
  /-- `H`, the most that the two cells pull at each other -/
  hold : ℝ
  /-- `d`, the gap at which they no longer pull -/
  reach : ℝ
  /-- a contact that is closed pushes -/
  k_nonneg : 0 ≤ k
  /-- one that is open pulls -/
  hold_nonneg : 0 ≤ hold
  /-- the spring reaches its greatest pull within the reach -/
  hold_le : hold ≤ k * reach
  /-- rods turn through some angle to touch at one place -/
  σ₀_pos : 0 < σ₀

namespace PairLaw

variable (law : PairLaw) (q : RodPlace E × RodPlace E)

/-- `r₁ + r₂`, the distance of the centerlines of rods that just touch -/
def width : ℝ := q.1.2.2.2 + q.2.2.2.2

/-- `δ`, half the lesser radius, the distance of the centerlines below which the force fades -/
noncomputable def fade : ℝ := min q.1.2.2.2 q.2.2.2.2 / 2

/-- `μ`, the inner product of the axes -/
def cosine : ℝ := ⟪q.1.2.1, q.2.2.1⟫

/-- **How far two rods have turned** from side by side, zero, to touching at one place, one. -/
noncomputable def turned : ℝ := min 1 ((1 - cosine q ^ 2) / law.σ₀ ^ 2)

/-- **The closest points** of the centerlines, as places on the first rod and on the second. -/
noncomputable def closest : ℝ × ℝ :=
  open Classical in
  if long : 0 ≤ q.1.2.2.1 / 2 then
    let found := exists_areClosest (h₂ := q.2.2.2.1 / 2) (μ := cosine q)
      (d := ⟪q.1.2.1, q.1.1 - q.2.1⟫) (e := ⟪q.2.2.1, q.1.1 - q.2.1⟫) long
    (found.choose, found.choose_spec.choose)
  else 0

/-- **An end of the stretch** of the first rod that the projection of the second covers, on the side
`side`, which is one or minus one. -/
noncomputable def coverEnd (side : ℝ) : ℝ :=
  held (q.1.2.2.1 / 2) (⟪q.2.1 - q.1.1, q.1.2.1⟫ + side * (q.2.2.2.1 / 2 * |cosine q|))

/-- The place of the second rod nearest to an end of the covered stretch. -/
noncomputable def coverFoot (side : ℝ) : ℝ :=
  held (q.2.2.2.1 / 2) ⟪q.1.1 + coverEnd q side • q.1.2.1 - q.2.1, q.2.2.1⟫

/-- **The place of a contact on the first rod.** -/
noncomputable def firstPlace (side : ℝ) : ℝ :=
  (1 - law.turned q) * coverEnd q side + law.turned q * (closest q).1

/-- **The place of a contact on the second rod.** -/
noncomputable def secondPlace (side : ℝ) : ℝ :=
  (1 - law.turned q) * coverFoot q side + law.turned q * (closest q).2

/-- **The share of a full contact** that each of the two contacts has. -/
noncomputable def share : ℝ :=
  (1 + (1 - law.turned q) * min 1 ((coverEnd q 1 - coverEnd q (-1)) / width q)) / 2

/-- `v`, the vector from the first point of a contact to the second. -/
noncomputable def between (side : ℝ) : E :=
  q.2.1 + law.secondPlace q side • q.2.2.1 - (q.1.1 + law.firstPlace q side • q.1.2.1)

/-- **The push of a contact** on the second rod, for the vector `v` between its points. -/
noncomputable def push (v : E) : E :=
  (law.k * max 0 (width q - ‖v‖) * (max ‖v‖ (fade q))⁻¹) • v

/-- **How hard a contact pulls** across a gap `φ`. -/
noncomputable def pull (φ : ℝ) : ℝ :=
  max 0 (min (law.k * φ)
    (law.hold * min 1 ((law.reach - φ) * (law.reach - law.hold * law.k⁻¹)⁻¹)))

/-- **The pull of a contact** on the first rod, for the vector `v` between its points. -/
noncomputable def draw (v : E) : E :=
  (law.pull (‖v‖ - width q) * (max ‖v‖ (fade q))⁻¹) • v

/-- What a contact pushes the second rod with. -/
noncomputable def pushForce (side : ℝ) : E :=
  law.share q • law.push q (law.between q side)

/-- What a contact pulls the first rod with. -/
noncomputable def pullForce (side : ℝ) : E :=
  law.share q • law.draw q (law.between q side)

/-- **The force of a contact** on the second rod. The force on the first is the opposite. -/
noncomputable def contactForce (side : ℝ) : E :=
  law.pushForce q side - law.pullForce q side

/-- **The force** of the first rod on the second. -/
noncomputable def force : E :=
  law.contactForce q (-1) + law.contactForce q 1

/-- **The moment** of the force on the first rod: the force of each contact times its place. -/
noncomputable def firstMoment : E :=
  law.firstPlace q (-1) • -law.contactForce q (-1) + law.firstPlace q 1 • -law.contactForce q 1

/-- **The moment** of the force on the second rod. -/
noncomputable def secondMoment : E :=
  law.secondPlace q (-1) • law.contactForce q (-1) + law.secondPlace q 1 • law.contactForce q 1

variable {q} {thin thick R : ℝ}

/-- **The push of a contact is that of a spring** along the unit vector between its points, times a
weight that falls to zero as the points meet. -/
theorem push_eq (fades : 0 < fade q) (v : E) : law.push q v =
    (min 1 (‖v‖ / fade q) * (law.k * max 0 (width q - ‖v‖))) • ‖v‖⁻¹ • v := by
  rcases eq_or_ne v 0 with rfl | apart
  · simp [push]
  have length_pos : 0 < ‖v‖ := norm_pos_iff.mpr apart
  unfold push
  rw [smul_smul]
  congr 1
  rcases le_total ‖v‖ (fade q) with near | far
  · rw [max_eq_right near, min_eq_right ((div_le_one fades).mpr near)]
    field_simp
  · rw [max_eq_left far, min_eq_left ((one_le_div fades).mpr far)]
    ring

/-- Rods whose centerlines meet at a contact do not push there. -/
theorem push_zero : law.push q (0 : E) = 0 :=
  smul_zero _

/-- **A contact pushes no harder than a spring** on the whole width of the pair. -/
theorem norm_push_le (wide : 0 ≤ width q) (v : E) : ‖law.push q v‖ ≤ law.k * width q := by
  have k_nonneg := law.k_nonneg
  have overlap_le : max 0 (width q - ‖v‖) ≤ width q :=
    max_le wide (by linarith [norm_nonneg v])
  rcases (norm_nonneg v).eq_or_lt with zero | pos
  · rw [norm_eq_zero.mp zero.symm, push_zero, norm_zero]
    positivity
  have share : (max ‖v‖ (fade q))⁻¹ * ‖v‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ (lt_max_of_lt_left pos), mul_one]
    exact le_max_left _ _
  have inv_nonneg : 0 ≤ (max ‖v‖ (fade q))⁻¹ := inv_nonneg.mpr (le_max_of_le_left pos.le)
  unfold push
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) share).trans
    (mul_le_mul_of_nonneg_left overlap_le k_nonneg)

/-- A pull is no push, and no harder than the hold. -/
theorem pull_mem (φ : ℝ) : 0 ≤ law.pull φ ∧ law.pull φ ≤ law.hold :=
  ⟨le_max_left _ _, max_le law.hold_nonneg ((min_le_right _ _).trans
    (mul_le_of_le_one_right law.hold_nonneg (min_le_left _ _)))⟩

/-- **Cells pull at each other only within their reach**, and where a gap is open. -/
theorem pull_eq_zero {φ : ℝ} (none : φ ≤ 0 ∨ law.reach ≤ φ) : law.pull φ = 0 := by
  refine max_eq_left ?_
  rcases none with closed | far
  · exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos law.k_nonneg closed)
  rcases law.k_nonneg.eq_or_lt with zero | k_pos
  · simp [← zero]
  refine (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos law.hold_nonneg
    ((min_le_right _ _).trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr far)
      (inv_nonneg.mpr (sub_nonneg.mpr ?_)))))
  rw [← div_eq_mul_inv, div_le_iff₀' k_pos]
  exact law.hold_le

/-- Cells that do not hold on to each other never pull. -/
theorem pull_of_hold (none : law.hold = 0) (φ : ℝ) : law.pull φ = 0 :=
  le_antisymm ((law.pull_mem φ).2.trans none.le) (law.pull_mem φ).1

/-- **A contact pulls no harder than its two cells hold on.** -/
theorem norm_draw_le (v : E) : ‖law.draw q v‖ ≤ law.hold := by
  have ⟨pull_nonneg, pull_le⟩ := law.pull_mem (‖v‖ - width q)
  rcases (norm_nonneg v).eq_or_lt with zero | pos
  · rw [norm_eq_zero.mp zero.symm, draw, smul_zero, norm_zero]
    exact law.hold_nonneg
  have share : (max ‖v‖ (fade q))⁻¹ * ‖v‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ (lt_max_of_lt_left pos), mul_one]
    exact le_max_left _ _
  have inv_nonneg : 0 ≤ (max ‖v‖ (fade q))⁻¹ := inv_nonneg.mpr (le_max_of_le_left pos.le)
  unfold draw
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
  exact (mul_le_of_le_one_right pull_nonneg share).trans pull_le

/-- The closest points of a pair within a region are closest. -/
theorem areClosest (within : q ∈ pairsWithin E thin thick R) :
    AreClosest (q.1.2.2.1 / 2) (q.2.2.2.1 / 2) (cosine q) ⟪q.1.2.1, q.1.1 - q.2.1⟫
      ⟪q.2.2.1, q.1.1 - q.2.1⟫ (closest q).1 (closest q).2 := by
  have long : 0 ≤ q.1.2.2.1 / 2 := by linarith [within.1.2.2.1.1]
  unfold closest
  rw [dite_eq_left long]
  exact (exists_areClosest long).choose_spec.choose_spec

/-! ## What the force is built from is steady -/

section Steady


/-- The inner product of the axes is steady. -/
theorem isSteady_cosine : IsSteady (pairsWithin E thin thick R) fun q => cosine q :=
  isSteady_axis.first.inner (isSteady_axis.second)

end Steady

end PairLaw

namespace PairLaw

variable (law : PairLaw) {thin thick R : ℝ}

/-- How far two rods have turned is steady. -/
theorem isSteady_turned : IsSteady (pairsWithin E thin thick R) fun q => law.turned q := by
  unfold turned
  simp only [div_eq_mul_inv, sq (cosine _)]
  exact (IsSteady.const _).min (((IsSteady.const _).sub
    (isSteady_cosine.mul (isSteady_cosine))).mul (.const _))

/-- **What moves the closest points is steady**, by one multiple of the distance between pairs. -/
theorem exists_moves_le : ∃ K, 0 ≤ K ∧
    ∀ q ∈ pairsWithin E thin thick R, ∀ q' ∈ pairsWithin E thin thick R,
    |q.1.2.2.1 / 2 - q'.1.2.2.1 / 2| ≤ K * dist q q' ∧
    |q.2.2.2.1 / 2 - q'.2.2.2.1 / 2| ≤ K * dist q q' ∧
    |⟪q.1.2.1, q.1.1 - q.2.1⟫ - ⟪q'.1.2.1, q'.1.1 - q'.2.1⟫| ≤ K * dist q q' ∧
    |⟪q.2.2.1, q.1.1 - q.2.1⟫ - ⟪q'.2.2.1, q'.1.1 - q'.2.1⟫| ≤ K * dist q q' ∧
    |cosine q - cosine q'| ≤ K * dist q q' := by
  have apart : IsSteady (pairsWithin E thin thick R) fun q => q.1.1 - q.2.1 :=
    isSteady_center.first.sub isSteady_center.second
  have halves : IsSteady (rodsWithin E thin thick R) fun x => x.2.2.1 / 2 := isSteady_half
  have axes : IsSteady (rodsWithin E thin thick R) fun x => x.2.1 := isSteady_axis
  obtain ⟨K₁, le₁⟩ := halves.first.lipschitz
  obtain ⟨K₂, le₂⟩ := halves.second.lipschitz
  obtain ⟨K₃, le₃⟩ := (axes.first.inner apart).lipschitz
  obtain ⟨K₄, le₄⟩ := (axes.second.inner apart).lipschitz
  obtain ⟨K₅, le₅⟩ := (axes.first.inner axes.second).lipschitz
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

/-- The axes of rods have an inner product of at most one. -/
theorem abs_cosine_le {q : RodPlace E × RodPlace E} (within : q ∈ pairsWithin E thin thick R) :
    |cosine q| ≤ 1 := by
  exact (abs_real_inner_le_norm q.1.2.1 q.2.2.1).trans
    ((mul_le_of_le_one_left (norm_nonneg _) within.1.2.1).trans within.2.2.1)

/-- How far rods have turned lies between zero and one. -/
theorem turned_mem {q : RodPlace E × RodPlace E} (within : q ∈ pairsWithin E thin thick R) :
    0 ≤ law.turned q ∧ law.turned q ≤ 1 := by
  have square := (sq_le_one_iff_abs_le_one _).mpr (abs_cosine_le within)
  exact ⟨le_min zero_le_one (div_nonneg (by linarith) (sq_nonneg _)), min_le_left _ _⟩

/-- The closest points lie on the rods. -/
theorem abs_closest_le {q : RodPlace E × RodPlace E} (within : q ∈ pairsWithin E thin thick R) :
    |(closest q).1| ≤ R ∧ |(closest q).2| ≤ R := by
  obtain ⟨⟨-, -, ⟨first_nonneg, first_le⟩, -⟩, -, -, ⟨second_nonneg, second_le⟩, -⟩ := id within
  have closest := areClosest within
  constructor
  · rw [closest.first]
    exact (abs_held_le (by linarith) _).trans (by linarith)
  · rw [closest.second]
    exact (abs_held_le (by linarith) _).trans (by linarith)

/-- **The closest points are steady times how far the rods have turned.** They move without bound as
rods come close to parallel, and the factor falls as fast. -/
theorem isSteady_turned_mul :
    IsSteady (pairsWithin E thin thick R) (fun q => law.turned q * (closest q).1) ∧
      IsSteady (pairsWithin E thin thick R) (fun q => law.turned q * (closest q).2) := by
  obtain ⟨K, K_nonneg, moves⟩ := exists_moves_le (E := E) (thin := thin) (thick := thick) (R := R)
  obtain ⟨L, L_le⟩ :=
    (law.isSteady_turned (E := E) (thin := thin) (thick := thick) (R := R)).lipschitz
  have σ₀_pos := law.σ₀_pos
  -- One place, of which the closest points give two.
  have place (s : RodPlace E × RodPlace E → ℝ)
      (on_rod : ∀ q ∈ pairsWithin E thin thick R, |s q| ≤ R)
      (le : ∀ q q', |s q - s q'| ≤
        max |(closest q).1 - (closest q').1| |(closest q).2 - (closest q').2|) :
      IsSteady (pairsWithin E thin thick R) fun q => law.turned q * s q := by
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
    IsSteady (pairsWithin E thin thick R) fun q => coverEnd q side :=
  isSteady_half.first.held
    (((isSteady_center.second.sub (isSteady_center.first)).inner
      (isSteady_axis.first)).add ((IsSteady.const side).mul
        (isSteady_half.second.mul isSteady_cosine.norm)))

/-- The place of the second rod nearest to such an end is steady. -/
theorem isSteady_coverFoot (side : ℝ) :
    IsSteady (pairsWithin E thin thick R) fun q => coverFoot q side :=
  isSteady_half.second.held
    (((isSteady_center.first.add ((isSteady_coverEnd side).smul
      (isSteady_axis.first))).sub (isSteady_center.second)).inner (isSteady_axis.second))

/-- The place of a contact on the first rod is steady. -/
theorem isSteady_firstPlace (side : ℝ) :
    IsSteady (pairsWithin E thin thick R) fun q => law.firstPlace q side :=
  (((IsSteady.const 1).sub law.isSteady_turned).mul (isSteady_coverEnd side)).add
    (law.isSteady_turned_mul).1

/-- The place of a contact on the second rod is steady. -/
theorem isSteady_secondPlace (side : ℝ) :
    IsSteady (pairsWithin E thin thick R) fun q => law.secondPlace q side :=
  (((IsSteady.const 1).sub law.isSteady_turned).mul (isSteady_coverFoot side)).add
    (law.isSteady_turned_mul).2

variable (thin_pos : 0 < thin)

omit [InnerProductSpace ℝ E] in
include thin_pos in
/-- The width of a pair is steady. -/
theorem isSteady_width : IsSteady (pairsWithin E thin thick R) fun q => width q :=
  (isSteady_radius thin_pos).first.add (isSteady_radius thin_pos).second

omit [InnerProductSpace ℝ E] in
include thin_pos in
/-- The distance over which the force fades is steady. -/
theorem isSteady_fade : IsSteady (pairsWithin E thin thick R) fun q => fade q := by
  unfold fade
  simp only [div_eq_mul_inv]
  exact ((isSteady_radius thin_pos).first.min (isSteady_radius thin_pos).second).mul
    (.const _)

omit [InnerProductSpace ℝ E] in
/-- A pair within a region has a width, and its force fades over some distance. -/
theorem thin_le_width {q : RodPlace E × RodPlace E} (within : q ∈ pairsWithin E thin thick R) :
    2 * thin ≤ width q ∧ thin / 2 ≤ fade q :=
  ⟨by unfold width; linarith [within.1.2.2.2.1, within.2.2.2.2.1],
    div_le_div_of_nonneg_right (le_min within.1.2.2.2.1 within.2.2.2.2.1) zero_le_two⟩

include thin_pos

/-- The share of a contact lies between zero and one. -/
theorem share_mem {q : RodPlace E × RodPlace E} (within : q ∈ pairsWithin E thin thick R) :
    0 ≤ law.share q ∧ law.share q ≤ 1 := by
  have ⟨turned_nonneg, turned_le⟩ := law.turned_mem within
  have wide := (thin_le_width within).1
  have half_nonneg : 0 ≤ q.2.2.2.1 / 2 * |cosine q| :=
    mul_nonneg (by linarith [within.2.2.2.1.1]) (abs_nonneg _)
  have ordered : coverEnd q (-1) ≤ coverEnd q 1 := by
    unfold coverEnd MicroSimulator.held
    exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have beside_nonneg : 0 ≤ min 1 ((coverEnd q 1 - coverEnd q (-1)) / width q) :=
    le_min zero_le_one (div_nonneg (by linarith) (by linarith))
  have beside_le : min 1 ((coverEnd q 1 - coverEnd q (-1)) / width q) ≤ 1 := min_le_left _ _
  unfold share
  constructor <;> nlinarith

/-- **The force of a contact is bounded** by that of a spring on the whole width of the pair and by
the hold. -/
theorem norm_contactForce_le {q : RodPlace E × RodPlace E}
    (within : q ∈ pairsWithin E thin thick R) (side : ℝ) :
    ‖law.contactForce q side‖ ≤ law.k * width q + law.hold := by
  have ⟨share_nonneg, share_le⟩ := law.share_mem thin_pos within
  have shared (v : E) : ‖law.share q • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg share_nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) share_le
  exact norm_sub_le_of_le
    ((shared _).trans (law.norm_push_le (by linarith [(thin_le_width within).1]) _))
    ((shared _).trans (law.norm_draw_le _))

/-- The share of a contact is steady. -/
theorem isSteady_share : IsSteady (pairsWithin E thin thick R) fun q => law.share q := by
  unfold share
  simp only [div_eq_mul_inv]
  exact ((IsSteady.const _).add (((IsSteady.const _).sub law.isSteady_turned).mul
    ((IsSteady.const _).min (((isSteady_coverEnd 1).sub (isSteady_coverEnd (-1))).mul
      ((isSteady_width thin_pos).inv (mul_pos two_pos thin_pos)
        fun _ within => (thin_le_width within).1))))).mul (.const _)

/-- What a contact pushes with and what it pulls with are steady. -/
theorem isSteady_parts (side : ℝ) :
    IsSteady (pairsWithin E thin thick R) (fun q => law.pushForce q side) ∧
      IsSteady (pairsWithin E thin thick R) fun q => law.pullForce q side := by
  have between : IsSteady (pairsWithin E thin thick R) fun q => law.between q side :=
    (isSteady_center.second.add ((law.isSteady_secondPlace side).smul
      (isSteady_axis.second))).sub (isSteady_center.first.add
        ((law.isSteady_firstPlace side).smul (isSteady_axis.first)))
  have length := (between.norm.max (isSteady_fade thin_pos)).inv (half_pos thin_pos)
    fun _ within => (thin_le_width within).2.trans (le_max_right _ _)
  have gap := between.norm.sub (isSteady_width thin_pos)
  exact ⟨(law.isSteady_share thin_pos).smul ((((IsSteady.const _).mul ((IsSteady.const _).max
      ((isSteady_width thin_pos).sub between.norm))).mul length).smul between),
    (law.isSteady_share thin_pos).smul ((((IsSteady.const _).max (((IsSteady.const _).mul gap).min
      ((IsSteady.const _).mul ((IsSteady.const _).min
        (((IsSteady.const _).sub gap).mul (.const _)))))).mul length).smul between)⟩

/-- **The force of a contact is steady.** -/
theorem isSteady_contactForce (side : ℝ) :
    IsSteady (pairsWithin E thin thick R) fun q => law.contactForce q side :=
  (law.isSteady_parts thin_pos side).1.sub (law.isSteady_parts thin_pos side).2

/-- **The force between two rods has no jump**: it is bounded, and it changes by at most a multiple
of how far the rods move, whether they cross, turn parallel, or slide past each other's ends. -/
theorem isSteady_force : IsSteady (pairsWithin E thin thick R) fun q => law.force q :=
  (law.isSteady_contactForce thin_pos (-1)).add (law.isSteady_contactForce thin_pos 1)

/-- **The moments of the force between two rods have no jump.** -/
theorem isSteady_moment : IsSteady (pairsWithin E thin thick R) (fun q => law.firstMoment q) ∧
    IsSteady (pairsWithin E thin thick R) fun q => law.secondMoment q :=
  ⟨((law.isSteady_firstPlace _).smul (law.isSteady_contactForce thin_pos _).neg).add
      ((law.isSteady_firstPlace _).smul (law.isSteady_contactForce thin_pos _).neg),
    ((law.isSteady_secondPlace _).smul (law.isSteady_contactForce thin_pos _)).add
      ((law.isSteady_secondPlace _).smul (law.isSteady_contactForce thin_pos _))⟩

end PairLaw

end MicroSimulator
