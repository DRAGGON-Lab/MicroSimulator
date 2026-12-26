module

public import MicroSimulator.Mechanics.Contact.Geometry.ClosestPoints /- held -/
public import MicroSimulator.Mechanics.Contact.Geometry.RodPlace /- RodPlace, rodsWithin -/
public import Mathlib.Analysis.InnerProductSpace.Continuous /- continuity of the slope -/
public import Mathlib.Analysis.Normed.Operator.NormedSpace /- the size of a linear map -/

/-!
# The force of walls on a rod

A chamber's walls and the obstacles in it push a cell off. Each wall here pushes a point of the
cell's centerline with a force that depends on where the point is and on the cell's radius, and a
rod feels that push at its ends. An obstacle also pushes the rod between its ends, where the
centerline comes nearest to it.

**A flat wall** pushes along its normal with a spring's force on the overlap (`planePush`). **A
round wall** that holds cells inside, a sphere or the barrel of a cylinder, pushes toward its center
or its axis (`roundPush`). That direction is lost at the center, where a wall wider than the cell
does not reach.

**An obstacle** pushes as a slightly smaller convex body with a skin, whose thickness `ρ` is a
twentieth of the cell's radius or the obstacle's least half-extent if that is less. For a point `p`
whose nearest point of that body is `π p`, the push is along `p - π p`, with a spring's force on
`r + ρ - ‖p - π p‖` and the weight `min 1 (‖p - π p‖ / ρ)` (`Obstacle.push`). The offset `p - π p`
moves no farther than `p` does (`Obstacle.norm_away_sub_le`), so the push turns without a jump as a
cell passes an edge of the body.

**The point between the ends** is where the slope of `‖p - π p‖² / 2 + κ s² / 2` along the
centerline is zero, held to the length of the rod. The offset alone gives a slope that never falls,
which is zero along a stretch where the rod lies flat. The term `κ s`, a slight preference for the
middle of the cell, makes the slope rise by at least `κ` per unit of length. It then has one zero
(`Obstacle.existsUnique_slope`), which moves by at most a multiple of how far the rod moves
(`Obstacle.isSteady_level`). This contact has the weight of how much nearer its point is than
both ends, so it vanishes where it joins one of them.

**The force and its moment are steady** (`isSteady_endsForce`, `Obstacle.isSteady_force`): among
rods within a bounded region they are bounded, and they change by at most a multiple of how far the
rod moves. `Bodies` gives the obstacles that the engine has, boxes, cylinders, and balls.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {thin thick : ℝ}

/-! ## Walls that hold cells inside -/

/-- **The push of a flat wall** through `o`, whose unit normal `n` points to the cells, on a point
of the centerline of a cell of radius `r`. -/
noncomputable def planePush (k : ℝ) (o n : E) (r : ℝ) (p : E) : E :=
  (k * max 0 (r - ⟪n, p - o⟫)) • n

/-- **The push of a round wall** of radius `W` about `o` that holds cells inside. The map `across`
keeps the part of a vector across the axis of a cylinder, and all of it for a sphere. -/
noncomputable def roundPush (k W : ℝ) (o : E) (across : E →L[ℝ] E) (r : ℝ) (p : E) : E :=
  (k * max 0 (‖across (p - o)‖ + r - W) * (max ‖across (p - o)‖ (W - r))⁻¹) • -across (p - o)

/-- **A round wall pushes as a spring** on the overlap, toward the center or the axis. -/
theorem roundPush_eq {k r W : ℝ} {o p : E} {across : E →L[ℝ] E} :
    roundPush k W o across r p = (k * max 0 (‖across (p - o)‖ + r - W)) •
      ‖across (p - o)‖⁻¹ • -across (p - o) := by
  unfold roundPush
  rw [smul_smul]
  congr 1
  rcases le_total ‖across (p - o)‖ (W - r) with clear | touching
  · rw [max_eq_left (by linarith : ‖across (p - o)‖ + r - W ≤ 0)]
    ring
  · rw [max_eq_left touching]

/-- **A push without jumps** on the points of the centerlines of cells with radii from `thin` to
`thick`: wherever the place along the rod is steady, the push there is. -/
def IsSteadyPush (thin thick : ℝ) (push : ℝ → E → E) : Prop :=
  ∀ (R : ℝ) (s : RodPlace E → ℝ), IsSteady (rodsWithin E thin thick R) s →
    IsSteady (rodsWithin E thin thick R) fun x => push x.2.2.2 (rodPoint x (s x))

/-- **The gap to a flat wall** through `o` from the surface of a ball of radius `r` about `p`,
negative where the two overlap. -/
noncomputable def planeGap (o n : E) (r : ℝ) (p : E) : ℝ := ⟪n, p - o⟫ - r

/-- **The gap to a round wall** of radius `W` about `o` from a ball inside it. -/
noncomputable def roundGap (W : ℝ) (o : E) (across : E →L[ℝ] E) (r : ℝ) (p : E) : ℝ :=
  W - (‖across (p - o)‖ + r)

/-- **A gap without jumps** from the points of the centerlines of cells with radii from `thin` to
`thick`. -/
def IsSteadyGap (thin thick : ℝ) (gap : ℝ → E → ℝ) : Prop :=
  ∀ (R : ℝ) (s : RodPlace E → ℝ), IsSteady (rodsWithin E thin thick R) s →
    IsSteady (rodsWithin E thin thick R) fun x => gap x.2.2.2 (rodPoint x (s x))

/-- The gap to a flat wall is steady. -/
theorem isSteady_planeGap (thin_pos : 0 < thin) (o n : E) :
    IsSteadyGap thin thick (planeGap o n) := fun _ _ steady =>
  ((IsSteady.const n).inner (steady.rodPoint.sub (.const o))).sub (isSteady_radius thin_pos)

/-- What a map that keeps a part of each vector makes of a steady point is steady. -/
private theorem isSteady_across {R : ℝ} {s : RodPlace E → ℝ} (o : E) (across : E →L[ℝ] E)
    (steady : IsSteady (rodsWithin E thin thick R) s) :
    IsSteady (rodsWithin E thin thick R) fun x => across (rodPoint x (s x) - o) := by
  refine .comp (fun B => ⟨⟨‖across‖ * B, fun v within => ?_⟩, ‖across‖, fun v _ w _ => ?_⟩)
    (steady.rodPoint.sub (.const o))
  · exact (across.le_opNorm v).trans (mul_le_mul_of_nonneg_left within (norm_nonneg _))
  · rw [← map_sub, dist_eq_norm]
    exact across.le_opNorm _

/-- The gap to a round wall is steady. -/
theorem isSteady_roundGap (thin_pos : 0 < thin) (W : ℝ) (o : E) (across : E →L[ℝ] E) :
    IsSteadyGap thin thick (roundGap W o across) := fun _ _ steady =>
  (IsSteady.const W).sub ((isSteady_across o across steady).norm.add (isSteady_radius thin_pos))

/-- The push of a flat wall is steady. -/
theorem isSteady_planePush (thin_pos : 0 < thin) (k : ℝ) (o n : E) :
    IsSteadyPush thin thick (planePush k o n) := fun _ _ steady =>
  ((IsSteady.const k).mul ((IsSteady.const 0).max ((isSteady_radius thin_pos).sub
    ((IsSteady.const n).inner (steady.rodPoint.sub (.const o)))))).smul (.const n)

/-- **The push of a round wall is steady**, for a wall wider than every cell. -/
theorem isSteady_roundPush (thin_pos : 0 < thin) (k : ℝ) {W : ℝ} (o : E) (across : E →L[ℝ] E)
    (fits : thick < W) : IsSteadyPush thin thick (roundPush k W o across) := by
  intro R s steady
  have radius : IsSteady (rodsWithin E thin thick R) fun x => x.2.2.2 := isSteady_radius thin_pos
  have part := isSteady_across o across steady
  exact (((IsSteady.const k).mul ((IsSteady.const 0).max ((part.norm.add radius).sub
    (.const W)))).mul ((part.norm.max ((IsSteady.const W).sub radius)).inv (sub_pos.mpr fits)
      fun x within => le_max_of_le_right (by linarith [within.2.2.2.2]))).smul part.neg

/-! ## The ends of a rod -/

/-- The force on a rod that a wall pushes at both ends. -/
noncomputable def endsForce (push : ℝ → E → E) (x : RodPlace E) : E :=
  push x.2.2.2 (rodPoint x (-(x.2.2.1 / 2))) + push x.2.2.2 (rodPoint x (x.2.2.1 / 2))

/-- The moment of that force: the push at each end times its place along the rod. -/
noncomputable def endsMoment (push : ℝ → E → E) (x : RodPlace E) : E :=
  -(x.2.2.1 / 2) • push x.2.2.2 (rodPoint x (-(x.2.2.1 / 2))) +
    (x.2.2.1 / 2) • push x.2.2.2 (rodPoint x (x.2.2.1 / 2))

/-- **The force and the moment of a wall on the ends of a rod have no jump**, where its push on a
point has none. -/
theorem isSteady_endsForce {push : ℝ → E → E} (steady_push : IsSteadyPush thin thick push)
    (R : ℝ) : IsSteady (rodsWithin E thin thick R) (endsForce push) ∧
      IsSteady (rodsWithin E thin thick R) (endsMoment push) := by
  have half : IsSteady (rodsWithin E thin thick R) fun x => x.2.2.1 / 2 := isSteady_half
  have first := steady_push R _ half.neg
  have last := steady_push R _ half
  exact ⟨first.add last, (half.neg.smul first).add (half.smul last)⟩

/-! ## Obstacles -/

/-- **An obstacle**: a convex body whose surface can be moved in, with what the law of contact
states. -/
structure Obstacle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- the obstacle with its surface moved in by a distance -/
  body : ℝ → Set E
  /-- `π p`, the point of that body nearest to a point `p` -/
  nearest : ℝ → E → E
  /-- the least half-extent, which is the farthest the surface moves in -/
  extent : ℝ
  /-- `k`, the force per unit of overlap -/
  k : ℝ
  /-- `κ`, how strongly the middle of a cell is preferred among points equally near -/
  κ : ℝ
  /-- the nearest point is a point of the body -/
  nearest_mem : ∀ ρ ∈ Set.Icc 0 extent, ∀ p, nearest ρ p ∈ body ρ
  /-- the body lies on the far side of the nearest point -/
  inner_nearest_le : ∀ ρ ∈ Set.Icc 0 extent, ∀ p, ∀ w ∈ body ρ,
    ⟪p - nearest ρ p, w - nearest ρ p⟫ ≤ 0
  /-- the nearest point moves no faster than a multiple of how far the surface moves in -/
  nearest_near : ∀ ρ ∈ Set.Icc 0 extent, ∀ ρ' ∈ Set.Icc 0 extent, ∀ p,
    ‖nearest ρ p - nearest ρ' p‖ ≤ 3 * |ρ - ρ'|
  /-- the body has an extent -/
  extent_pos : 0 < extent
  /-- an obstacle pushes and does not pull -/
  k_nonneg : 0 ≤ k
  /-- the middle is preferred -/
  κ_pos : 0 < κ

namespace Obstacle

variable (wall : Obstacle E)

/-- `ρ`, the thickness of the skin for a cell of radius `r` -/
noncomputable def skin (r : ℝ) : ℝ := min (r / 20) wall.extent

/-- A skin is a distance that the surface can move in. -/
theorem skin_mem {r : ℝ} (r_nonneg : 0 ≤ r) : wall.skin r ∈ Set.Icc 0 wall.extent :=
  ⟨le_min (by positivity) wall.extent_pos.le, min_le_right _ _⟩

/-- A skin has a thickness. -/
theorem skin_pos {r : ℝ} (r_pos : 0 < r) : 0 < wall.skin r :=
  lt_min (by positivity) wall.extent_pos

/-- `p - π p`, the offset of a point from the body inside the skin of a cell of radius `r` -/
noncomputable def away (r : ℝ) (p : E) : E := p - wall.nearest (wall.skin r) p

variable {r : ℝ}

/-- **The offsets of two points part no faster than the points**, and in the same sense. -/
theorem norm_sq_away_sub_le (r_nonneg : 0 ≤ r) (p q : E) :
    ‖wall.away r p - wall.away r q‖ ^ 2 ≤ ⟪wall.away r p - wall.away r q, p - q⟫ := by
  have mem := wall.skin_mem r_nonneg
  have first := wall.inner_nearest_le _ mem p _ (wall.nearest_mem _ mem q)
  have second := wall.inner_nearest_le _ mem q _ (wall.nearest_mem _ mem p)
  set π := wall.nearest (wall.skin r) with π_eq
  have split : ⟪wall.away r p - wall.away r q, p - q⟫ = ‖wall.away r p - wall.away r q‖ ^ 2 -
      (⟪p - π p, π q - π p⟫ + ⟪q - π q, π p - π q⟫) := by
    rw [← real_inner_self_eq_norm_sq]
    unfold away
    simp only [← π_eq, inner_sub_left, inner_sub_right]
    ring
  linarith

/-- **The offset moves no farther than the point.** -/
theorem norm_away_sub_le (r_nonneg : 0 ≤ r) (p q : E) :
    ‖wall.away r p - wall.away r q‖ ≤ ‖p - q‖ := by
  have le := (wall.norm_sq_away_sub_le r_nonneg p q).trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (wall.away r p - wall.away r q)).eq_or_lt with zero | pos
  · rw [← zero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by rwa [← sq]) pos

/-- The offset moves no faster than a multiple of the radius. -/
theorem norm_away_radius_sub_le {r' : ℝ} (r_nonneg : 0 ≤ r) (r'_nonneg : 0 ≤ r') (p : E) :
    ‖wall.away r p - wall.away r' p‖ ≤ |r - r'| := by
  have near := wall.nearest_near _ (wall.skin_mem r'_nonneg) _ (wall.skin_mem r_nonneg) p
  have skins : |wall.skin r' - wall.skin r| ≤ |r' / 20 - r / 20| := by
    have := abs_min_sub_min_le_max (r' / 20) wall.extent (r / 20) wall.extent
    rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at this
  have scale : |r' / 20 - r / 20| = |r - r'| / 20 := by
    rw [← sub_div, abs_div, abs_sub_comm, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  have same : wall.away r p - wall.away r' p =
      wall.nearest (wall.skin r') p - wall.nearest (wall.skin r) p := by
    unfold away
    abel
  rw [same]
  linarith [abs_nonneg (r - r')]

/-- **The offset varies no faster than the point and the radius together.** -/
theorem norm_away_sub_le' {r' : ℝ} (r_nonneg : 0 ≤ r) (r'_nonneg : 0 ≤ r') (p q : E) :
    ‖wall.away r p - wall.away r' q‖ ≤ ‖p - q‖ + |r - r'| :=
  (norm_sub_le_norm_sub_add_norm_sub _ (wall.away r q) _).trans
    (add_le_add (wall.norm_away_sub_le r_nonneg p q)
      (wall.norm_away_radius_sub_le r_nonneg r'_nonneg q))

/-- **The push of an obstacle** on a point of the centerline of a cell of radius `r`. -/
noncomputable def push (r : ℝ) (p : E) : E :=
  (wall.k * max 0 (r + wall.skin r - ‖wall.away r p‖) *
    (max ‖wall.away r p‖ (wall.skin r))⁻¹) • wall.away r p

/-- **The gap to an obstacle** from the surface of a ball of radius `r` about `p`. -/
noncomputable def gap (r : ℝ) (p : E) : ℝ := ‖wall.away r p‖ - (r + wall.skin r)

/-- **The push of an obstacle is that of a spring** along the way out of it, times a weight that
falls to zero as the point enters the body. -/
theorem push_eq (r_pos : 0 < r) (p : E) : wall.push r p =
    (min 1 (‖wall.away r p‖ / wall.skin r) *
      (wall.k * max 0 (r + wall.skin r - ‖wall.away r p‖))) •
        ‖wall.away r p‖⁻¹ • wall.away r p := by
  rcases eq_or_ne (wall.away r p) 0 with zero | apart
  · simp [push, zero]
  have length_pos : 0 < ‖wall.away r p‖ := norm_pos_iff.mpr apart
  have ρ_pos := wall.skin_pos r_pos
  unfold push
  rw [smul_smul]
  congr 1
  rcases le_total ‖wall.away r p‖ (wall.skin r) with near | far
  · rw [max_eq_right near, min_eq_right ((div_le_one ρ_pos).mpr near)]
    field_simp
  · rw [max_eq_left far, min_eq_left ((one_le_div ρ_pos).mpr far)]
    ring

/-- **An obstacle pushes no harder than a spring** on the radius and the skin together. -/
theorem norm_push_le (r_pos : 0 < r) (p : E) :
    ‖wall.push r p‖ ≤ wall.k * (r + wall.skin r) := by
  have k_nonneg := wall.k_nonneg
  have ρ_pos := wall.skin_pos r_pos
  have overlap_le : max 0 (r + wall.skin r - ‖wall.away r p‖) ≤ r + wall.skin r :=
    max_le (by linarith) (by linarith [norm_nonneg (wall.away r p)])
  have wide : 0 < max ‖wall.away r p‖ (wall.skin r) := lt_max_of_lt_right ρ_pos
  have share : (max ‖wall.away r p‖ (wall.skin r))⁻¹ * ‖wall.away r p‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ wide, mul_one]
    exact le_max_left _ _
  unfold push
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) share).trans
    (mul_le_mul_of_nonneg_left overlap_le k_nonneg)

section Steady

variable (thin_pos : 0 < thin)
include thin_pos

omit [InnerProductSpace ℝ E] in
/-- A radius within the region is positive. -/
private theorem radius_pos {R : ℝ} {x : RodPlace E} (within : x ∈ rodsWithin E thin thick R) :
    0 < x.2.2.2 :=
  thin_pos.trans_le within.2.2.2.1

omit [InnerProductSpace ℝ E] in
/-- The skin is steady. -/
theorem isSteady_skin [InnerProductSpace ℝ E] (wall : Obstacle E) (R : ℝ) :
    IsSteady (rodsWithin E thin thick R) fun x => wall.skin x.2.2.2 := by
  unfold skin
  simp only [div_eq_mul_inv]
  exact ((isSteady_radius thin_pos).mul (.const _)).min (.const _)

/-- The offset is steady at a steady place along the rod. -/
theorem isSteady_away : IsSteadyPush thin thick wall.away := by
  intro R s steady
  obtain ⟨⟨B, B_le⟩, K, K_le⟩ := steady.rodPoint
  obtain ⟨-, L, L_le⟩ : IsSteady (rodsWithin E thin thick R) fun x => x.2.2.2 :=
    isSteady_radius thin_pos
  have thick_nonneg : ∀ x ∈ rodsWithin E thin thick R, |x.2.2.2| ≤ thick := fun x within => by
    rw [abs_of_pos (radius_pos thin_pos within)]
    exact within.2.2.2.2
  refine ⟨⟨‖wall.away 0 0‖ + (B + thick), fun x within => ?_⟩, K + L,
    fun x within y within' => ?_⟩
  · have moved := wall.norm_away_sub_le' (radius_pos thin_pos within).le le_rfl
      (rodPoint x (s x)) 0
    rw [sub_zero, sub_zero] at moved
    have := norm_le_norm_add_norm_sub' (wall.away x.2.2.2 (rodPoint x (s x))) (wall.away 0 0)
    linarith [B_le x within, thick_nonneg x within]
  · rw [add_mul]
    exact (wall.norm_away_sub_le' (radius_pos thin_pos within).le
      (radius_pos thin_pos within').le _ _).trans
        (add_le_add (K_le x within y within') (L_le x within y within'))

omit thin_pos in
/-- The least thickness of a skin. -/
private theorem le_skin {R : ℝ} {x : RodPlace E} (within : x ∈ rodsWithin E thin thick R) :
    wall.skin thin ≤ wall.skin x.2.2.2 :=
  min_le_min (by linarith [within.2.2.2.1]) le_rfl

/-- **The gap to an obstacle is steady.** -/
theorem isSteady_gap : IsSteadyGap thin thick wall.gap := fun R s steady =>
  (wall.isSteady_away thin_pos R s steady).norm.sub
    ((isSteady_radius thin_pos).add (isSteady_skin thin_pos wall R))

/-- **The push of an obstacle is steady.** -/
theorem isSteady_push : IsSteadyPush thin thick wall.push := by
  intro R s steady
  have away := wall.isSteady_away thin_pos R s steady
  have skin := isSteady_skin (thick := thick) thin_pos wall R
  exact (((IsSteady.const _).mul ((IsSteady.const _).max
    (((isSteady_radius thin_pos).add skin).sub away.norm))).mul
      ((away.norm.max skin).inv (wall.skin_pos thin_pos)
        fun _ within => (wall.le_skin within).trans (le_max_right _ _))).smul away

end Steady

/-! ### The point between the ends -/

/-- **The slope along the rod** of half the squared distance from the body, with the preference for
the middle. -/
noncomputable def slope (x : RodPlace E) (s : ℝ) : ℝ :=
  ⟪wall.away x.2.2.2 (rodPoint x s), x.2.1⟫ + wall.κ * s

/-- **The slope rises by at least `κ` per unit of length.** -/
theorem slope_rises {x : RodPlace E} (r_nonneg : 0 ≤ x.2.2.2) (s t : ℝ) :
    wall.κ * (s - t) ^ 2 ≤ (wall.slope x s - wall.slope x t) * (s - t) := by
  have along : rodPoint x s - rodPoint x t = (s - t) • x.2.1 := by
    unfold rodPoint
    rw [sub_smul]
    abel
  have rises := (sq_nonneg _).trans
    (wall.norm_sq_away_sub_le r_nonneg (rodPoint x s) (rodPoint x t))
  rw [along, inner_smul_right, inner_sub_left] at rises
  unfold slope
  linear_combination rises

/-- The slope is continuous along the rod. -/
theorem continuous_slope {x : RodPlace E} (r_nonneg : 0 ≤ x.2.2.2) :
    Continuous (wall.slope x) := by
  have away : Continuous (wall.away x.2.2.2) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      exact wall.norm_away_sub_le r_nonneg p q).continuous
  unfold slope rodPoint
  fun_prop

/-- **The slope is zero at exactly one place** of the line through the rod. -/
theorem existsUnique_slope {x : RodPlace E} (r_nonneg : 0 ≤ x.2.2.2) :
    ∃! s, wall.slope x s = 0 := by
  have κ_pos := wall.κ_pos
  refine existsUnique_of_exists_of_unique ?_ fun s t at_s at_t => ?_
  · let M := |wall.slope x 0| / wall.κ
    have M_nonneg : 0 ≤ M := by positivity
    have M_eq : wall.κ * M = |wall.slope x 0| := mul_div_cancel₀ _ κ_pos.ne'
    have low : wall.slope x (-M) ≤ 0 := by
      rcases M_nonneg.eq_or_lt with zero | pos
      · rw [← zero, neg_zero]
        rw [← zero, mul_zero] at M_eq
        exact (abs_eq_zero.mp M_eq.symm).le
      · have rises := wall.slope_rises r_nonneg 0 (-M)
        have : wall.κ * M ≤ wall.slope x 0 - wall.slope x (-M) :=
          le_of_mul_le_mul_right (by linear_combination rises) pos
        linarith [le_abs_self (wall.slope x 0)]
    have high : 0 ≤ wall.slope x M := by
      rcases M_nonneg.eq_or_lt with zero | pos
      · rw [← zero]
        rw [← zero, mul_zero] at M_eq
        exact (abs_eq_zero.mp M_eq.symm).ge
      · have rises := wall.slope_rises r_nonneg M 0
        have : wall.κ * M ≤ wall.slope x M - wall.slope x 0 :=
          le_of_mul_le_mul_right (by linear_combination rises) pos
        linarith [neg_abs_le (wall.slope x 0)]
    obtain ⟨s, -, at_s⟩ := intermediate_value_Icc (by linarith : -M ≤ M)
      (wall.continuous_slope r_nonneg).continuousOn ⟨low, high⟩
    exact ⟨s, at_s⟩
  · have rises := wall.slope_rises r_nonneg s t
    rw [at_s, at_t, sub_zero, zero_mul] at rises
    have : (s - t) ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right rises κ_pos) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)

open Classical in
/-- **The place where the slope is zero**, or the middle for a rod with no radius. -/
noncomputable def level (x : RodPlace E) : ℝ :=
  if r_nonneg : 0 ≤ x.2.2.2 then (wall.existsUnique_slope r_nonneg).choose else 0

/-- The slope is zero there. -/
theorem slope_level {x : RodPlace E} (r_nonneg : 0 ≤ x.2.2.2) :
    wall.slope x (wall.level x) = 0 := by
  unfold level
  rw [dite_eq_left r_nonneg]
  exact (wall.existsUnique_slope r_nonneg).choose_spec.1

section Steady

variable (thin_pos : 0 < thin)
include thin_pos

/-- Two slopes at one place differ by a multiple of how far the rods are apart. -/
theorem exists_slope_sub_le (thick R B : ℝ) : ∃ K, ∀ x ∈ rodsWithin E thin thick R,
    ∀ y ∈ rodsWithin E thin thick R, ∀ s, |s| ≤ B →
      |wall.slope x s - wall.slope y s| ≤ K * dist x y := by
  -- The offset at a place is that at the center plus at most the place itself.
  refine ⟨(‖wall.away 0 0‖ + thick + R + B) + (2 + B), fun x x_mem y y_mem s s_le => ?_⟩
  have x_pos := radius_pos thin_pos x_mem
  have y_pos := radius_pos thin_pos y_mem
  have s_nonneg := (abs_nonneg s).trans s_le
  have centers : ‖x.1 - y.1‖ ≤ dist x y := by
    rw [← dist_eq_norm]
    exact le_max_left _ _
  have axes : ‖x.2.1 - y.2.1‖ ≤ dist x y := by
    rw [← dist_eq_norm]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have radii : |x.2.2.2 - y.2.2.2| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have points : ‖rodPoint x s - rodPoint y s‖ ≤ (1 + B) * dist x y := by
    have split : rodPoint x s - rodPoint y s = (x.1 - y.1) + s • (x.2.1 - y.2.1) := by
      unfold rodPoint
      rw [smul_sub]
      abel
    rw [split]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul s_le axes (norm_nonneg _) s_nonneg
    linarith
  have size : ‖wall.away x.2.2.2 (rodPoint x s)‖ ≤ ‖wall.away 0 0‖ + thick + R + B := by
    have moved := wall.norm_away_sub_le' x_pos.le le_rfl (rodPoint x s) 0
    have length : ‖rodPoint x s‖ ≤ R + B := by
      refine (norm_add_le _ _).trans (add_le_add x_mem.1 ?_)
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) x_mem.2.1).trans s_le
    rw [sub_zero, sub_zero, abs_of_pos x_pos] at moved
    linarith [norm_le_norm_add_norm_sub' (wall.away x.2.2.2 (rodPoint x s)) (wall.away 0 0),
      x_mem.2.2.2.2]
  have split : wall.slope x s - wall.slope y s =
      ⟪wall.away x.2.2.2 (rodPoint x s), x.2.1 - y.2.1⟫ +
        ⟪wall.away x.2.2.2 (rodPoint x s) - wall.away y.2.2.2 (rodPoint y s), y.2.1⟫ := by
    unfold slope
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [split, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul size axes (norm_nonneg _) ((norm_nonneg _).trans size))
  · refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) y_mem.2.1).trans ?_
    refine (wall.norm_away_sub_le' x_pos.le y_pos.le _ _).trans ?_
    linarith

/-- **The place where the slope is zero is steady.** -/
theorem isSteady_level (R : ℝ) : IsSteady (rodsWithin E thin thick R) wall.level := by
  have κ_pos := wall.κ_pos
  have bounded : ∀ x ∈ rodsWithin E thin thick R,
      |wall.level x| ≤ (‖wall.away 0 0‖ + thick + R) / wall.κ := by
    intro x x_mem
    have x_pos := radius_pos thin_pos x_mem
    have rises := wall.slope_rises x_pos.le (wall.level x) 0
    rw [wall.slope_level x_pos.le, sub_zero, zero_sub] at rises
    have start : |wall.slope x 0| ≤ ‖wall.away 0 0‖ + thick + R := by
      have moved := wall.norm_away_sub_le' x_pos.le le_rfl x.1 0
      rw [sub_zero, sub_zero, abs_of_pos x_pos] at moved
      have := norm_le_norm_add_norm_sub' (wall.away x.2.2.2 x.1) (wall.away 0 0)
      have inner_le := (abs_real_inner_le_norm (wall.away x.2.2.2 x.1) x.2.1).trans
        (mul_le_of_le_one_right (norm_nonneg _) x_mem.2.1)
      simp only [slope, rodPoint, zero_smul, add_zero, mul_zero]
      linarith [x_mem.1, x_mem.2.2.2.2]
    rw [le_div_iff₀ κ_pos]
    rcases (abs_nonneg (wall.level x)).eq_or_lt with zero | pos
    · rw [← zero, zero_mul]
      exact (abs_nonneg _).trans start
    · refine le_of_mul_le_mul_right ?_ pos
      have product := le_abs_self (-wall.slope x 0 * wall.level x)
      rw [abs_mul, abs_neg] at product
      have := mul_le_mul_of_nonneg_right start pos.le
      have square := sq_abs (wall.level x)
      nlinarith
  obtain ⟨K, K_le⟩ :=
    wall.exists_slope_sub_le thin_pos thick R ((‖wall.away 0 0‖ + thick + R) / wall.κ)
  refine ⟨⟨_, bounded⟩, K / wall.κ, fun x x_mem y y_mem => ?_⟩
  have rises := wall.slope_rises (radius_pos thin_pos x_mem).le (wall.level x) (wall.level y)
  have differ := K_le x x_mem y y_mem _ (bounded y y_mem)
  rw [wall.slope_level (radius_pos thin_pos y_mem).le, sub_zero] at differ
  rw [wall.slope_level (radius_pos thin_pos x_mem).le, zero_sub] at rises
  rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ κ_pos]
  rcases (abs_nonneg (wall.level x - wall.level y)).eq_or_lt with zero | pos
  · rw [← zero, zero_mul]
    exact (abs_nonneg _).trans differ
  · refine le_of_mul_le_mul_right ?_ pos
    have product := le_abs_self (-wall.slope x (wall.level y) * (wall.level x - wall.level y))
    rw [abs_mul, abs_neg] at product
    have := mul_le_mul_of_nonneg_right differ pos.le
    have square := sq_abs (wall.level x - wall.level y)
    nlinarith

end Steady

/-- **The place of the contact between the ends**, held to the rod. -/
noncomputable def between (x : RodPlace E) : ℝ := held (x.2.2.1 / 2) (wall.level x)

/-- The distance of the nearer end from the body. -/
noncomputable def endDistance (x : RodPlace E) : ℝ :=
  min ‖wall.away x.2.2.2 (rodPoint x (-(x.2.2.1 / 2)))‖
    ‖wall.away x.2.2.2 (rodPoint x (x.2.2.1 / 2))‖

/-- How much nearer the point between the ends is than both ends, as a share of the skin. -/
noncomputable def betweenShare (x : RodPlace E) : ℝ :=
  max 0 (min 1 ((wall.endDistance x - ‖wall.away x.2.2.2 (rodPoint x (wall.between x))‖) /
    wall.skin x.2.2.2))

/-- **The push between the ends**, by how much nearer that point is than both ends. -/
noncomputable def betweenPush (x : RodPlace E) : E :=
  wall.betweenShare x • wall.push x.2.2.2 (rodPoint x (wall.between x))

/-- **The force** of an obstacle on a rod. -/
noncomputable def force (x : RodPlace E) : E := endsForce wall.push x + wall.betweenPush x

/-- **The moment** of that force along the rod: each push times its place. -/
noncomputable def moment (x : RodPlace E) : E :=
  endsMoment wall.push x + wall.between x • wall.betweenPush x

/-- The push between the ends is no harder than a spring's. -/
theorem norm_betweenPush_le {x : RodPlace E} (r_pos : 0 < x.2.2.2) :
    ‖wall.betweenPush x‖ ≤ wall.k * (x.2.2.2 + wall.skin x.2.2.2) := by
  have share_nonneg : 0 ≤ wall.betweenShare x := le_max_left _ _
  have share_le : wall.betweenShare x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  unfold betweenPush
  rw [norm_smul, Real.norm_of_nonneg share_nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) share_le).trans (wall.norm_push_le r_pos _)

section Steady

variable (thin_pos : 0 < thin) {R : ℝ}
include thin_pos

/-- The place of the contact between the ends is steady. -/
theorem isSteady_between : IsSteady (rodsWithin E thin thick R) wall.between :=
  isSteady_half.held (wall.isSteady_level thin_pos R)

/-- The push between the ends is steady. -/
theorem isSteady_betweenPush : IsSteady (rodsWithin E thin thick R) wall.betweenPush := by
  have half : IsSteady (rodsWithin E thin thick R) fun x => x.2.2.1 / 2 := isSteady_half
  have between := wall.isSteady_between (thick := thick) (R := R) thin_pos
  have distance {s : RodPlace E → ℝ} (steady : IsSteady (rodsWithin E thin thick R) s) :=
    (wall.isSteady_away thin_pos R s steady).norm
  refine IsSteady.smul ?_ (wall.isSteady_push thin_pos R _ between)
  unfold betweenShare
  simp only [div_eq_mul_inv _ (wall.skin _)]
  exact (IsSteady.const 0).max ((IsSteady.const 1).min
    ((((distance half.neg).min (distance half)).sub (distance between)).mul
      ((isSteady_skin thin_pos wall R).inv (wall.skin_pos thin_pos)
        fun _ within => wall.le_skin within)))

/-- **The force of an obstacle on a rod has no jump, and neither has its moment**: they are bounded,
and they change by at most a multiple of how far the rod moves, whether it slides over an edge, tips
over it, or lies flat. -/
theorem isSteady_force : IsSteady (rodsWithin E thin thick R) wall.force ∧
    IsSteady (rodsWithin E thin thick R) wall.moment := by
  have ends := isSteady_endsForce (wall.isSteady_push (thick := thick) thin_pos) R
  have push := wall.isSteady_betweenPush (thick := thick) (R := R) thin_pos
  exact ⟨ends.1.add push, ends.2.add ((wall.isSteady_between thin_pos).smul push)⟩

end Steady

end Obstacle

end MicroSimulator
