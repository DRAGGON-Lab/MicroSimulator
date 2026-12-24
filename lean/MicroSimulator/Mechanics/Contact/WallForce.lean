module

public import MicroSimulator.Mechanics.Contact.PairForce /- RodPlace, held -/
public import MicroSimulator.Mechanics.Contact.SurfaceDistance /- planar -/
public import MicroSimulator.Steady /- IsSteady -/
public import Mathlib.Analysis.InnerProductSpace.Continuous /- continuity of the slope -/
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal /- nearest point -/
public import Mathlib.Analysis.Normed.Operator.NormedSpace /- the size of a linear map -/

/-!
# The force of walls on a rod

A chamber's walls and the obstacles in it push a cell off. Each wall here pushes a point of the
cell's centerline with a force that depends on where the point is, and a rod feels that push at its
ends. An obstacle also pushes the rod between its ends, where the centerline comes nearest to it.

**A flat wall** pushes along its normal with a spring's force on the overlap (`planePush`). **A
round wall** that holds cells inside, a sphere or the barrel of a cylinder, pushes toward its center
or its axis (`roundPush`). That direction is lost at the center, where a wall wider than the cell
does not reach.

**An obstacle** pushes as a slightly smaller convex body with a skin of thickness `ρ`. For a point
`p` whose nearest point of that body is `π p`, the push is along `p - π p`, with a spring's force on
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
rod moves. The bodies the engine has, boxes, cylinders, and balls, are closed and convex
(`boxBody_isBody`, `cylinderBody_isBody`, `ballBody_isBody`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Rods within a region** of size `R`. -/
def rodsWithin (E : Type*) [NormedAddCommGroup E] (R : ℝ) : Set (RodPlace E) :=
  {x | ‖x.1‖ ≤ R ∧ ‖x.2.1‖ = 1 ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ R}

/-- The point of a rod's centerline at the place `s` along its axis. -/
def rodPoint (x : RodPlace E) (s : ℝ) : E := x.1 + s • x.2.1

/-! ## Walls that hold cells inside -/

/-- **The push of a flat wall** through `o`, whose unit normal `n` points to the cells, on a point
of the centerline of a cell of radius `r`. -/
noncomputable def planePush (k r : ℝ) (o n p : E) : E := (k * max 0 (r - ⟪n, p - o⟫)) • n

/-- **The push of a round wall** of radius `W` about `o` that holds cells inside. The map `across`
keeps the part of a vector across the axis of a cylinder, and all of it for a sphere. -/
noncomputable def roundPush (k r W : ℝ) (o : E) (across : E →L[ℝ] E) (p : E) : E :=
  (k * max 0 (‖across (p - o)‖ + r - W) * (max ‖across (p - o)‖ (W - r))⁻¹) • -across (p - o)

/-- **A round wall pushes as a spring** on the overlap, toward the center or the axis. -/
theorem roundPush_eq {k r W : ℝ} {o p : E} {across : E →L[ℝ] E} :
    roundPush k r W o across p = (k * max 0 (‖across (p - o)‖ + r - W)) •
      ‖across (p - o)‖⁻¹ • -across (p - o) := by
  unfold roundPush
  rw [smul_smul]
  congr 1
  rcases le_total ‖across (p - o)‖ (W - r) with clear | touching
  · rw [max_eq_left (by linarith : ‖across (p - o)‖ + r - W ≤ 0)]
    ring
  · rw [max_eq_left touching]

/-- The push of a flat wall is steady on every ball. -/
theorem isSteady_planePush (k r : ℝ) (o n : E) (R : ℝ) :
    IsSteady {p : E | ‖p‖ ≤ R} (planePush k r o n) :=
  ((IsSteady.const k).mul ((IsSteady.const 0).max ((IsSteady.const r).sub
    ((IsSteady.const n).inner ((IsSteady.place R).sub (.const o)))))).smul (.const n)

/-- **The push of a round wall is steady** on every ball, for a wall wider than the cell. -/
theorem isSteady_roundPush (k : ℝ) {r W : ℝ} (o : E) (across : E →L[ℝ] E) (fits : r < W)
    (R : ℝ) : IsSteady {p : E | ‖p‖ ≤ R} (roundPush k r W o across) := by
  have offset : IsSteady {p : E | ‖p‖ ≤ R} fun p => p - o := (IsSteady.place R).sub (.const o)
  have part : IsSteady {p : E | ‖p‖ ≤ R} fun p => across (p - o) := by
    refine .comp (fun B => ⟨⟨‖across‖ * B, fun v within => ?_⟩, ‖across‖, fun v _ w _ => ?_⟩) offset
    · exact (across.le_opNorm v).trans (mul_le_mul_of_nonneg_left within (norm_nonneg _))
    · rw [← map_sub, dist_eq_norm]
      exact across.le_opNorm _
  exact (((IsSteady.const k).mul ((IsSteady.const 0).max ((part.norm.add (.const r)).sub
    (.const W)))).mul ((part.norm.max (.const _)).inv (sub_pos.mpr fits)
      fun _ _ => le_max_right _ _)).smul part.neg

/-! ## The ends of a rod -/

/-- The force on a rod that a wall pushes at both ends. -/
noncomputable def endsForce (push : E → E) (x : RodPlace E) : E :=
  push (rodPoint x (-(x.2.2 / 2))) + push (rodPoint x (x.2.2 / 2))

/-- The moment of that force: the push at each end times its place along the rod. -/
noncomputable def endsMoment (push : E → E) (x : RodPlace E) : E :=
  -(x.2.2 / 2) • push (rodPoint x (-(x.2.2 / 2))) + (x.2.2 / 2) • push (rodPoint x (x.2.2 / 2))

section Rods

variable (E) (R : ℝ)

omit [InnerProductSpace ℝ E] in
/-- The center of a rod is steady. -/
theorem isSteady_center : IsSteady (rodsWithin E R) fun x => x.1 :=
  ⟨⟨R, fun _ within => within.1⟩, 1, fun x _ y _ => by
    rw [one_mul, ← dist_eq_norm]
    exact le_max_left _ _⟩

omit [InnerProductSpace ℝ E] in
/-- The axis of a rod is steady. -/
theorem isSteady_axis : IsSteady (rodsWithin E R) fun x => x.2.1 :=
  ⟨⟨1, fun _ within => within.2.1.le⟩, 1, fun x _ y _ => by
    rw [one_mul, ← dist_eq_norm]
    exact (le_max_left _ _).trans (le_max_right _ _)⟩

omit [InnerProductSpace ℝ E] in
/-- The half-length of a rod is steady. -/
theorem isSteady_half : IsSteady (rodsWithin E R) fun x => x.2.2 / 2 := by
  simp only [div_eq_mul_inv]
  refine IsSteady.mul ⟨⟨R, fun x within => ?_⟩, 1, fun x _ y _ => ?_⟩ (.const _)
  · rw [Real.norm_of_nonneg within.2.2.1]
    exact within.2.2.2
  · rw [one_mul, ← dist_eq_norm]
    exact (le_max_right _ _).trans (le_max_right _ _)

variable {E R}

/-- The point at a steady place along a rod is steady. -/
theorem IsSteady.rodPoint {s : RodPlace E → ℝ} (steady : IsSteady (rodsWithin E R) s) :
    IsSteady (rodsWithin E R) fun x => MicroSimulator.rodPoint x (s x) :=
  (isSteady_center E R).add (steady.smul (isSteady_axis E R))

/-- **The force and the moment of a wall on the ends of a rod have no jump**, where its push on a
point has none. -/
theorem isSteady_endsForce {push : E → E}
    (steady_push : ∀ B, IsSteady {p : E | ‖p‖ ≤ B} push) :
    IsSteady (rodsWithin E R) (endsForce push) ∧ IsSteady (rodsWithin E R) (endsMoment push) := by
  have half := isSteady_half E R
  have first := IsSteady.comp steady_push half.neg.rodPoint
  have last := IsSteady.comp steady_push half.rodPoint
  exact ⟨first.add last, (half.neg.smul first).add (half.smul last)⟩

end Rods

/-! ## Obstacles -/

/-- **An obstacle**: the convex body inside its skin, with what the law of contact states. -/
structure Obstacle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- the obstacle without its skin -/
  body : Set E
  /-- `k`, the force per unit of overlap -/
  k : ℝ
  /-- `r`, the radius of the cell -/
  r : ℝ
  /-- `ρ`, the thickness of the skin -/
  ρ : ℝ
  /-- `κ`, how strongly the middle of a cell is preferred among points equally near -/
  κ : ℝ
  /-- there is a body -/
  nonempty : body.Nonempty
  /-- the body holds its surface -/
  closed : IsClosed body
  /-- the body is convex -/
  convex : Convex ℝ body
  /-- the skin has a thickness -/
  ρ_pos : 0 < ρ
  /-- the middle is preferred -/
  κ_pos : 0 < κ

namespace Obstacle

variable [CompleteSpace E] (wall : Obstacle E)

/-- A point outside or inside a convex body has a nearest point of it, and the body lies on the far
side of that point. -/
theorem exists_nearest (p : E) :
    ∃ q ∈ wall.body, ∀ w ∈ wall.body, ⟪p - q, w - q⟫ ≤ 0 := by
  obtain ⟨q, q_mem, least⟩ := exists_norm_eq_iInf_of_complete_convex wall.nonempty
    wall.closed.isComplete wall.convex p
  exact ⟨q, q_mem, (norm_eq_iInf_iff_real_inner_le_zero wall.convex q_mem).mp least⟩

/-- `π p`, the point of the body nearest to `p` -/
noncomputable def nearest (p : E) : E := (wall.exists_nearest p).choose

/-- `p - π p`, the offset of a point from the body -/
noncomputable def away (p : E) : E := p - wall.nearest p

/-- **The offsets of two points part no faster than the points**, and in the same sense. -/
theorem norm_sq_away_sub_le (p q : E) :
    ‖wall.away p - wall.away q‖ ^ 2 ≤ ⟪wall.away p - wall.away q, p - q⟫ := by
  obtain ⟨p_mem, p_far⟩ := (wall.exists_nearest p).choose_spec
  obtain ⟨q_mem, q_far⟩ := (wall.exists_nearest q).choose_spec
  have first := p_far _ q_mem
  have second := q_far _ p_mem
  change ⟪p - wall.nearest p, wall.nearest q - wall.nearest p⟫ ≤ 0 at first
  change ⟪q - wall.nearest q, wall.nearest p - wall.nearest q⟫ ≤ 0 at second
  have split : ⟪wall.away p - wall.away q, p - q⟫ = ‖wall.away p - wall.away q‖ ^ 2 -
      (⟪p - wall.nearest p, wall.nearest q - wall.nearest p⟫ +
        ⟪q - wall.nearest q, wall.nearest p - wall.nearest q⟫) := by
    rw [← real_inner_self_eq_norm_sq]
    unfold away
    simp only [inner_sub_left, inner_sub_right]
    ring
  linarith

/-- **The offset moves no farther than the point.** -/
theorem norm_away_sub_le (p q : E) : ‖wall.away p - wall.away q‖ ≤ ‖p - q‖ := by
  have le := (wall.norm_sq_away_sub_le p q).trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (wall.away p - wall.away q)).eq_or_lt with zero | pos
  · rw [← zero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by rwa [← sq]) pos

/-- The offset is steady on every ball. -/
theorem isSteady_away (R : ℝ) : IsSteady {p : E | ‖p‖ ≤ R} wall.away := by
  refine ⟨⟨‖wall.away 0‖ + R, fun p within => ?_⟩, 1, fun p _ q _ => ?_⟩
  · have moved := wall.norm_away_sub_le p 0
    rw [sub_zero] at moved
    have := norm_le_norm_add_norm_sub' (wall.away p) (wall.away 0)
    have within : ‖p‖ ≤ R := within
    linarith
  · rw [one_mul, dist_eq_norm]
    exact wall.norm_away_sub_le p q

/-- **The push of an obstacle** on a point of the centerline. -/
noncomputable def push (p : E) : E :=
  (wall.k * max 0 (wall.r + wall.ρ - ‖wall.away p‖) * (max ‖wall.away p‖ wall.ρ)⁻¹) • wall.away p

/-- **The push of an obstacle is that of a spring** along the way out of it, times a weight that
falls to zero as the point enters the body. -/
theorem push_eq (p : E) : wall.push p =
    (min 1 (‖wall.away p‖ / wall.ρ) * (wall.k * max 0 (wall.r + wall.ρ - ‖wall.away p‖))) •
      ‖wall.away p‖⁻¹ • wall.away p := by
  rcases eq_or_ne (wall.away p) 0 with zero | apart
  · simp [push, zero]
  have length_pos : 0 < ‖wall.away p‖ := norm_pos_iff.mpr apart
  have ρ_pos := wall.ρ_pos
  unfold push
  rw [smul_smul]
  congr 1
  rcases le_total ‖wall.away p‖ wall.ρ with near | far
  · rw [max_eq_right near, min_eq_right ((div_le_one ρ_pos).mpr near)]
    field_simp
  · rw [max_eq_left far, min_eq_left ((one_le_div ρ_pos).mpr far)]
    ring

/-- The push of an obstacle is steady on every ball. -/
theorem isSteady_push (R : ℝ) : IsSteady {p : E | ‖p‖ ≤ R} wall.push := by
  have away := wall.isSteady_away R
  exact (((IsSteady.const _).mul ((IsSteady.const _).max ((IsSteady.const _).sub away.norm))).mul
    ((away.norm.max (.const _)).inv wall.ρ_pos fun _ _ => le_max_right _ _)).smul away

/-! ### The point between the ends -/

/-- **The slope along the rod** of half the squared distance from the body, with the preference for
the middle. -/
noncomputable def slope (x : RodPlace E) (s : ℝ) : ℝ :=
  ⟪wall.away (rodPoint x s), x.2.1⟫ + wall.κ * s

/-- **The slope rises by at least `κ` per unit of length.** -/
theorem slope_rises (x : RodPlace E) (s t : ℝ) :
    wall.κ * (s - t) ^ 2 ≤ (wall.slope x s - wall.slope x t) * (s - t) := by
  have along : rodPoint x s - rodPoint x t = (s - t) • x.2.1 := by
    unfold rodPoint
    rw [sub_smul]
    abel
  have rises := (sq_nonneg _).trans (wall.norm_sq_away_sub_le (rodPoint x s) (rodPoint x t))
  rw [along, inner_smul_right, inner_sub_left] at rises
  unfold slope
  linear_combination rises

/-- The slope is continuous along the rod. -/
theorem continuous_slope (x : RodPlace E) : Continuous (wall.slope x) := by
  have away : Continuous wall.away :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      exact wall.norm_away_sub_le p q).continuous
  unfold slope rodPoint
  fun_prop

/-- **The slope is zero at exactly one place** of the line through the rod. -/
theorem existsUnique_slope (x : RodPlace E) : ∃! s, wall.slope x s = 0 := by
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
      · have rises := wall.slope_rises x 0 (-M)
        have : wall.κ * M ≤ wall.slope x 0 - wall.slope x (-M) :=
          le_of_mul_le_mul_right (by linear_combination rises) pos
        linarith [le_abs_self (wall.slope x 0)]
    have high : 0 ≤ wall.slope x M := by
      rcases M_nonneg.eq_or_lt with zero | pos
      · rw [← zero]
        rw [← zero, mul_zero] at M_eq
        exact (abs_eq_zero.mp M_eq.symm).ge
      · have rises := wall.slope_rises x M 0
        have : wall.κ * M ≤ wall.slope x M - wall.slope x 0 :=
          le_of_mul_le_mul_right (by linear_combination rises) pos
        linarith [neg_abs_le (wall.slope x 0)]
    obtain ⟨s, -, at_s⟩ := intermediate_value_Icc (by linarith : -M ≤ M)
      (wall.continuous_slope x).continuousOn ⟨low, high⟩
    exact ⟨s, at_s⟩
  · have rises := wall.slope_rises x s t
    rw [at_s, at_t, sub_zero, zero_mul] at rises
    have : (s - t) ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right rises κ_pos) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)

/-- **The place where the slope is zero.** -/
noncomputable def level (x : RodPlace E) : ℝ := (wall.existsUnique_slope x).choose

/-- The slope is zero there. -/
theorem slope_level (x : RodPlace E) : wall.slope x (wall.level x) = 0 :=
  (wall.existsUnique_slope x).choose_spec.1

/-- Two slopes at one place differ by a multiple of how far the rods are apart. -/
theorem exists_slope_sub_le (R B : ℝ) : ∃ K, ∀ x ∈ rodsWithin E R, ∀ y ∈ rodsWithin E R,
    ∀ s, |s| ≤ B → |wall.slope x s - wall.slope y s| ≤ K * dist x y := by
  -- The offset at a place is that at the center plus at most the place itself.
  refine ⟨(‖wall.away 0‖ + R + B) + (1 + B), fun x x_mem y y_mem s s_le => ?_⟩
  have s_nonneg := (abs_nonneg s).trans s_le
  have centers : ‖x.1 - y.1‖ ≤ dist x y := by
    rw [← dist_eq_norm]
    exact le_max_left _ _
  have axes : ‖x.2.1 - y.2.1‖ ≤ dist x y := by
    rw [← dist_eq_norm]
    exact (le_max_left _ _).trans (le_max_right _ _)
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
  have size : ‖wall.away (rodPoint x s)‖ ≤ ‖wall.away 0‖ + R + B := by
    have moved := wall.norm_away_sub_le (rodPoint x s) 0
    have length : ‖rodPoint x s‖ ≤ R + B := by
      refine (norm_add_le _ _).trans (add_le_add x_mem.1 ?_)
      rw [norm_smul, x_mem.2.1, mul_one]
      exact s_le
    rw [sub_zero] at moved
    linarith [norm_le_norm_add_norm_sub' (wall.away (rodPoint x s)) (wall.away 0)]
  have split : wall.slope x s - wall.slope y s =
      ⟪wall.away (rodPoint x s), x.2.1 - y.2.1⟫ +
        ⟪wall.away (rodPoint x s) - wall.away (rodPoint y s), y.2.1⟫ := by
    unfold slope
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [split, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul size axes (norm_nonneg _) ((norm_nonneg _).trans size))
  · refine (abs_real_inner_le_norm _ _).trans ?_
    rw [y_mem.2.1, mul_one]
    exact (wall.norm_away_sub_le _ _).trans points

/-- **The place where the slope is zero is steady.** -/
theorem isSteady_level (R : ℝ) : IsSteady (rodsWithin E R) wall.level := by
  have κ_pos := wall.κ_pos
  have bounded : ∀ x ∈ rodsWithin E R, |wall.level x| ≤ (‖wall.away 0‖ + R) / wall.κ := by
    intro x x_mem
    have rises := wall.slope_rises x (wall.level x) 0
    rw [wall.slope_level, sub_zero, zero_sub] at rises
    have start : |wall.slope x 0| ≤ ‖wall.away 0‖ + R := by
      have moved := wall.norm_away_sub_le x.1 0
      rw [sub_zero] at moved
      have := norm_le_norm_add_norm_sub' (wall.away x.1) (wall.away 0)
      have inner_le := abs_real_inner_le_norm (wall.away x.1) x.2.1
      rw [x_mem.2.1, mul_one] at inner_le
      simp only [slope, rodPoint, zero_smul, add_zero, mul_zero]
      linarith [x_mem.1]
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
  obtain ⟨K, K_le⟩ := wall.exists_slope_sub_le R ((‖wall.away 0‖ + R) / wall.κ)
  refine ⟨⟨_, bounded⟩, K / wall.κ, fun x x_mem y y_mem => ?_⟩
  have rises := wall.slope_rises x (wall.level x) (wall.level y)
  have differ := K_le x x_mem y y_mem _ (bounded y y_mem)
  rw [wall.slope_level, sub_zero] at differ
  rw [wall.slope_level, zero_sub] at rises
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

/-- **The place of the contact between the ends**, held to the rod. -/
noncomputable def between (x : RodPlace E) : ℝ := held (x.2.2 / 2) (wall.level x)

/-- The distance of the nearer end from the body. -/
noncomputable def endDistance (x : RodPlace E) : ℝ :=
  min ‖wall.away (rodPoint x (-(x.2.2 / 2)))‖ ‖wall.away (rodPoint x (x.2.2 / 2))‖

/-- **The push between the ends**, by how much nearer that point is than both ends. -/
noncomputable def betweenPush (x : RodPlace E) : E :=
  max 0 (min 1 ((wall.endDistance x - ‖wall.away (rodPoint x (wall.between x))‖) / wall.ρ)) •
    wall.push (rodPoint x (wall.between x))

/-- **The force** of an obstacle on a rod. -/
noncomputable def force (x : RodPlace E) : E := endsForce wall.push x + wall.betweenPush x

/-- **The moment** of that force along the rod: each push times its place. -/
noncomputable def moment (x : RodPlace E) : E :=
  endsMoment wall.push x + wall.between x • wall.betweenPush x

/-- The place of the contact between the ends is steady. -/
theorem isSteady_between (R : ℝ) : IsSteady (rodsWithin E R) wall.between :=
  (isSteady_half E R).held (wall.isSteady_level R)

/-- The push between the ends is steady. -/
theorem isSteady_betweenPush (R : ℝ) : IsSteady (rodsWithin E R) wall.betweenPush := by
  have half := isSteady_half E R
  have between := wall.isSteady_between R
  have distance {s : RodPlace E → ℝ} (steady : IsSteady (rodsWithin E R) s) :
      IsSteady (rodsWithin E R) fun x => ‖wall.away (rodPoint x (s x))‖ :=
    (IsSteady.comp wall.isSteady_away steady.rodPoint).norm
  refine IsSteady.smul ?_ (IsSteady.comp wall.isSteady_push between.rodPoint)
  simp only [div_eq_mul_inv]
  exact (IsSteady.const 0).max ((IsSteady.const 1).min
    ((((distance half.neg).min (distance half)).sub (distance between)).mul (.const _)))

/-- **The force of an obstacle on a rod has no jump, and neither has its moment**: they are bounded,
and they change by at most a multiple of how far the rod moves, whether it slides over an edge, tips
over it, or lies flat. -/
theorem isSteady_force (R : ℝ) : IsSteady (rodsWithin E R) wall.force ∧
    IsSteady (rodsWithin E R) wall.moment := by
  have ends := isSteady_endsForce (R := R) wall.isSteady_push
  have push := wall.isSteady_betweenPush R
  exact ⟨ends.1.add push, ends.2.add ((wall.isSteady_between R).smul push)⟩

end Obstacle

/-! ## The bodies of the engine -/

section Bodies

variable (o : ℝ³)

/-- A box about `o` with the half-extents `half`. -/
def boxBody (half : ℝ³) : Set ℝ³ := {p | ∀ i, |p i - o i| ≤ half i}

/-- A cylinder about `o` along the third axis, of radius `W` and half-height `a`. -/
def cylinderBody (W a : ℝ) : Set ℝ³ := {p | ‖planar (p - o)‖ ≤ W ∧ |p 2 - o 2| ≤ a}

/-- **A box is a body an obstacle may have.** -/
theorem boxBody_isBody {half : ℝ³} (half_nonneg : ∀ i, 0 ≤ half i) :
    (boxBody o half).Nonempty ∧ IsClosed (boxBody o half) ∧ Convex ℝ (boxBody o half) := by
  refine ⟨⟨o, fun i => by simpa using half_nonneg i⟩, ?_, ?_⟩
  · simp only [boxBody, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · intro p p_mem q q_mem a b a_nonneg b_nonneg sum i
    have split : (a • p + b • q) i - o i = a * (p i - o i) + b * (q i - o i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (o i) * sum
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a_nonneg, abs_of_nonneg b_nonneg]
    have first := mul_le_mul_of_nonneg_left (p_mem i) a_nonneg
    have second := mul_le_mul_of_nonneg_left (q_mem i) b_nonneg
    linear_combination first + second + half i * sum

/-- **A cylinder is a body an obstacle may have.** -/
theorem cylinderBody_isBody {W a : ℝ} (W_nonneg : 0 ≤ W) (a_nonneg : 0 ≤ a) :
    (cylinderBody o W a).Nonempty ∧ IsClosed (cylinderBody o W a) ∧
      Convex ℝ (cylinderBody o W a) := by
  have near (p q : ℝ³) : ‖planar p - planar q‖ ≤ ‖p - q‖ := by
    rw [← planar_sub]
    exact norm_planar_le _
  have continuous_planar : Continuous planar :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      exact near p q).continuous
  refine ⟨⟨o, ?_, by simpa using a_nonneg⟩, ?_, ?_⟩
  · exact (norm_planar_le _).trans (by simpa using W_nonneg)
  · exact (isClosed_le (continuous_planar.comp (continuous_id.sub continuous_const)).norm
      continuous_const).inter
        (isClosed_le (f := fun p : ℝ³ => |p 2 - o 2|) (by fun_prop) continuous_const)
  · intro p p_mem q q_mem s t s_nonneg t_nonneg sum
    constructor
    · have split : planar (s • p + t • q - o) = s • planar (p - o) + t • planar (q - o) := by
        ext i
        fin_cases i <;> simp [planar] <;> linear_combination (o _) * sum
      rw [split]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg s_nonneg, Real.norm_of_nonneg t_nonneg]
      have first := mul_le_mul_of_nonneg_left p_mem.1 s_nonneg
      have second := mul_le_mul_of_nonneg_left q_mem.1 t_nonneg
      linear_combination first + second + W * sum
    · have split : (s • p + t • q) 2 - o 2 = s * (p 2 - o 2) + t * (q 2 - o 2) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (o 2) * sum
      rw [split]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg s_nonneg, abs_of_nonneg t_nonneg]
      have first := mul_le_mul_of_nonneg_left p_mem.2 s_nonneg
      have second := mul_le_mul_of_nonneg_left q_mem.2 t_nonneg
      linear_combination first + second + a * sum

/-- **A ball is a body an obstacle may have.** -/
theorem ballBody_isBody {W : ℝ} (W_nonneg : 0 ≤ W) : (Metric.closedBall o W).Nonempty ∧
    IsClosed (Metric.closedBall o W) ∧ Convex ℝ (Metric.closedBall o W) :=
  ⟨⟨o, Metric.mem_closedBall_self W_nonneg⟩, Metric.isClosed_closedBall, convex_closedBall o W⟩

end Bodies

end MicroSimulator
