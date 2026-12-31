module

public import MicroSimulator.Mechanics.Contact.Force.Load /- contactLoad, Obstacle.load -/

/-!
# The contacts behind the forces

`PairForce` and `WallForce` give the forces between cells and at walls as they are felt. A solver
finds them from contacts: places at which two bodies are some gap apart, each with a stiffness, the
most that it pulls, and a direction. This module names such a contact, a *touch*, and shows that
each of those forces is what its touches exert as springs.

A touch of stiffness `k` at the gap `φ` that pulls with at most `H` exerts, for its share `w` of a
full contact, the force

  `w max (-k φ) (-H)`

along its direction `n` (`Touch.strength`), and at the place `s` of a cell of length `l` that it
pushes along `n` it puts that force times a lever on the axis (`Touch.load_eq`).

Two cells have two touches (`PairLaw.touch`). A wall has one at each end of a cell, and an obstacle
one more between them (`Obstacle.touch`, `Obstacle.betweenTouch`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A contact as a spring.** -/
structure Touch (E : Type*) where
  /-- `k`, the force per unit of overlap -/
  k : ℝ
  /-- `φ`, the gap, less than nothing where the two overlap -/
  φ : ℝ
  /-- `H`, the most that it pulls -/
  hold : ℝ
  /-- `w`, its share of a full contact -/
  share : ℝ
  /-- `n`, the direction in which it pushes -/
  n : E

namespace Touch

/-- **A touch is in order** where it is a spring that has at most the whole share, along a
direction. -/
structure IsSound (touch : Touch E) : Prop where
  /-- it is a spring -/
  k_pos : 0 < touch.k
  /-- it pulls and does not push where the gap is open -/
  hold_nonneg : 0 ≤ touch.hold
  /-- a share is not negative -/
  share_nonneg : 0 ≤ touch.share
  /-- it is at most the whole -/
  share_le : touch.share ≤ 1
  /-- a direction is no longer than one -/
  n_le : ‖touch.n‖ ≤ 1

variable (touch : Touch E)

/-- **How hard a touch pushes**, less than nothing where it pulls. -/
noncomputable def strength : ℝ :=
  touch.share * max (-(touch.k * touch.φ)) (-touch.hold)

/-- **The force of a touch.** -/
noncomputable def force : E := touch.strength • touch.n

variable {touch}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- A touch that does not pull pushes with its overlap. -/
theorem strength_of_hold (none : touch.hold = 0) (k_nonneg : 0 ≤ touch.k) :
    touch.strength = touch.share * (touch.k * max 0 (-touch.φ)) := by
  rw [strength, none, neg_zero, mul_max_of_nonneg _ _ k_nonneg, mul_zero, max_comm, mul_neg]

/-- **The load of a touch that does not pull** is its force times its lever. -/
theorem load_eq {short s l : ℝ} (p : E) (none : touch.hold = 0) (share_nonneg : 0 ≤ touch.share) :
    contactLoad short p touch.force s l =
      touch.strength * contactLever (-⟪p, touch.n⟫) s l short := by
  have pushes : 0 ≤ touch.strength := by
    rw [strength, none, neg_zero]
    exact mul_nonneg share_nonneg (le_max_right _ _)
  have := contactLoad_eq (short := short) (s := s) (l := l) p (-touch.n) pushes
  rwa [smul_neg, neg_neg, inner_neg_right] at this

end Touch

/-! ## Between two cells -/

namespace PairLaw

variable (law : PairLaw) (q : RodPlace E × RodPlace E) (side : ℝ)

/-- **The most that a contact pulls** at the gap `φ`, which falls to nothing at the reach. -/
noncomputable def holdAt (φ : ℝ) : ℝ :=
  max 0 (law.hold * min 1 ((law.reach - φ) * (law.reach - law.hold * law.k⁻¹)⁻¹))

/-- **A contact between two cells**, which pushes the second along its direction and the first
against it. -/
noncomputable def touch : Touch E where
  k := law.k
  φ := ‖law.between q side‖ - width q
  hold := law.holdAt (‖law.between q side‖ - width q)
  share := law.share q * min 1 (‖law.between q side‖ / fade q)
  n := ‖law.between q side‖⁻¹ • law.between q side

variable {law q side}

/-- A contact pushes with its spring, less what it pulls with. -/
private theorem push_sub_pull (φ : ℝ) :
    law.k * max 0 (-φ) - law.pull φ = max (-(law.k * φ)) (-law.holdAt φ) := by
  unfold holdAt pull
  set H := law.hold * min 1 ((law.reach - φ) * (law.reach - law.hold * law.k⁻¹)⁻¹)
  have k_nonneg := law.k_nonneg
  rcases le_total φ 0 with closed | opened
  · have pushed : law.k * φ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k_nonneg closed
    rw [max_eq_right (by linarith : 0 ≤ -φ), max_eq_left ((min_le_left _ _).trans pushed),
      max_eq_left (by linarith [le_max_left 0 H])]
    ring
  · have pulled : 0 ≤ law.k * φ := mul_nonneg k_nonneg opened
    rw [max_eq_left (by linarith : -φ ≤ 0), mul_zero, zero_sub, max_neg_neg]
    congr 1
    rcases le_total 0 H with holds | none
    · rw [max_eq_right holds, max_eq_right (le_min pulled holds)]
    · rw [max_eq_left none, min_eq_right pulled, max_eq_left ((min_le_right _ _).trans none)]

/-- What a contact pushes with and what it pulls with, along its direction. -/
private theorem parts_eq (fades : 0 < fade q) :
    law.pushForce q side = (law.share q * min 1 (‖law.between q side‖ / fade q) *
        (law.k * max 0 (width q - ‖law.between q side‖))) • (law.touch q side).n ∧
      law.pullForce q side = (law.share q * min 1 (‖law.between q side‖ / fade q) *
        law.pull (‖law.between q side‖ - width q)) • (law.touch q side).n := by
  constructor
  · rw [pushForce, push_eq law fades, smul_smul, mul_assoc]
    rfl
  · change law.share q • law.draw q (law.between q side) = _ • ‖law.between q side‖⁻¹ • _
    set v := law.between q side
    rcases eq_or_ne v 0 with zero | apart
    · simp [draw, zero]
    have length_pos : 0 < ‖v‖ := norm_pos_iff.mpr apart
    unfold draw
    rw [smul_smul, smul_smul]
    congr 1
    rcases le_total ‖v‖ (fade q) with near | far
    · rw [max_eq_right near, min_eq_right ((div_le_one fades).mpr near)]
      field_simp
    · rw [max_eq_left far, min_eq_left ((one_le_div fades).mpr far)]
      ring

/-- How hard a contact pushes is the difference of the two. -/
private theorem strength_touch : (law.touch q side).strength =
    law.share q * min 1 (‖law.between q side‖ / fade q) *
        (law.k * max 0 (width q - ‖law.between q side‖)) -
      law.share q * min 1 (‖law.between q side‖ / fade q) *
        law.pull (‖law.between q side‖ - width q) := by
  rw [← mul_sub, ← neg_sub ‖law.between q side‖ (width q), push_sub_pull]
  rfl

/-- **The force of a contact between two cells is that of a spring**, which pushes with its overlap
times `k` and pulls at most with the hold at its gap. -/
theorem force_touch (fades : 0 < fade q) :
    (law.touch q side).force = law.contactForce q side := by
  obtain ⟨push, pull⟩ := parts_eq (law := law) (side := side) fades
  rw [contactForce, push, pull, ← sub_smul, ← strength_touch]
  rfl

/-- **So are the loads that it puts on the two cells**, by its levers. -/
theorem load_touch (fades : 0 < fade q) (share_nonneg : 0 ≤ law.share q) :
    law.firstContactLoad q side = (law.touch q side).strength *
        contactLever ⟪q.1.2.1, (law.touch q side).n⟫ (law.firstPlace q side) q.1.2.2.1
          (shortLength q.1.2.2.2) ∧
      law.secondContactLoad q side = (law.touch q side).strength *
        contactLever (-⟪q.2.2.1, (law.touch q side).n⟫) (law.secondPlace q side) q.2.2.2.1
          (shortLength q.2.2.2.2) := by
  obtain ⟨push, pull⟩ := parts_eq (law := law) (side := side) fades
  have weight : 0 ≤ law.share q * min 1 (‖law.between q side‖ / fade q) :=
    mul_nonneg share_nonneg (le_min zero_le_one (div_nonneg (norm_nonneg _) fades.le))
  have pushes := mul_nonneg weight (mul_nonneg law.k_nonneg
    (le_max_left 0 (width q - ‖law.between q side‖)))
  have pulls := mul_nonneg weight (law.pull_mem (‖law.between q side‖ - width q)).1
  have second {N short s l : ℝ} (N_nonneg : 0 ≤ N) (p n : E) :
      contactLoad short p (N • n) s l = N * contactLever (-⟪p, n⟫) s l short := by
    have := contactLoad_eq (short := short) (s := s) (l := l) p (-n) N_nonneg
    rwa [smul_neg, neg_neg, inner_neg_right] at this
  constructor
  · rw [firstContactLoad, push, pull, contactLoad_eq _ _ pushes, contactLoad_eq _ _ pulls,
      ← sub_mul, ← strength_touch]
  · rw [secondContactLoad, push, pull, second pushes, second pulls, ← sub_mul, ← strength_touch]

/-- **A contact between two cells is in order.** -/
theorem isSound_touch (k_pos : 0 < law.k) (fades : 0 < fade q) (share_nonneg : 0 ≤ law.share q)
    (share_le : law.share q ≤ 1) : (law.touch q side).IsSound where
  k_pos := k_pos
  hold_nonneg := le_max_left _ _
  share_nonneg := mul_nonneg share_nonneg
    (le_min zero_le_one (div_nonneg (norm_nonneg _) fades.le))
  share_le := (mul_le_of_le_one_right share_nonneg (min_le_left _ _)).trans share_le
  n_le := by
    rw [touch, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one

end PairLaw

/-! ## At walls -/

/-- **The contact with a flat wall** through `o`, whose normal `n` points to the cells. -/
noncomputable def planeTouch (k : ℝ) (o n : E) (r : ℝ) (p : E) : Touch E :=
  ⟨k, planeGap o n r p, 0, 1, n⟩

/-- **The contact with a round wall** of radius `W` about `o` that holds cells inside. -/
noncomputable def roundTouch (k W : ℝ) (o : E) (across : E →L[ℝ] E) (r : ℝ) (p : E) : Touch E :=
  ⟨k, roundGap W o across r p, 0, 1, ‖across (p - o)‖⁻¹ • -across (p - o)⟩

section Walls

variable {k r W : ℝ} {o n p : E} {across : E →L[ℝ] E}

/-- A flat wall pushes as its contact does. -/
theorem force_planeTouch (k_nonneg : 0 ≤ k) :
    (planeTouch k o n r p).force = planePush k o n r p := by
  rw [Touch.force, Touch.strength_of_hold (touch := planeTouch k o n r p) rfl k_nonneg, planePush]
  simp only [planeTouch, planeGap, one_mul, neg_sub]

/-- A round wall pushes as its contact does. -/
theorem force_roundTouch (k_nonneg : 0 ≤ k) :
    (roundTouch k W o across r p).force = roundPush k W o across r p := by
  rw [Touch.force, Touch.strength_of_hold (touch := roundTouch k W o across r p) rfl k_nonneg,
    roundPush_eq]
  simp only [roundTouch, roundGap, one_mul, neg_sub]

/-- A contact with a flat wall is in order. -/
theorem isSound_planeTouch (k_pos : 0 < k) (n_le : ‖n‖ ≤ 1) : (planeTouch k o n r p).IsSound :=
  ⟨k_pos, le_rfl, zero_le_one, le_rfl, n_le⟩

/-- So is one with a round wall. -/
theorem isSound_roundTouch (k_pos : 0 < k) : (roundTouch k W o across r p).IsSound := by
  refine ⟨k_pos, le_rfl, zero_le_one, le_rfl, ?_⟩
  rw [roundTouch, norm_smul, norm_inv, norm_norm, norm_neg]
  exact inv_mul_le_one

end Walls

namespace Obstacle

variable (wall : Obstacle E)

/-- **The contact of an obstacle** with a point of the centerline of a cell of radius `r`. -/
noncomputable def touch (r : ℝ) (p : E) : Touch E :=
  ⟨wall.k, wall.gap r p, 0, min 1 (‖wall.away r p‖ / wall.skin r),
    ‖wall.away r p‖⁻¹ • wall.away r p⟩

/-- **The contact of an obstacle between the ends** of a cell, by how much nearer it is there. -/
noncomputable def betweenTouch (x : RodPlace E) : Touch E :=
  { wall.touch x.2.2.2 (rodPoint x (wall.between x)) with
    share := wall.betweenShare x * (wall.touch x.2.2.2 (rodPoint x (wall.between x))).share }

variable {wall}

/-- An obstacle pushes as its contact does. -/
theorem force_touch {r : ℝ} (r_pos : 0 < r) (p : E) : (wall.touch r p).force = wall.push r p := by
  rw [Touch.force, Touch.strength_of_hold (touch := wall.touch r p) rfl wall.k_nonneg,
    push_eq wall r_pos]
  simp only [touch, gap, neg_sub]

/-- And so it does between the ends. -/
theorem force_betweenTouch {x : RodPlace E} (r_pos : 0 < x.2.2.2) :
    (wall.betweenTouch x).force = wall.betweenPush x := by
  rw [betweenPush, ← force_touch r_pos, Touch.force, Touch.force, smul_smul]
  simp only [Touch.strength, betweenTouch, mul_assoc]

/-- A contact with an obstacle is in order. -/
theorem isSound_touch (k_pos : 0 < wall.k) {r : ℝ} (r_pos : 0 < r) (p : E) :
    (wall.touch r p).IsSound := by
  refine ⟨k_pos, le_rfl, le_min zero_le_one (div_nonneg (norm_nonneg _) (wall.skin_pos r_pos).le),
    min_le_left _ _, ?_⟩
  rw [touch, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-- So is the one between the ends. -/
theorem isSound_betweenTouch (k_pos : 0 < wall.k) {x : RodPlace E} (r_pos : 0 < x.2.2.2) :
    (wall.betweenTouch x).IsSound := by
  have sound := isSound_touch k_pos r_pos (rodPoint x (wall.between x))
  have share_nonneg : 0 ≤ wall.betweenShare x := le_max_left _ _
  have share_le : wall.betweenShare x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  exact ⟨k_pos, le_rfl, mul_nonneg share_nonneg sound.share_nonneg,
    (mul_le_of_le_one_right share_nonneg sound.share_le).trans share_le, sound.n_le⟩

end Obstacle

end MicroSimulator
