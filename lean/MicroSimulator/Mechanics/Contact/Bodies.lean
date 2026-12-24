module

public import MicroSimulator.Mechanics.Contact.SurfaceDistance /- planar -/
public import MicroSimulator.Mechanics.Contact.WallForce /- Obstacle -/

/-!
# The bodies of obstacles

An obstacle of the engine is a ball, a box, or a cylinder whose axis is vertical. This module gives
the point of each that is nearest to a given point, and moves their surfaces in by the skin of a
cell. The nearest point of a box is
the point with each coordinate held to the box. That of a cylinder is held across the axis as in a
ball, and along it as in a box. When the surface moves in, the nearest point moves by at most twice
as much, so each of the three is an `Obstacle`, and its force has no jump.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-! ## A ball -/

section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The point of a ball about zero nearest to `v`**, for the radius `W`. -/
noncomputable def heldInBall (W : ℝ) (v : E) : E := (min 1 (W * ‖v‖⁻¹)) • v

/-- That point is in the ball. -/
theorem norm_heldInBall_le {W : ℝ} (W_nonneg : 0 ≤ W) (v : E) : ‖heldInBall W v‖ ≤ W := by
  unfold heldInBall
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases (norm_nonneg v).eq_or_lt with zero | pos
  · rw [← zero, mul_zero]
    exact W_nonneg
  · calc min 1 (W * ‖v‖⁻¹) * ‖v‖ ≤ W * ‖v‖⁻¹ * ‖v‖ := by gcongr; exact min_le_right _ _
      _ = W := by field_simp

/-- A point of the ball is the nearest to itself. -/
theorem heldInBall_eq {W : ℝ} {v : E} (inside : ‖v‖ ≤ W) : heldInBall W v = v := by
  rcases (norm_nonneg v).eq_or_lt with zero | pos
  · rw [norm_eq_zero.mp zero.symm, heldInBall, smul_zero]
  · rw [heldInBall, min_eq_left, one_smul]
    rwa [← div_eq_mul_inv, one_le_div pos]

/-- The ball lies on the far side of that point. -/
theorem inner_heldInBall_le {W : ℝ} (W_nonneg : 0 ≤ W) (v w : E) (w_le : ‖w‖ ≤ W) :
    ⟪v - heldInBall W v, w - heldInBall W v⟫ ≤ 0 := by
  rcases le_or_gt ‖v‖ W with inside | outside
  · rw [heldInBall_eq inside, sub_self, inner_zero_left]
  · have pos : 0 < ‖v‖ := W_nonneg.trans_lt outside
    have share_le : W * ‖v‖⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one pos).mpr outside.le
    set t := W * ‖v‖⁻¹ with t_eq
    have scale : t * ‖v‖ = W := by rw [t_eq]; field_simp
    have along : ⟪v, w⟫ ≤ ‖v‖ * W :=
      (real_inner_le_norm v w).trans (mul_le_mul_of_nonneg_left w_le pos.le)
    have split : ⟪v - heldInBall W v, w - heldInBall W v⟫ =
        (1 - t) * (⟪v, w⟫ - t * ‖v‖ ^ 2) := by
      rw [heldInBall, min_eq_right share_le, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      ring
    rw [split]
    refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
    have : t * ‖v‖ ^ 2 = ‖v‖ * W := by rw [← scale]; ring
    linarith

/-- **The nearest point of a ball** moves no farther than its point. -/
theorem lipschitzWith_heldInBall {W : ℝ} (W_nonneg : 0 ≤ W) :
    LipschitzWith 1 (heldInBall W : E → E) := by
  refine .of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set p := heldInBall W v
  set q := heldInBall W w
  have first := inner_heldInBall_le W_nonneg v q (norm_heldInBall_le W_nonneg w)
  have second := inner_heldInBall_le W_nonneg w p (norm_heldInBall_le W_nonneg v)
  have square : ‖p - q‖ ^ 2 ≤ ⟪v - w, p - q⟫ := by
    have same : ⟪v - w, p - q⟫ - ⟪p - q, p - q⟫ = -⟪v - p, q - p⟫ - ⟪w - q, p - q⟫ := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    rw [← real_inner_self_eq_norm_sq]
    linarith
  rcases (norm_nonneg (p - q)).eq_or_lt with zero | pos
  · rw [← zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ pos
    rw [← sq]
    exact square.trans (real_inner_le_norm _ _)
/-- That point moves no farther than the surface. -/
theorem norm_heldInBall_sub_le (W W' : ℝ) (v : E) :
    ‖heldInBall W v - heldInBall W' v‖ ≤ |W - W'| := by
  unfold heldInBall
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  rcases (norm_nonneg v).eq_or_lt with zero | pos
  · rw [← zero, mul_zero]
    exact abs_nonneg _
  have shares := abs_min_sub_min_le_max 1 (W * ‖v‖⁻¹) 1 (W' * ‖v‖⁻¹)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_mul, abs_mul,
    abs_of_pos (inv_pos.mpr pos)] at shares
  calc _ ≤ |W - W'| * ‖v‖⁻¹ * ‖v‖ := by gcongr
    _ = _ := by field_simp

end Ball

/-! ## An interval -/

/-- A number held to an interval has the interval on its far side. -/
theorem mul_held_le {h : ℝ} (x w : ℝ) (w_le : |w| ≤ h) : (x - held h x) * (w - held h x) ≤ 0 := by
  obtain ⟨low, high⟩ := abs_le.mp w_le
  unfold held
  rcases le_total h x with above | below
  · rw [min_eq_left above, max_eq_right (by linarith)]
    nlinarith
  · rw [min_eq_right below]
    rcases le_total (-h) x with inside | under
    · rw [max_eq_right inside]
      simp
    · rw [max_eq_left under]
      nlinarith

/-! ## The three obstacles -/

/-- A vector is no longer than its coordinates together. -/
theorem norm_le_sum_abs (v : ℝ³) : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)),
    mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)),
    mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]

/-- An inner product splits into the part across the vertical axis and the part along it. -/
theorem inner_eq_planar (v w : ℝ³) : ⟪v, w⟫ = ⟪planar v, planar w⟫ + v 2 * w 2 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [planar, mul_comm]

/-- The point with the part `h` across the vertical axis and the height `z`. -/
def atHeight (h : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ³ := WithLp.toLp 2 ![h 0, h 1, z]

/-- Its part across the axis. -/
theorem planar_atHeight (h : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : planar (atHeight h z) = h := by
  ext i
  fin_cases i <;> simp [planar, atHeight]

section Obstacles

variable (o : ℝ³) {k κ : ℝ} (k_nonneg : 0 ≤ k) (κ_pos : 0 < κ)

/-- **A ball** about `o` of radius `W`. -/
noncomputable def ballObstacle {W : ℝ} (W_pos : 0 < W) : Obstacle ℝ³ where
  body ρ := Metric.closedBall o (W - ρ)
  nearest ρ p := o + heldInBall (W - ρ) (p - o)
  extent := W
  k := k
  κ := κ
  nearest_mem ρ ρ_mem p := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]
    exact norm_heldInBall_le (by linarith [ρ_mem.2]) _
  inner_nearest_le ρ ρ_mem p w w_mem := by
    rw [mem_closedBall_iff_norm] at w_mem
    simpa only [sub_add_eq_sub_sub] using
      inner_heldInBall_le (by linarith [ρ_mem.2]) (p - o) (w - o) w_mem
  nearest_near ρ _ ρ' _ p := by
    rw [add_sub_add_left_eq_sub]
    refine (norm_heldInBall_sub_le _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    linarith [abs_nonneg (ρ - ρ')]
  extent_pos := W_pos
  k_nonneg := k_nonneg
  κ_pos := κ_pos

/-- **A box** about `o` with the half-extents `half`. -/
noncomputable def boxObstacle {half : Fin 3 → ℝ} (half_pos : ∀ i, 0 < half i) : Obstacle ℝ³ where
  body ρ := {p | ∀ i, |p i - o i| ≤ half i - ρ}
  nearest ρ p := WithLp.toLp 2 fun i => o i + held (half i - ρ) (p i - o i)
  extent := Finset.univ.inf' Finset.univ_nonempty half
  k := k
  κ := κ
  nearest_mem ρ ρ_mem p i := by
    have := ρ_mem.2.trans (Finset.inf'_le half (Finset.mem_univ i))
    simpa using abs_held_le (by linarith) (p i - o i)
  inner_nearest_le ρ _ p w w_mem := by
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ => ?_
    have := mul_held_le (p i - o i) (w i - o i) (w_mem i)
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    linear_combination this
  nearest_near ρ _ ρ' _ p := by
    refine (norm_le_sum_abs _).trans ?_
    have each (i : Fin 3) : |held (half i - ρ) (p i - o i) - held (half i - ρ') (p i - o i)| ≤
        |ρ - ρ'| := by
      have := abs_held_sub_le (half i - ρ) (half i - ρ') (p i - o i) (p i - o i)
      rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _), sub_sub_sub_cancel_left,
        abs_sub_comm ρ'] at this
    simp only [PiLp.sub_apply, add_sub_add_left_eq_sub]
    linarith [each 0, each 1, each 2]
  extent_pos := (Finset.lt_inf'_iff _).mpr fun i _ => half_pos i
  k_nonneg := k_nonneg
  κ_pos := κ_pos

/-- **A cylinder** about `o` with a vertical axis, of radius `W` and half-height `a`. -/
noncomputable def cylinderObstacle {W a : ℝ} (W_pos : 0 < W) (a_pos : 0 < a) : Obstacle ℝ³ where
  body ρ := {p | ‖planar (p - o)‖ ≤ W - ρ ∧ |(p - o) 2| ≤ a - ρ}
  nearest ρ p := o + atHeight (heldInBall (W - ρ) (planar (p - o))) (held (a - ρ) ((p - o) 2))
  extent := min W a
  k := k
  κ := κ
  nearest_mem ρ ρ_mem p := by
    have := ρ_mem.2.trans (min_le_left W a)
    have := ρ_mem.2.trans (min_le_right W a)
    rw [Set.mem_ofPred_eq, add_sub_cancel_left, planar_atHeight]
    exact ⟨norm_heldInBall_le (by linarith) _, abs_held_le (by linarith) _⟩
  inner_nearest_le ρ ρ_mem p w w_mem := by
    have := ρ_mem.2.trans (min_le_left W a)
    rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub, inner_eq_planar]
    simp only [planar_sub _ (atHeight _ _), planar_atHeight]
    exact add_nonpos (inner_heldInBall_le (by linarith) _ _ w_mem.1)
      (mul_held_le _ _ w_mem.2)
  nearest_near ρ _ ρ' _ p := by
    rw [add_sub_add_left_eq_sub]
    set h := heldInBall (W - ρ) (planar (p - o)) - heldInBall (W - ρ') (planar (p - o)) with h_eq
    have side : ‖h‖ ≤ |ρ - ρ'| := by
      refine (norm_heldInBall_sub_le _ _ _).trans_eq ?_
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
    have height := abs_held_sub_le (a - ρ) (a - ρ') ((p - o) 2) ((p - o) 2)
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), sub_sub_sub_cancel_left,
      abs_sub_comm ρ'] at height
    have first := (PiLp.norm_apply_le h 0).trans side
    have second := (PiLp.norm_apply_le h 1).trans side
    refine (norm_le_sum_abs _).trans ?_
    exact (add_le_add (add_le_add first second) height).trans_eq (by ring)
  extent_pos := lt_min W_pos a_pos
  k_nonneg := k_nonneg
  κ_pos := κ_pos

end Obstacles

end MicroSimulator
