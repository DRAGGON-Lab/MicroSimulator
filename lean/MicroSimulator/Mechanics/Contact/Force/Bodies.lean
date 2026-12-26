module

public import MicroSimulator.Mechanics.Contact.Force.WallForce /- Obstacle -/
public import MicroSimulator.Foundations.Nearest /- heldInBall, held, planar -/

/-!
# The bodies of obstacles

An obstacle of the engine is a ball, a box, or a cylinder whose axis is vertical. This module gives
the point of each that is nearest to a given point, and moves their surfaces in by the skin of a
cell. The nearest point of a box is the point with each coordinate held to the box. That of a
cylinder is held across the axis as in a ball, and along it as in a box. When the surface moves in,
the nearest point moves by at most twice as much, so each of the three is an `Obstacle`, and its
force has no jump.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-! ## The three obstacles -/

/-- A vector is no longer than its coordinates together. -/
theorem norm_le_sum_abs (v : ℝ³) : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)),
    mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)),
    mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]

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
