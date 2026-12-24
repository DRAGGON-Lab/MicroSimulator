module

public import MicroSimulator.Foundations.Calculus /- ℝ³ -/

/-!
# The nearest point

A cell that touches an obstacle feels the point of the obstacle nearest to it, and a cell that
leaves its device feels the nearest point of the device. The nearest point of a ball is the point
itself or lies on the way to the center, `heldInBall`, and that of an interval is the number held
to it, `held`. A cylinder with a vertical axis is a disk times an interval. So a point is split into
its part across the axis, `planar`, and its height, and each is held on its own.

What a convex body has of its nearest point: the body lies on the far side of it, and as a point
moves, the nearest point moves no farther.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-! ### A ball -/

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

/-! ### An interval -/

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

/-! ### Across an axis and along it -/

/-- **The part of an offset across the vertical axis**, its first two coordinates. -/
noncomputable def planar (δ : ℝ³) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![δ 0, δ 1]

/-- The part across the axis of a difference is the difference of the parts. -/
theorem planar_sub (δ y : ℝ³) : planar (δ - y) = planar δ - planar y := by
  ext i
  fin_cases i <;> simp [planar]

/-- **An offset splits** into its part across the axis and its part along it. -/
theorem norm_sq_eq_planar (δ : ℝ³) : ‖δ‖ ^ 2 = ‖planar δ‖ ^ 2 + δ 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [planar, Real.norm_eq_abs, sq_abs]

/-- The part across the axis is no longer than the offset. -/
theorem norm_planar_le (δ : ℝ³) : ‖planar δ‖ ≤ ‖δ‖ := by
  have split := norm_sq_eq_planar δ
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg (δ 2)]) (norm_nonneg δ)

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

/-- The part of an offset across the axis varies continuously. -/
theorem continuous_planar : Continuous planar :=
  (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp <| continuous_pi fun i => by
    fin_cases i
    · exact PiLp.continuous_apply 2 _ 0
    · exact PiLp.continuous_apply 2 _ 1

end MicroSimulator
