module

public import MicroSimulator.Device.Box /- facePoint -/
public import MicroSimulator.Foundations.Nearest /- planar, atHeight, heldInBall, held -/

/-!
# A dish

A dish is a cylinder with a vertical axis, all of it fluid and closed on every side. A point `x` is
in the dish about `o` of radius `W` and half-height `a` where

  `‖planar (x - o)‖ < W`  and  `|x₂ - o₂| < a`,

for the part `planar` of an offset across the axis.

Its boundary is a barrel and two caps. The area of the caps is that of the plane, and the barrel is
measured by the angle around it, times the radius, and the height.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator

variable {o : ℝ³} {W a : ℝ}

/-- **The inside of a dish** about `o`, of radius `W` and half-height `a`. -/
def dishRegion (o : ℝ³) (W a : ℝ) : Set ℝ³ :=
  {x | ‖planar (x - o)‖ < W ∧ |(x - o) 2| < a}

/-- The inside of a dish is open. -/
theorem isOpen_dishRegion : IsOpen (dishRegion o W a) := by
  have offset : Continuous fun x : ℝ³ => x - o := continuous_id.sub continuous_const
  exact (isOpen_lt (continuous_planar.comp offset).norm continuous_const).inter
    (isOpen_lt ((PiLp.continuous_apply 2 _ 2).comp offset).abs continuous_const)

/-- A dish is convex. -/
theorem convex_dishRegion : Convex ℝ (dishRegion o W a) := by
  intro x ⟨x_side, x_height⟩ y ⟨y_side, y_height⟩ s t s_nonneg t_nonneg sum
  have shift : s • x + t • y - o = s • (x - o) + t • (y - o) := by
    calc s • x + t • y - o = s • x + t • y - (s + t) • o := by rw [sum, one_smul]
      _ = _ := by module
  constructor
  · have split : planar (s • x + t • y - o) = s • planar (x - o) + t • planar (y - o) := by
      rw [shift]
      ext j
      fin_cases j <;> simp [planar]
    rw [split]
    exact mem_ball_zero_iff.mp (convex_ball 0 W (mem_ball_zero_iff.mpr x_side)
      (mem_ball_zero_iff.mpr y_side) s_nonneg t_nonneg sum)
  · have split : (s • x + t • y - o) 2 = s • (x - o) 2 + t • (y - o) 2 := by
      rw [shift]
      simp
    rw [split]
    exact mem_ball_zero_iff.mp (convex_ball (0 : ℝ) a (mem_ball_zero_iff.mpr x_height)
      (mem_ball_zero_iff.mpr y_height) s_nonneg t_nonneg sum)

/-- A dish is bounded. -/
theorem isBounded_dishRegion : Bornology.IsBounded (dishRegion o W a) := by
  refine (Metric.isBounded_closedBall (x := o) (r := W + a)).subset fun x ⟨side, height⟩ => ?_
  rw [mem_closedBall_iff_norm]
  have W_pos := (norm_nonneg _).trans_lt side
  have a_pos := (abs_nonneg _).trans_lt height
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_sq_eq_planar, ← sq_abs ((x - o) 2)]
  nlinarith [norm_nonneg (planar (x - o)), abs_nonneg ((x - o) 2)]

/-- **The area measure of a dish**: that of the plane on each cap, and on the barrel the angle times
the radius, and the height. -/
noncomputable def dishArea (o : ℝ³) (W a : ℝ) : Measure ℝ³ :=
  let disk : Set (Fin 2 → ℝ) := {y | (y 0 - o 0) ^ 2 + (y 1 - o 1) ^ 2 < W ^ 2}
  Measure.map (facePoint 2 (o 2 + a)) (volume.restrict disk)
    + Measure.map (facePoint 2 (o 2 - a)) (volume.restrict disk)
    + ENNReal.ofReal W • Measure.map
      (fun p : ℝ × ℝ => o + atHeight (WithLp.toLp 2 ![W * Real.cos p.1, W * Real.sin p.1]) p.2)
      (volume.restrict (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-a) a))

open Classical in
/-- **The outward normal of a dish**: up or down on a cap, and away from the axis on the barrel. -/
noncomputable def dishNormal (o : ℝ³) (a : ℝ) (x : ℝ³) : ℝ³ :=
  if (x - o) 2 = a then EuclideanSpace.single 2 1
  else if (x - o) 2 = -a then -EuclideanSpace.single 2 1
  else atHeight (‖planar (x - o)‖⁻¹ • planar (x - o)) 0

/-- **The device of a dish**, without ports. -/
noncomputable def Device.dish {σ : Type*} (o : ℝ³) (W a : ℝ) : Device σ where
  Ω := dishRegion o W a
  port _ := ∅
  n := dishNormal o a
  area := dishArea o W a
  open_Ω := isOpen_dishRegion
  port_subset _ := empty_subset _

/-- **The nearest point of a dish.** -/
noncomputable def nearestInDish (o : ℝ³) (W a : ℝ) (x : ℝ³) : ℝ³ :=
  o + atHeight (heldInBall W (planar (x - o))) (held a ((x - o) 2))

/-- The nearest point of a dish is in it or on its boundary. -/
theorem nearestInDish_mem (W_pos : 0 < W) (a_pos : 0 < a) (x : ℝ³) :
    nearestInDish o W a x ∈ closure (dishRegion o W a) := by
  set h := heldInBall W (planar (x - o))
  set z := held a ((x - o) 2)
  -- the points on the way there from the middle are inside
  have way : Tendsto (fun t : ℝ => o + t • atHeight h z) (𝓝[<] 1) (𝓝 (o + atHeight h z)) := by
    have : Continuous fun t : ℝ => o + t • atHeight h z := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto way ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ⟨t_pos, t_lt⟩
  have side : planar (t • atHeight h z) = t • h := by
    ext i
    fin_cases i <;> simp [planar, atHeight]
  have height : (t • atHeight h z) 2 = t * z := by simp [atHeight]
  change ‖planar (o + t • atHeight h z - o)‖ < W ∧ |(o + t • atHeight h z - o) 2| < a
  rw [add_sub_cancel_left, side, height, norm_smul, abs_mul, Real.norm_of_nonneg t_pos.le,
    abs_of_pos t_pos]
  have h_le : ‖h‖ ≤ W := norm_heldInBall_le W_pos.le _
  have z_le : |z| ≤ a := abs_held_le a_pos.le _
  constructor <;> nlinarith [norm_nonneg h, abs_nonneg z]

/-- **The closed dish** is the dish with its barrel and its caps. -/
theorem closure_dishRegion (W_pos : 0 < W) (a_pos : 0 < a) :
    closure (dishRegion o W a) = {x | ‖planar (x - o)‖ ≤ W ∧ |(x - o) 2| ≤ a} := by
  refine subset_antisymm ?_ fun x ⟨side, height⟩ => ?_
  · have offset : Continuous fun x : ℝ³ => x - o := continuous_id.sub continuous_const
    exact closure_minimal (fun x x_mem => ⟨x_mem.1.le, x_mem.2.le⟩)
      ((isClosed_le (continuous_planar.comp offset).norm continuous_const).inter
        (isClosed_le ((PiLp.continuous_apply 2 _ 2).comp offset).abs continuous_const))
  · have still : nearestInDish o W a x = x := by
      have height_eq : held a ((x - o) 2) = (x - o) 2 := by
        rw [held, min_eq_right (abs_le.mp height).2, max_eq_right (abs_le.mp height).1]
      rw [nearestInDish, heldInBall_eq side, height_eq]
      ext i
      fin_cases i <;> simp [atHeight, planar]
    exact still ▸ nearestInDish_mem W_pos a_pos x

/-- **The nearest point of a dish** moves no farther than its point. -/
theorem lipschitzWith_nearestInDish (W_nonneg : 0 ≤ W) :
    LipschitzWith 1 (nearestInDish o W a) := by
  refine .of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  have side := (lipschitzWith_heldInBall W_nonneg).dist_le_mul (planar (x - o)) (planar (y - o))
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← planar_sub, sub_sub_sub_cancel_right]
    at side
  have height := abs_held_sub_le a a ((x - o) 2) ((y - o) 2)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at height
  have same : (x - o) 2 - (y - o) 2 = (x - y) 2 := by simp
  rw [same] at height
  unfold nearestInDish
  rw [add_sub_add_left_eq_sub, norm_sq_eq_planar, norm_sq_eq_planar (x - y), planar_sub,
    planar_atHeight, planar_atHeight]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) side 2) (sq_le_sq.mpr ?_)
  simpa [atHeight] using height

end MicroSimulator
