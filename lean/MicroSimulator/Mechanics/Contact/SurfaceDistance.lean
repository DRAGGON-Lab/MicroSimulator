module

public import MicroSimulator.Calculus /- ℝ³ -/
public import Mathlib.Analysis.InnerProductSpace.Basic /- ⟪x, y⟫, the Cauchy-Schwarz inequality -/

/-!
# The distance from a point to a wall

A device confines its cells with *constraints*: planes, spheres, boxes, and cylinders. The gap of
a cell to a constraint is the *signed distance* from a point of the cell's centerline to the
constraint's surface, less the cell's radius. This module states those distances and proves that
each is the distance it claims to be.

* *Plane.* With a point `o` of the plane and its unit normal `n`, the signed distance of `x` is
  `⟪x - o, n⟫`. No point of the plane is nearer to `x` than its size, and the point
  `x - ⟪x - o, n⟫ n` of the plane is exactly that far.
* *Sphere.* With center `o` and radius `R`, the signed distance is `‖x - o‖ - R`: positive
  outside, negative inside. No point of the sphere is nearer than its size.
* *Box.* With half extents `half` about its center, and `δ` the offset of the point from the
  center, the nearest point of the box is `δ` with each coordinate held to `[-half_i, half_i]`,
  so the distance of an outside point is the length of what holding it removed. For an inside
  point it is the *clearance*, the least of `half_i - |δ_i|` over the axes, and no point of the
  box's surface is nearer than that.
* *Cylinder.* With radius `R` and half height `a` about the third axis, and `ρ` the length of
  the offset across the axis, the excesses are `ρ - R` and `|z| - a`. Beyond both the distance is
  that to the rim, `√((ρ - R)² + (|z| - a)²)`; beyond one, that excess; inside, the greater of
  the two. No point of the cylinder is nearer, and inside no point of its surface is.

A cell held inside a box or a cylinder meets flat faces and a round side. Along its centerline the
distance to a flat face is affine and the distance beyond the side is convex, so the greatest is
at one of the two ends. A rod is therefore inside exactly when its two ends are, and one contact
for each end and face is enough to keep it there.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

section Plane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {o n x y : E}

/-- **The signed distance to a plane** through `o` with normal `n`, `⟪x - o, n⟫`. -/
def planeDistance (o n x : E) : ℝ :=
  ⟪x - o, n⟫

/-- **No point of the plane is nearer.** For a unit normal, every point `y` of the plane is at
least `|⟪x - o, n⟫|` from `x`. -/
theorem abs_planeDistance_le (unit_n : ‖n‖ = 1) (on_plane : planeDistance o n y = 0) :
    |planeDistance o n x| ≤ ‖x - y‖ := by
  have difference : planeDistance o n x = ⟪x - y, n⟫ := by
    unfold planeDistance at on_plane ⊢
    have split : x - o = (x - y) + (y - o) := by abel
    rw [split, inner_add_left, on_plane, add_zero]
  rw [difference]
  have schwarz := abs_real_inner_le_norm (x - y) n
  rwa [unit_n, mul_one] at schwarz

/-- **The foot of the perpendicular is on the plane.** -/
theorem planeDistance_foot (unit_n : ‖n‖ = 1) :
    planeDistance o n (x - planeDistance o n x • n) = 0 := by
  have normal_square : ⟪n, n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, unit_n, one_pow]
  unfold planeDistance
  have split : x - ⟪x - o, n⟫ • n - o = (x - o) - ⟪x - o, n⟫ • n := by abel
  rw [split, inner_sub_left, inner_smul_left, normal_square]
  simp

/-- **The foot of the perpendicular is exactly that far.** -/
theorem norm_sub_foot (unit_n : ‖n‖ = 1) :
    ‖x - (x - planeDistance o n x • n)‖ = |planeDistance o n x| := by
  rw [sub_sub_cancel, norm_smul, unit_n, mul_one, Real.norm_eq_abs]

end Plane

section Sphere

variable {E : Type*} [NormedAddCommGroup E] {o x y : E} {R : ℝ}

/-- **The signed distance to a sphere** of center `o` and radius `R`, `‖x - o‖ - R`. -/
def sphereDistance (o : E) (R : ℝ) (x : E) : ℝ :=
  ‖x - o‖ - R

/-- **No point of the sphere is nearer.** Every point `y` of the sphere is at least
`|‖x - o‖ - R|` from `x`. -/
theorem abs_sphereDistance_le (on_sphere : ‖y - o‖ = R) : |sphereDistance o R x| ≤ ‖x - y‖ := by
  have triangle := abs_norm_sub_norm_le (x - o) (y - o)
  have difference : x - o - (y - o) = x - y := by abel
  unfold sphereDistance
  rwa [on_sphere, difference] at triangle

end Sphere

section Box

variable {half δ y : ℝ³}

/-- **The nearest point of a box**, in the offset from its center: each coordinate held to
`[-half_i, half_i]`. -/
noncomputable def boxNearest (half δ : ℝ³) : ℝ³ :=
  WithLp.toLp 2 fun i => max (-half i) (min (half i) (δ i))

/-- **The clearance of a point inside a box**: the least of `half_i - |δ_i|` over the axes. -/
noncomputable def boxClearance (half δ : ℝ³) : ℝ :=
  min (half 0 - |δ 0|) (min (half 1 - |δ 1|) (half 2 - |δ 2|))

/-- Holding one coordinate to its interval does not move it past any value of the interval. -/
theorem sq_sub_held_le {a d t : ℝ} (inside : |t| ≤ a) :
    (d - max (-a) (min a d)) ^ 2 ≤ (d - t) ^ 2 := by
  obtain ⟨lower, upper⟩ := abs_le.mp inside
  rcases le_total d (-a) with below | above_lower
  · rw [min_eq_right (by linarith), max_eq_left below]
    nlinarith
  · rcases le_total d a with within | beyond
    · rw [min_eq_right within, max_eq_right above_lower, sub_self]
      nlinarith [sq_nonneg (d - t)]
    · rw [min_eq_left beyond, max_eq_right (by linarith)]
      nlinarith

/-- **No point of the box is nearer than its nearest point.** For every point `y` of the box,
`‖δ - nearest‖ ≤ ‖δ - y‖`. -/
theorem norm_sub_boxNearest_le (in_box : ∀ i, |y i| ≤ half i) :
    ‖δ - boxNearest half δ‖ ≤ ‖δ - y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  have coordinate := sq_sub_held_le (d := δ i) (in_box i)
  simpa [boxNearest, Real.norm_eq_abs, sq_abs] using coordinate

/-- **No point of the box's surface is nearer than the clearance.** For a point inside the box
and a point `y` with one coordinate on a face, `clearance ≤ ‖δ - y‖`. -/
theorem boxClearance_le {i : Fin 3} (on_face : |y i| = half i) : boxClearance half δ ≤ ‖δ - y‖ := by
  have along_axis : half i - |δ i| ≤ ‖δ - y‖ := by
    have coordinate : |(δ - y) i| ≤ ‖δ - y‖ := by
      have bound := PiLp.norm_apply_le (δ - y) i
      rwa [Real.norm_eq_abs] at bound
    have apart : |y i| - |δ i| ≤ |(δ - y) i| := by
      have triangle := abs_sub_abs_le_abs_sub (y i) (δ i)
      have flipped : |y i - δ i| = |(δ - y) i| := by
        rw [abs_sub_comm]
        rfl
      linarith
    linarith
  have least : boxClearance half δ ≤ half i - |δ i| := by
    unfold boxClearance
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  linarith

end Box

section Attained

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {o x : E} {R : ℝ}

/-- **The outward direction of a sphere is a unit vector**, away from the center. -/
theorem norm_sphere_outward (off_center : x ≠ o) : ‖(‖x - o‖)⁻¹ • (x - o)‖ = 1 := by
  have positive : 0 < ‖x - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr off_center)
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ positive.ne']

/-- **Stepping back by the signed distance along the outward direction lands on the sphere.** -/
theorem norm_sphere_foot (off_center : x ≠ o) (R_nonneg : 0 ≤ R) :
    ‖x - sphereDistance o R x • ((‖x - o‖)⁻¹ • (x - o)) - o‖ = R := by
  have positive : 0 < ‖x - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr off_center)
  have collapsed : x - sphereDistance o R x • ((‖x - o‖)⁻¹ • (x - o)) - o =
      (R * (‖x - o‖)⁻¹) • (x - o) := by
    unfold sphereDistance
    rw [smul_smul, sub_mul, mul_inv_cancel₀ positive.ne']
    module
  rw [collapsed, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg R_nonneg,
    abs_of_nonneg (inv_nonneg.mpr positive.le), mul_assoc, inv_mul_cancel₀ positive.ne', mul_one]

/-- **The nearest point of a box is in the box.** -/
theorem abs_boxNearest_le {half δ : ℝ³} (half_nonneg : ∀ i, 0 ≤ half i) (i : Fin 3) :
    |boxNearest half δ i| ≤ half i := by
  have held : boxNearest half δ i = max (-half i) (min (half i) (δ i)) := rfl
  rw [held, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [half_nonneg i]) (min_le_left _ _)⟩

end Attained

section Cylinder

variable {R a : ℝ} {δ y : ℝ³}

/-- **The part of an offset across a cylinder's axis**, its first two coordinates. -/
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

/-- The part along the axis is no longer than the offset. -/
theorem abs_axial_le (δ : ℝ³) : |δ 2| ≤ ‖δ‖ := by
  have split := norm_sq_eq_planar δ
  apply abs_le_of_sq_le_sq _ (norm_nonneg δ)
  nlinarith [sq_nonneg ‖planar δ‖]

/-- **How far a point lies beyond a cylinder's side**, `ρ - R`. -/
noncomputable def radialExcess (R : ℝ) (δ : ℝ³) : ℝ :=
  ‖planar δ‖ - R

/-- **How far a point lies beyond a cylinder's ends**, `|z| - a`. -/
noncomputable def axialExcess (a : ℝ) (δ : ℝ³) : ℝ :=
  |δ 2| - a

/-- **The signed distance to a cylinder** of radius `R` and half height `a` about the third
axis. Beyond both the side and an end it is the distance to the rim; beyond one of them, that
excess; inside, the greater of the two, which is the negative of the clearance. -/
noncomputable def cylinderDistance (R a : ℝ) (δ : ℝ³) : ℝ :=
  if 0 < radialExcess R δ ∧ 0 < axialExcess a δ then
    √(radialExcess R δ ^ 2 + axialExcess a δ ^ 2)
  else if 0 < radialExcess R δ then radialExcess R δ
  else if 0 < axialExcess a δ then axialExcess a δ
  else max (radialExcess R δ) (axialExcess a δ)

/-- **No point of the cylinder is nearer than the signed distance.** -/
theorem cylinderDistance_le (within_side : ‖planar y‖ ≤ R) (within_ends : |y 2| ≤ a) :
    cylinderDistance R a δ ≤ ‖δ - y‖ := by
  have across : radialExcess R δ ≤ ‖planar (δ - y)‖ := by
    have triangle := norm_sub_norm_le (planar δ) (planar y)
    rw [← planar_sub] at triangle
    unfold radialExcess
    linarith
  have along : axialExcess a δ ≤ |(δ - y) 2| := by
    have triangle := abs_sub_abs_le_abs_sub (δ 2) (y 2)
    have coordinate : (δ - y) 2 = δ 2 - y 2 := rfl
    unfold axialExcess
    rw [coordinate]
    linarith
  have across_le := norm_planar_le (δ - y)
  have along_le := abs_axial_le (δ - y)
  unfold cylinderDistance
  split_ifs with rim side beyond_end
  · have split := norm_sq_eq_planar (δ - y)
    rw [← Real.sqrt_sq (norm_nonneg (δ - y))]
    apply Real.sqrt_le_sqrt
    have across_sq : radialExcess R δ ^ 2 ≤ ‖planar (δ - y)‖ ^ 2 :=
      pow_le_pow_left₀ rim.1.le across 2
    have along_sq : axialExcess a δ ^ 2 ≤ (δ - y) 2 ^ 2 := by
      have bound := pow_le_pow_left₀ rim.2.le along 2
      rwa [sq_abs] at bound
    linarith
  · linarith
  · linarith
  · exact max_le (by linarith) (by linarith)

/-- **No point of the cylinder's surface is nearer to an inside point than the clearance.** -/
theorem neg_cylinderDistance_le (inside_side : radialExcess R δ ≤ 0)
    (inside_ends : axialExcess a δ ≤ 0) (on_surface : ‖planar y‖ = R ∨ |y 2| = a) :
    -cylinderDistance R a δ ≤ ‖δ - y‖ := by
  have not_side : ¬ 0 < radialExcess R δ := not_lt.mpr inside_side
  have not_end : ¬ 0 < axialExcess a δ := not_lt.mpr inside_ends
  unfold cylinderDistance
  simp only [not_side, not_end, false_and, ↓reduceIte]
  rcases on_surface with on_side | on_end
  · have triangle := norm_sub_norm_le (planar y) (planar δ)
    rw [norm_sub_rev, ← planar_sub] at triangle
    have across_le := norm_planar_le (δ - y)
    have greater := le_max_left (radialExcess R δ) (axialExcess a δ)
    unfold radialExcess at greater ⊢
    linarith
  · have triangle := abs_sub_abs_le_abs_sub (y 2) (δ 2)
    have flipped : |y 2 - δ 2| = |(δ - y) 2| := by
      rw [abs_sub_comm]
      rfl
    have along_le := abs_axial_le (δ - y)
    have greater := le_max_right (radialExcess R δ) (axialExcess a δ)
    unfold axialExcess at greater ⊢
    linarith

end Cylinder

/-! ## A rod inside a container -/

section Segment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {o n x y : E} {t : ℝ}

/-- **Two ends are enough for a flat wall.** At no point of a segment is the signed distance to a
plane greater than at the farther of its two ends. -/
theorem planeDistance_segment_le (t_nonneg : 0 ≤ t) (t_le_one : t ≤ 1) :
    planeDistance o n ((1 - t) • x + t • y) ≤ max (planeDistance o n x) (planeDistance o n y) := by
  have affine : planeDistance o n ((1 - t) • x + t • y) =
      (1 - t) * planeDistance o n x + t * planeDistance o n y := by
    unfold planeDistance
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left]
    congr 1
    module
  rw [affine]
  nlinarith [le_max_left (planeDistance o n x) (planeDistance o n y),
    le_max_right (planeDistance o n x) (planeDistance o n y)]

/-- **Two ends are enough for a round wall.** At no point of a segment is the distance beyond a
cylinder's side greater than at the farther of its two ends, as a length is convex. -/
theorem radialExcess_segment_le {R : ℝ} {x y : ℝ³} (t_nonneg : 0 ≤ t) (t_le_one : t ≤ 1) :
    radialExcess R ((1 - t) • x + t • y) ≤ max (radialExcess R x) (radialExcess R y) := by
  have split : planar ((1 - t) • x + t • y) = (1 - t) • planar x + t • planar y := by
    ext i
    fin_cases i <;> simp [planar]
  have triangle := norm_add_le ((1 - t) • planar x) (t • planar y)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t),
    Real.norm_of_nonneg t_nonneg] at triangle
  unfold radialExcess
  rw [split]
  nlinarith [le_max_left (‖planar x‖ - R) (‖planar y‖ - R),
    le_max_right (‖planar x‖ - R) (‖planar y‖ - R)]

end Segment

end MicroSimulator
