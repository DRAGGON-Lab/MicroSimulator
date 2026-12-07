module

public import MicroSimulator.Notation /- ℝ³ -/
public import Mathlib.Analysis.InnerProductSpace.Basic /- ⟪x, y⟫, the Cauchy-Schwarz inequality -/

/-!
# The distance from a point to a wall

A device confines its cells with *constraints*: planes, spheres, and boxes. For each one the
contact kernels compute a *signed distance* from a point of a cell's centerline to the
constraint's surface, and a row of the contact solve is built from it. This module states those
distances as they are computed and proves that each is the distance it claims to be.

* *Plane.* With a point `o` of the plane and its unit normal `n`, the signed distance of `x` is
  `⟪x - o, n⟫`. No point of the plane is nearer to `x` than its size, and the point
  `x - ⟪x - o, n⟫ n` of the plane is exactly that far.
* *Sphere.* With center `o` and radius `R`, the signed distance is `‖x - o‖ - R`: positive
  outside, negative inside. No point of the sphere is nearer than its size.
* *Box.* With half extents `half` about its center, and `δ` the offset of the point from the
  center, the nearest point of the box is `δ` with each coordinate held to `[-half_i, half_i]`,
  so the distance of an outside point is the length of what holding it removed. For an inside
  point the kernel takes the *clearance*, the least of `half_i - |δ_i|` over the axes, and no
  point of the box's surface is nearer than that.

The kernels also return an outward direction and guard against a point that lies on a center or
an axis, where no direction is defined; this module is about the distances.

The engine computes these in `external_surface`, in `cpp/cpu/kernels/external_contacts.hpp`,
`cpp/cuda/kernels/external_contacts.cuh`, and `cpp/metal/kernels/external_contacts.metal`.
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

end MicroSimulator
